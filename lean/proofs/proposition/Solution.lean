import Target

private abbrev Vertex := ZMod 7 ⊕ ZMod 7

private instance : DecidableRel gp72Rel := fun v w =>
  match v, w with
  | .inl i, .inl j => inferInstanceAs (Decidable (j = i + 1))
  | .inl i, .inr j => inferInstanceAs (Decidable (j = i))
  | .inr i, .inr j => inferInstanceAs (Decidable (j = i + 2))
  | .inr _, .inl _ => inferInstanceAs (Decidable False)

private instance : DecidableRel gp72.Adj := fun v w =>
  inferInstanceAs (Decidable (v ≠ w ∧ (gp72Rel v w ∨ gp72Rel w v)))

private def representatives : List (Finset Vertex) :=
  [({0, 2, 4} : Finset (ZMod 7)).disjSum {1, 5},
   ({0, 2, 4} : Finset (ZMod 7)).disjSum {5, 6},
   ({0, 2} : Finset (ZMod 7)).disjSum {1, 4, 5},
   ({0, 3} : Finset (ZMod 7)).disjSum {1, 2, 5},
   ({0, 3} : Finset (ZMod 7)).disjSum {1, 4, 5}]

private theorem coe_disjSum (A B : Finset (ZMod 7)) :
    (↑(A.disjSum B) : Set Vertex) = layerSet (↑A) (↑B) := by
  ext v
  cases v <;> simp [layerSet]

private theorem coe_mem_table {R : Finset Vertex} (hR : R ∈ representatives) :
    (↑R : Set Vertex) ∈ tableRows := by
  simp only [representatives, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl | rfl | rfl <;>
    simp [coe_disjSum, tableRows]

private def dominates (L : Finset Vertex) : Prop :=
  ∀ v : Vertex, v ∈ L ∨ ∃ w : Vertex, w ∈ L ∧ gp72.Adj v w

private instance (L : Finset Vertex) : Decidable (dominates L) := by
  unfold dominates
  infer_instance

private def orbitImages : List (Finset Vertex) :=
  representatives.flatMap fun R =>
    [1, -1].flatMap fun s =>
      (List.finRange 7).map fun c => R.image (dihedralMap s c.val)

private theorem classified_by_layers :
    ∀ A B : Finset (ZMod 7),
      gp72.IsIndepSet (↑(A.disjSum B) : Set Vertex) →
        dominates (A.disjSum B) → A.disjSum B ∈ orbitImages := by
  decide +kernel

private theorem enumeration (L : Finset Vertex) (hi : gp72.IsIndepSet (↑L))
    (hd : dominates L) : L ∈ orbitImages := by
  have layers := classified_by_layers L.toLeft L.toRight
  rw [Finset.toLeft_disjSum_toRight] at layers
  exact layers hi hd

private theorem outside_has_neighbor (L : Set Vertex) (hL : Maximal gp72.IsIndepSet L)
    (v : Vertex) (hv : v ∉ L) : ∃ w ∈ L, gp72.Adj v w := by
  by_contra! hnone
  have hind : gp72.IsIndepSet (insert v L) := by
    intro x hx y hy hxy
    rcases Set.mem_insert_iff.mp hx with rfl | hxL
    · rcases Set.mem_insert_iff.mp hy with rfl | hy
      · exact (hxy rfl).elim
      · exact hnone y hy
    · rcases Set.mem_insert_iff.mp hy with rfl | hy
      · exact fun hadj => hnone x hxL hadj.symm
      · exact hL.1 hxL hy hxy
  exact hv (hL.2 hind (Set.subset_insert v L) (Set.mem_insert v L))

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro L hL
  let Lf := L.toFinset
  have hcoe : (↑Lf : Set Vertex) = L := Set.coe_toFinset L
  have hind : gp72.IsIndepSet (↑Lf) := hcoe.symm ▸ hL.1
  have hdom : dominates Lf := by
    intro v
    by_cases hv : v ∈ L
    · exact Or.inl (Set.mem_toFinset.mpr hv)
    · obtain ⟨w, hw, hadj⟩ := outside_has_neighbor L hL v hv
      exact Or.inr ⟨w, Set.mem_toFinset.mpr hw, hadj⟩
  have hm := enumeration Lf hind hdom
  simp only [orbitImages, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map] at hm
  obtain ⟨R, hR, s, hs, c, _, himage⟩ := hm
  refine ⟨s, c.val, hs, ↑R, coe_mem_table hR, ?_⟩
  rw [← hcoe, ← himage, Finset.coe_image]
