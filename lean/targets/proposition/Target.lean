import Mathlib

/-- Edge relation of `H = GP(7,2)` (note.tex, eq. (edges)): vertices `a_i = Sum.inl i`,
`b_i = Sum.inr i` with `i ∈ ℤ/7ℤ`; edges `a_i a_{i+1}`, `a_i b_i`, `b_i b_{i+2}`. -/
def gp72Rel : (ZMod 7 ⊕ ZMod 7) → (ZMod 7 ⊕ ZMod 7) → Prop
  | Sum.inl i, Sum.inl j => j = i + 1
  | Sum.inl i, Sum.inr j => j = i
  | Sum.inr i, Sum.inr j => j = i + 2
  | Sum.inr _, Sum.inl _ => False

/-- The generalized Petersen graph `H = GP(7,2)`. -/
def gp72 : SimpleGraph (ZMod 7 ⊕ ZMod 7) := SimpleGraph.fromRel gp72Rel

/-- Simultaneous rotation/reflection `i ↦ s*i + c` of both index sets
(`s = ±1`; Lemma `lem:classes`). -/
def dihedralMap (s c : ZMod 7) : ZMod 7 ⊕ ZMod 7 → ZMod 7 ⊕ ZMod 7 :=
  Sum.map (fun i => s * i + c) (fun i => s * i + c)

/-- Build `L` from `{i : a_i ∈ L}` and `{i : b_i ∈ L}`. -/
def layerSet (A B : Set (ZMod 7)) : Set (ZMod 7 ⊕ ZMod 7) :=
  Sum.inl '' A ∪ Sum.inr '' B

/-- The five rows of Table `tab:classes`. -/
def tableRows : List (Set (ZMod 7 ⊕ ZMod 7)) :=
  [ layerSet {0, 2, 4} {1, 5},      -- I
    layerSet {0, 2, 4} {5, 6},      -- II
    layerSet {0, 2} {1, 4, 5},      -- III
    layerSet {0, 3} {1, 2, 5},      -- IV
    layerSet {0, 3} {1, 4, 5} ]     -- V

def wishpool_target_prop : Prop :=
  ∀ L : Set (ZMod 7 ⊕ ZMod 7), Maximal gp72.IsIndepSet L →
    ∃ s c : ZMod 7, (s = 1 ∨ s = -1) ∧
      ∃ R ∈ tableRows, L = dihedralMap s c '' R
