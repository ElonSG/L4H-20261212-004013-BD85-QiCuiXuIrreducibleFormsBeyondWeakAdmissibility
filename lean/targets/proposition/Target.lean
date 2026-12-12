import Mathlib

def wishpool_target_prop : Prop :=
  ∃ m n : ℕ,
    let Cell := Fin m × Fin n
    let TwoEdge := Cell × Cell
    let Graph := Finset Cell × Finset TwoEdge
    let halves (e : TwoEdge) : Finset Cell := {e.1, e.2}
    let opposite (e : TwoEdge) : Finset Cell := {(e.1.1, e.2.2), (e.2.1, e.1.2)}
    let nondegenerate (e : TwoEdge) : Prop := e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2
    let occupied (G : Graph) (c : Cell) : Prop :=
      c ∈ G.1 ∨ ∃ e ∈ G.2, c ∈ halves e
    let simple (G : Graph) : Prop :=
      (∀ e ∈ G.2, e.1 ≠ e.2 ∧ Disjoint (halves e) G.1) ∧
        ∀ e ∈ G.2, ∀ f ∈ G.2, e ≠ f → Disjoint (halves e) (halves f)
    let noFourCycle (G : Graph) : Prop :=
      ∀ i k : Fin m, ∀ j l : Fin n, i ≠ k → j ≠ l →
        ¬ ((i, j) ∈ G.1 ∧ (i, l) ∈ G.1 ∧ (k, j) ∈ G.1 ∧ (k, l) ∈ G.1)
    let violatesLocalOppositeCondition (G : Graph) : Prop :=
      ∃ e ∈ G.2, nondegenerate e ∧ ∀ c ∈ opposite e, c ∈ G.1
    let vertexDisjoint (A B : Finset Cell) : Prop :=
      Disjoint (A.image Prod.fst) (B.image Prod.fst) ∧
        Disjoint (A.image Prod.snd) (B.image Prod.snd)
    let crossCells (A B : Finset Cell) : Finset Cell :=
      (A.image Prod.fst).product (B.image Prod.snd) ∪
        (B.image Prod.fst).product (A.image Prod.snd)
    let violatesCrossCellCondition (G : Graph) : Prop :=
      (∃ c ∈ G.1, ∃ e ∈ G.2, vertexDisjoint {c} (halves e) ∧
        ∀ q ∈ crossCells {c} (halves e), occupied G q) ∨
      (∃ e ∈ G.2, ∃ f ∈ G.2, vertexDisjoint (halves e) (halves f) ∧
        ∀ q ∈ crossCells (halves e) (halves f), occupied G q)
    let dependency (G : Graph) (e f : TwoEdge) : Prop :=
      e ∈ G.2 ∧ f ∈ G.2 ∧ nondegenerate e ∧ nondegenerate f ∧ e ≠ f ∧
        halves f ≠ opposite e ∧ (∀ c ∈ opposite e, occupied G c) ∧
        ∃ c ∈ halves f, c ∈ opposite e
    let noDisallowedCycle (G : Graph) : Prop :=
      ¬ ∃ (k : ℕ) (cycle : Fin k → TwoEdge), 2 ≤ k ∧ Function.Injective cycle ∧
        ∀ i : Fin k, dependency G (cycle i) (cycle (finRotate k i))
    let edgeCount (G : Graph) : ℕ := G.1.card + G.2.card
    let form (G : Graph) (x : Fin m → ℝ) (y : Fin n → ℝ) : ℝ :=
      G.1.sum (fun c => (x c.1 * y c.2) ^ 2) +
        G.2.sum (fun e => (x e.1.1 * y e.1.2 + x e.2.1 * y e.2.2) ^ 2)
    let Bilinear := (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ
    let hasSOS (G : Graph) (r : ℕ) : Prop :=
      ∃ f : Fin r → Bilinear, ∀ (x : Fin m → ℝ) (y : Fin n → ℝ),
        form G x y = Finset.univ.sum (fun a : Fin r => (f a x y) ^ 2)
    2 ≤ n ∧ n ≤ m ∧ ∃ G : Graph, simple G ∧ noFourCycle G ∧
      (violatesLocalOppositeCondition G ∨ violatesCrossCellCondition G) ∧
      hasSOS G (edgeCount G) ∧ (∀ r : ℕ, hasSOS G r → edgeCount G ≤ r) ∧
      ∀ H : Graph, simple H → noFourCycle H → noDisallowedCycle H →
        ¬ violatesLocalOppositeCondition H → ¬ violatesCrossCellCondition H →
        edgeCount H < edgeCount G
