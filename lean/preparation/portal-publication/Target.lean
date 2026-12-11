import Mathlib

-- Center of distances (note.tex, Section 1, after Bielas--Plewik--Walczyńska):
-- C(X) = {t ≥ 0 : for every x ∈ X there is y ∈ X with d(x,y) = t}.
def centerOfDistances (X : Type) [MetricSpace X] : Set ℝ :=
  {t | 0 ≤ t ∧ ∀ x : X, ∃ y : X, dist x y = t}

-- Graph whose edges are the unordered pairs {x,y}, x ≠ y, with d(x,y) = t.
-- With t = diam X this is the diametrical graph G_X (note.tex, Section 1).
def distGraph (X : Type) [MetricSpace X] (t : ℝ) : SimpleGraph X :=
  SimpleGraph.fromRel (fun x y => dist x y = t)

-- Central graph CG_X: edge {x,y}, x ≠ y, when d(x,y) ∈ C(X) (note.tex, Section 1).
def centralGraph (X : Type) [MetricSpace X] : SimpleGraph X :=
  SimpleGraph.fromRel (fun x y => dist x y ∈ centerOfDistances X)

-- Theorem 1: the implication (i) ⇒ (ii) of Dovgoshey--Rovenska Conjecture 4.2
-- fails: there is a three-central 4-point ultrametric X satisfying (i) and a
-- three-central 4-point metric space Y with fewer central edges.
def wishpool_target_prop : Prop :=
  ∃ (X : Type) (_ : MetricSpace X) (_ : Fintype X) (_ : IsUltrametricDist X),
    Fintype.card X = 4 ∧ (centerOfDistances X).ncard = 3 ∧
    -- condition (i): G_X complete bipartite on parts X_1 = {P = true},
    -- X_2 = {P = false} with min part size 2, and CG_X = G_X ∪ S_1 ∪ S_2
    -- where S_b is the star on part b centred at c b.
    (∃ (P : X → Bool) (c : Bool → X),
      min (Nat.card {x : X // P x = true}) (Nat.card {x : X // P x = false}) = 2 ∧
      (∀ b : Bool, P (c b) = b) ∧
      (∀ x y : X,
        (distGraph X (Metric.diam (Set.univ : Set X))).Adj x y ↔ P x ≠ P y) ∧
      (∀ x y : X, (centralGraph X).Adj x y ↔
        (x ≠ y ∧ (P x ≠ P y ∨ x = c (P x) ∨ y = c (P y))))) ∧
    -- failure of condition (ii)
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : Fintype Y),
      Fintype.card Y = Fintype.card X ∧ (centerOfDistances Y).ncard = 3 ∧
      (centralGraph Y).edgeSet.ncard < (centralGraph X).edgeSet.ncard
