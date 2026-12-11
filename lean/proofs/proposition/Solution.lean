import Mathlib
import Target

/-!
X has four points in two pairs: distance 1 inside a pair and 2 across pairs. It is an
ultrametric, its centre of distances is {0, 1, 2}, its diametrical graph is the complete
bipartite graph on the two pairs, and its central graph is complete (6 edges), which is the
graph described in condition (i) with one star centre in each pair.
Y is the path {0, 1, 2, 3} with the usual distance. Its centre of distances is also {0, 1, 2},
but the pair {0, 3} at distance 3 is not a central edge, so Y has fewer central edges.
-/

inductive F980P
  | p0 | p1 | p2 | p3
  deriving DecidableEq

instance f980FintypeX : Fintype F980P :=
  ⟨{.p0, .p1, .p2, .p3}, fun x => by cases x <;> simp⟩

def F980P.cls : F980P → Bool
  | .p0 => true
  | .p1 => true
  | .p2 => false
  | .p3 => false

def F980P.ctr : Bool → F980P
  | true => .p0
  | false => .p2

noncomputable def f980dX (x y : F980P) : ℝ :=
  if x = y then 0 else if x.cls = y.cls then 1 else 2

noncomputable instance f980MetricX : MetricSpace F980P where
  dist := f980dX
  dist_self x := by simp [f980dX]
  dist_comm x y := by cases x <;> cases y <;> simp [f980dX, F980P.cls]
  dist_triangle x y z := by
    cases x <;> cases y <;> cases z <;> norm_num [f980dX, F980P.cls]
  eq_of_dist_eq_zero := by
    intro x y h
    revert h
    cases x <;> cases y <;> norm_num [f980dX, F980P.cls]

theorem f980_distX (x y : F980P) : dist x y = f980dX x y := rfl

instance f980UltraX : IsUltrametricDist F980P where
  dist_triangle_max x y z := by
    simp only [f980_distX]
    cases x <;> cases y <;> cases z <;> norm_num [f980dX, F980P.cls]

inductive F980Q
  | q0 | q1 | q2 | q3
  deriving DecidableEq

instance f980FintypeY : Fintype F980Q :=
  ⟨{.q0, .q1, .q2, .q3}, fun x => by cases x <;> simp⟩

def F980Q.rk : F980Q → ℕ
  | .q0 => 0
  | .q1 => 1
  | .q2 => 2
  | .q3 => 3

noncomputable def f980dY (x y : F980Q) : ℝ := |(x.rk : ℝ) - (y.rk : ℝ)|

noncomputable instance f980MetricY : MetricSpace F980Q where
  dist := f980dY
  dist_self x := by simp [f980dY]
  dist_comm x y := by simp only [f980dY]; exact abs_sub_comm _ _
  dist_triangle x y z := by simp only [f980dY]; exact abs_sub_le _ _ _
  eq_of_dist_eq_zero := by
    intro x y h
    revert h
    cases x <;> cases y <;> norm_num [f980dY, F980Q.rk]

theorem f980_distY (x y : F980Q) : dist x y = f980dY x y := rfl

theorem f980_centerX : centerOfDistances F980P = {0, 1, 2} := by
  ext t
  simp only [centerOfDistances, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨y, hy⟩ := h .p0
    rw [f980_distX] at hy
    revert hy
    cases y <;> norm_num [f980dX, F980P.cls] <;> intro hy <;> subst hy <;> norm_num
  · rintro (rfl | rfl | rfl)
    · exact ⟨le_rfl, fun x => ⟨x, dist_self x⟩⟩
    · refine ⟨by norm_num, fun x => ?_⟩
      cases x
      · exact ⟨.p1, by norm_num [f980_distX, f980dX, F980P.cls]⟩
      · exact ⟨.p0, by norm_num [f980_distX, f980dX, F980P.cls]⟩
      · exact ⟨.p3, by norm_num [f980_distX, f980dX, F980P.cls]⟩
      · exact ⟨.p2, by norm_num [f980_distX, f980dX, F980P.cls]⟩
    · refine ⟨by norm_num, fun x => ?_⟩
      cases x
      · exact ⟨.p2, by norm_num [f980_distX, f980dX, F980P.cls]⟩
      · exact ⟨.p2, by norm_num [f980_distX, f980dX, F980P.cls]⟩
      · exact ⟨.p0, by norm_num [f980_distX, f980dX, F980P.cls]⟩
      · exact ⟨.p0, by norm_num [f980_distX, f980dX, F980P.cls]⟩

theorem f980_centerY : centerOfDistances F980Q = {0, 1, 2} := by
  ext t
  simp only [centerOfDistances, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨y, hy⟩ := h .q1
    rw [f980_distY] at hy
    revert hy
    cases y <;> norm_num [f980dY, F980Q.rk] <;> intro hy <;> subst hy <;> norm_num
  · rintro (rfl | rfl | rfl)
    · exact ⟨le_rfl, fun x => ⟨x, dist_self x⟩⟩
    · refine ⟨by norm_num, fun x => ?_⟩
      cases x
      · exact ⟨.q1, by norm_num [f980_distY, f980dY, F980Q.rk]⟩
      · exact ⟨.q0, by norm_num [f980_distY, f980dY, F980Q.rk]⟩
      · exact ⟨.q1, by norm_num [f980_distY, f980dY, F980Q.rk]⟩
      · exact ⟨.q2, by norm_num [f980_distY, f980dY, F980Q.rk]⟩
    · refine ⟨by norm_num, fun x => ?_⟩
      cases x
      · exact ⟨.q2, by norm_num [f980_distY, f980dY, F980Q.rk]⟩
      · exact ⟨.q3, by norm_num [f980_distY, f980dY, F980Q.rk]⟩
      · exact ⟨.q0, by norm_num [f980_distY, f980dY, F980Q.rk]⟩
      · exact ⟨.q1, by norm_num [f980_distY, f980dY, F980Q.rk]⟩

theorem f980_diamX : Metric.diam (Set.univ : Set F980P) = 2 := by
  apply le_antisymm
  · apply Metric.diam_le_of_forall_dist_le (by norm_num)
    intro x _ y _
    rw [f980_distX]
    cases x <;> cases y <;> norm_num [f980dX, F980P.cls]
  · have h := Metric.dist_le_diam_of_mem (Set.toFinite (Set.univ : Set F980P)).isBounded
      (Set.mem_univ F980P.p0) (Set.mem_univ F980P.p2)
    rw [f980_distX] at h
    have h2 : f980dX F980P.p0 F980P.p2 = 2 := by norm_num [f980dX, F980P.cls]
    linarith

theorem f980_centralX_top : centralGraph F980P = ⊤ := by
  ext x y
  simp only [centralGraph, SimpleGraph.fromRel_adj, SimpleGraph.top_adj, f980_centerX,
    Set.mem_insert_iff, Set.mem_singleton_iff, f980_distX]
  cases x <;> cases y <;> norm_num [f980dX, F980P.cls]

theorem f980_ncardX : (centralGraph F980P).edgeSet.ncard = 6 := by
  rw [f980_centralX_top, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  decide

theorem f980_ncardY_lt : (centralGraph F980Q).edgeSet.ncard < 6 := by
  have hsub : (centralGraph F980Q).edgeSet ⊂ (⊤ : SimpleGraph F980Q).edgeSet := by
    rw [Set.ssubset_iff_of_subset (SimpleGraph.edgeSet_subset_edgeSet.mpr le_top)]
    refine ⟨s(F980Q.q0, F980Q.q3), by simp, ?_⟩
    rw [SimpleGraph.mem_edgeSet]
    simp only [centralGraph, SimpleGraph.fromRel_adj, f980_centerY, Set.mem_insert_iff,
      Set.mem_singleton_iff, f980_distY]
    norm_num [f980dY, F980Q.rk]
  have h := Set.ncard_lt_ncard hsub
  rw [← SimpleGraph.coe_edgeFinset (⊤ : SimpleGraph F980Q), Set.ncard_coe_finset,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two] at h
  have h6 : (Fintype.card F980Q).choose 2 = 6 := by decide
  omega

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨F980P, f980MetricX, f980FintypeX, f980UltraX, by decide, ?_,
    ⟨F980P.cls, F980P.ctr, ?_, fun b => by cases b <;> rfl, ?_, ?_⟩,
    F980Q, f980MetricY, f980FintypeY, by decide, ?_, ?_⟩
  · rw [f980_centerX]
    exact Set.ncard_eq_three.mpr ⟨0, 1, 2, by norm_num, by norm_num, by norm_num, rfl⟩
  · simp only [Nat.card_eq_fintype_card]
    decide
  · intro x y
    rw [f980_diamX]
    simp only [distGraph, SimpleGraph.fromRel_adj, f980_distX]
    cases x <;> cases y <;> norm_num [f980dX, F980P.cls]
  · intro x y
    simp only [centralGraph, SimpleGraph.fromRel_adj, f980_centerX, Set.mem_insert_iff,
      Set.mem_singleton_iff, f980_distX]
    cases x <;> cases y <;> norm_num [f980dX, F980P.cls, F980P.ctr]
  · rw [f980_centerY]
    exact Set.ncard_eq_three.mpr ⟨0, 1, 2, by norm_num, by norm_num, by norm_num, rfl⟩
  · rw [f980_ncardX]
    exact f980_ncardY_lt
