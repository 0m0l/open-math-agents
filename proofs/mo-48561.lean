import OMAStatements.S_mo_48561

/-!
# A two-coordinate count for all four Tunnell forms

Projection to (x,z) partitions the integral representations. The residual
has at most two square roots. The fiber bijection works for every positive
diagonal ternary form, including the zero residual.
-/

open OMA.S_mo_48561

private def place (p : ℤ × ℤ) : ℤ ↪ Triple :=
  ⟨fun y => (p.1,y,p.2), by intro a b e; exact congrArg (fun t : Triple => t.2.1) e⟩

private def hits (n a b c : ℕ) : Finset Triple :=
  (pairs n).biUnion fun p => (ordinates n a b c p).map (place p)

private theorem ordinate_iff {n a b c : ℕ} (hb : 0 < b) (x y z : ℤ) :
    y ∈ ordinates n a b c (x,z) ↔ energy a b c x y z = n := by
  simp only [ordinates, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨And.right, fun he => ⟨?_, he⟩⟩
  have rem : n-(a*x.natAbs^2+c*z.natAbs^2) = b*y.natAbs^2 := by unfold energy at he; omega
  rw [rem, Nat.mul_div_cancel_left _ hb, Nat.sqrt_eq']
  cases y <;> simp <;> omega

private theorem on_axis {x : ℤ} {n : ℕ} (hx : x.natAbs^2 ≤ n) : x ∈ axis n := by
  have h := Nat.le_sqrt'.2 hx
  have bounds : -(n.sqrt : ℤ) ≤ x ∧ x ≤ (n.sqrt : ℤ) := by
    cases x <;> simp [Int.natAbs] at * <;> omega
  have hh := Int.toNat_of_nonneg (show 0 ≤ x+(n.sqrt:ℤ) by omega)
  apply Finset.mem_map.mpr
  refine ⟨(x+(n.sqrt:ℤ)).toNat, Finset.mem_range.mpr (by omega), ?_⟩
  change ((x+(n.sqrt:ℤ)).toNat:ℤ)-(n.sqrt:ℤ) = x
  omega

private theorem complete_hits {n a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (↑(hits n a b c) : Set Triple) = representations n a b c := by
  ext ⟨x,y,z⟩
  change (x,y,z) ∈ (pairs n).biUnion _ ↔ energy a b c x y z = n
  constructor
  · intro ht
    obtain ⟨⟨u,v⟩, _, hy⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨w, hw, eq⟩ := Finset.mem_map.mp hy
    change (u,w,v) = (x,y,z) at eq
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    exact (ordinate_iff hb _ _ _).1 hw
  · intro he
    have ax : x.natAbs^2 ≤ a*x.natAbs^2 := by simpa using Nat.mul_le_mul_right (x.natAbs^2) ha
    have cz : z.natAbs^2 ≤ c*z.natAbs^2 := by simpa using Nat.mul_le_mul_right (z.natAbs^2) hc
    have en := he
    unfold energy at en
    apply Finset.mem_biUnion.mpr
    refine ⟨(x,z), Finset.mem_product.mpr ⟨on_axis (x := x) (by omega), on_axis (x := z) (by omega)⟩, ?_⟩
    exact Finset.mem_map.mpr ⟨y, (ordinate_iff hb _ _ _).2 he, rfl⟩

private theorem correct {n a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    count n a b c = (representations n a b c).ncard := by
  rw [← complete_hits ha hb hc, Set.ncard_coe_finset]
  unfold count hits
  rw [Finset.card_biUnion]
  · simp
  · intro p _ q _ hpq
    apply Finset.disjoint_left.mpr
    intro t hpt hqt
    obtain ⟨y,_,hy⟩ := Finset.mem_map.mp hpt
    obtain ⟨w,_,hw⟩ := Finset.mem_map.mp hqt
    exact hpq (congrArg (fun v : Triple => (v.1,v.2.2)) (hy.trans hw.symm))

private theorem probes (n : ℕ) (hn : 0 < n) : 2 * (pairs n).card ≤ 18*n := by
  have h1 : 1 ≤ n.sqrt := Nat.sqrt_pos.2 hn
  have hS := Nat.sqrt_le n
  have hc : (axis n).card = 2*n.sqrt+1 := by simp [axis]
  rw [pairs, Finset.card_product, hc]
  have hh : 2*n.sqrt+1 ≤ 3*n.sqrt := by omega
  calc
    _ ≤ 2*((3*n.sqrt)*(3*n.sqrt)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hh hh)
    _ = 18*(n.sqrt*n.sqrt) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hS

private theorem test_correct (n : ℕ) : test n = true ↔ criterion n := by
  by_cases h : n % 2 = 1
  · simp only [test, criterion, if_pos h, decide_eq_true_eq]
    rw [correct (by decide) (by decide) (by decide), correct (by decide) (by decide) (by decide)]
  · simp only [test, criterion, if_neg h, decide_eq_true_eq]
    rw [correct (by decide) (by decide) (by decide), correct (by decide) (by decide) (by decide)]

theorem OMA.solution : type_of% @OMA.S_mo_48561.main := by
  refine ⟨fun _ _ _ _ => correct, probes, test_correct, ?_, ?_⟩
  · intro n _ h reject hcon
    have pass := (test_correct n).2 (h hcon)
    simp [reject] at pass
  · intro n _ h
    exact (test_correct n).trans h.symm
