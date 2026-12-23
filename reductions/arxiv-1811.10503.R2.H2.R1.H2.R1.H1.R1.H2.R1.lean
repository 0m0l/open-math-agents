import OMAReductions.R_arxiv_1811_10503_R2_H2_R1_H2_R1_H1_R1

-- Reduction arxiv-1811.10503.R2.H2.R1.H2.R1.H1.R1.H2.R1 of step arxiv-1811.10503.R2.H2.R1.H2.R1.H1.R1.H2
-- Credit: @jacklarmer

namespace OMA.R_arxiv_1811_10503_R2_H2_R1_H2_R1_H1_R1_H2_R1

/-!
Choose a generating row g and use its exponent as a coordinate in Z/m, where m is its order.
All row coordinates are units and include 1, and powering a row multiplies its coordinate by
the assigned exponent. Each directed cycle of blocking partners yields an explicit positive
integer of which m must be a divisor. Consequently the two remaining matching problems, for
the first possible n = 10 and for each n ≥ 11, run over bounded, effectively finite data.
-/

def H1 : Prop :=
  ∀ (m : ℕ) (R : Finset (ZMod m)), R.card = 8 →
    (0 < m ∧ m < 10 ^ R.card ∧ (∀ p : ℕ, p.Prime → p ∣ m → 10+1 < p) ∧
    ∃ l : Fin (R.card+1), 2 ≤ l.val ∧ ∃ k : Fin l.val → Fin 10,
      (∀ i, 1 ≤ (k i).val) ∧ m ∣ 10^l.val - ∏ i, (k i).val) → 1 ∈ R → (∀ x ∈ R, IsUnit x) →
    (∀ b ∈ R, ∃ a ∈ R, a ≠ b ∧ ∃ k : ℕ, 1 ≤ k ∧ k < 10 ∧ b * 10 = a * k) →
    ∀ E : Finset ℕ, E ⊆ Finset.Icc 1 10 → E.card = R.card → 1 ∈ E →
    ∃ e : R → E, Function.Injective e ∧
      Function.Injective (fun x : R => x.val * ((e x).val : ZMod m))

def H2 : Prop :=
  ∀ n : ℕ, 11 ≤ n → ∀ (m : ℕ) (R : Finset (ZMod m)), 8 ≤ R.card → R.card + 2 ≤ n →
    (0 < m ∧ m < n ^ R.card ∧ (∀ p : ℕ, p.Prime → p ∣ m → n+1 < p) ∧
    ∃ l : Fin (R.card+1), 2 ≤ l.val ∧ ∃ k : Fin l.val → Fin n,
      (∀ i, 1 ≤ (k i).val) ∧ m ∣ n^l.val - ∏ i, (k i).val) → 1 ∈ R → (∀ x ∈ R, IsUnit x) →
    (∀ b ∈ R, ∃ a ∈ R, a ≠ b ∧ ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ b * n = a * k) →
    ∀ E : Finset ℕ, E ⊆ Finset.Icc 1 n → E.card = R.card → 1 ∈ E →
    ∃ e : R → E, Function.Injective e ∧
      Function.Injective (fun x : R => x.val * ((e x).val : ZMod m))

open Function Finset

/-- Following a chain of blocked rows telescopes the corresponding powers. -/
theorem path_power {G : Type*} [Monoid G] (b : ℕ → G) (k : ℕ → ℕ)
    (n l : ℕ) (edge : ∀ i < l, b i ^ n = b (i+1) ^ k i) :
    b 0 ^ (n^l) = b l ^ (∏ i ∈ range l, k i) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have pre := ih (fun i hi => edge i (Nat.lt_succ_of_lt hi))
    rw [pow_succ, prod_range_succ]
    calc
      _ = (b 0 ^ (n ^ l)) ^ n := (pow_mul ..)
      _ = (b l ^ (∏ i ∈ range l, k i)) ^ n := by rw [pre]
      _ = (b l ^ n) ^ (∏ i ∈ range l, k i) := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ = (b (l+1) ^ k l) ^ (∏ i ∈ range l, k i) := by rw [edge l (by omega)]
      _ = _ := by rw [← pow_mul, Nat.mul_comm]

/-- Every closed blocking walk imposes a divisibility constraint on its row order. -/
theorem cycle_divides {G : Type*} [Group G] (b : ℕ → G) (k : ℕ → ℕ)
    (n l : ℕ) (edge : ∀ i < l, b i ^ n = b (i+1) ^ k i)
    (closed : b l = b 0) : orderOf (b 0) ∣ n^l - ∏ i ∈ range l, k i := by
  have he := path_power b k n l edge
  rw [closed] at he
  exact (pow_eq_pow_iff_modEq.mp he).symm.dvd'

private theorem small_period {α : Type*} [Fintype α] (f : α → α) (x : α)
    (moves : ∀ t, f t ≠ t) :
    ∃ t l, 2 ≤ l ∧ l ≤ Fintype.card α ∧ f^[l] t = t := by
  let value (i : Fin (Fintype.card α + 1)) := f^[i.val] x
  obtain ⟨a, b, different, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt value (by simp)
  have ordered : ∃ i j : Fin (Fintype.card α + 1), i < j ∧ value i = value j := by
    rcases lt_or_gt_of_ne different with h | h
    · exact ⟨a, b, h, eq⟩
    · exact ⟨b, a, h, eq.symm⟩
  obtain ⟨i, j, hij, same⟩ := ordered
  have lt : i.val < j.val := hij
  have bound := j.isLt
  have cyc : f^[j.val-i.val] (value i) = value i := by
    change f^[j.val-i.val] (f^[i.val] x) = f^[i.val] x
    rw [← iterate_add_apply, Nat.sub_add_cancel lt.le]
    exact same.symm
  refine ⟨value i, j.val-i.val, ?_, by omega, cyc⟩
  by_contra! h
  have one : j.val-i.val = 1 := by omega
  rw [one, iterate_one] at cyc
  exact moves _ cyc

theorem blocked_order_bound {G : Type*} [Group G] (n : ℕ) (U : Finset G)
    (nonempty : U.Nonempty)
    (blocked : ∀ b ∈ U, ∃ a ∈ U, a ≠ b ∧ ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ b ^ n = a ^ k) :
    ∃ b ∈ U, ∃ l : ℕ, 2 ≤ l ∧ l ≤ U.card ∧ ∃ k : ℕ → ℕ,
      (∀ i < l, 1 ≤ k i ∧ k i < n) ∧
      (∏ i ∈ range l, k i) < n^l ∧ orderOf b ∣ n^l - ∏ i ∈ range l, k i := by
  classical
  have next : ∀ x : U, ∃ y : U, ∃ k : ℕ, y ≠ x ∧ 1 ≤ k ∧ k < n ∧
      (x : G)^n = (y : G)^k := by
    intro x
    obtain ⟨a, ha, ne, k, low, high, eq⟩ := blocked x x.property
    exact ⟨⟨a, ha⟩, k, fun h => ne (congrArg Subtype.val h), low, high, eq⟩
  choose f weight moves low high edge using next
  obtain ⟨x, hx⟩ := nonempty
  obtain ⟨t, l, two, bound, closed⟩ := small_period f ⟨x,hx⟩ moves
  let b (i : ℕ) : G := (f^[i] t : U).val
  let k (i : ℕ) : ℕ := weight (f^[i] t)
  have edges (i : ℕ) (_ : i < l) : b i ^ n = b (i+1) ^ k i := by
    simpa only [b, k, iterate_succ_apply'] using edge (f^[i] t)
  refine ⟨t.val, t.property, l, two, by simpa using bound, k, ?_, ?_, ?_⟩
  · exact fun i _ => ⟨low _, high _⟩
  · simpa using prod_lt_prod_of_nonempty (s := range l) (f := k) (g := fun _ => n)
      (fun i _ => low (f^[i] t)) (fun i _ => high (f^[i] t)) ⟨0, by simp; omega⟩
  · have h := cycle_divides b k n l edges (by simp [b, closed])
    simpa [b] using h

/-- If every row generates the same subgroup, the bound applies to any chosen row. -/
theorem common_order_bound {G : Type*} [Group G] (n : ℕ) (U : Finset G)
    {g : G} (hg : g ∈ U)
    (common : ∀ a ∈ U, ∀ b ∈ U, Subgroup.zpowers a = Subgroup.zpowers b)
    (blocked : ∀ b ∈ U, ∃ a ∈ U, a ≠ b ∧ ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ b ^ n = a ^ k) :
    ∃ l : ℕ, 2 ≤ l ∧ l ≤ U.card ∧ ∃ k : ℕ → ℕ,
      (∀ i < l, 1 ≤ k i ∧ k i < n) ∧
      (∏ i ∈ range l, k i) < n^l ∧ orderOf g ∣ n^l - ∏ i ∈ range l, k i := by
  obtain ⟨b, hb, l, lo, hi, k, hk, hlt, hdvd⟩ := blocked_order_bound n U ⟨g,hg⟩ blocked
  have hord : orderOf g = orderOf b := by
    rw [← Nat.card_zpowers, ← Nat.card_zpowers, common g hg b hb]
  exact ⟨l, lo, hi, k, hk, hlt, hord ▸ hdvd⟩

/-- The complete parameter reduction before tabulating the eight-row case. -/
theorem ten_parameter_bounds {G : Type*} [Group G] [Finite G] (U : Finset G)
    {g : G} (hg : g ∈ U) (size : U.card ≤ 8)
    (orders : ∀ a : G, orderOf a ∉ Finset.Icc 2 11)
    (common : ∀ a ∈ U, ∀ b ∈ U, Subgroup.zpowers a = Subgroup.zpowers b)
    (blocked : ∀ b ∈ U, ∃ a ∈ U, a ≠ b ∧ ∃ k : ℕ, 1 ≤ k ∧ k < 10 ∧ b ^ 10 = a ^ k) :
    1 < orderOf g ∧ orderOf g < 100000000 ∧
    (∀ p : ℕ, p.Prime → p ∣ orderOf g → 11 < p) ∧
    ∃ l : ℕ, 2 ≤ l ∧ l ≤ 8 ∧ ∃ k : ℕ → ℕ,
      (∀ i < l, 1 ≤ k i ∧ k i ≤ 9) ∧ orderOf g ∣ 10^l - ∏ i ∈ range l, k i := by
  obtain ⟨l, hlo, hhi, k, bounds, prod_lt, divides⟩ := common_order_bound 10 U hg common blocked
  have cap : l ≤ 8 := hhi.trans size
  have pos := orderOf_pos g
  have nontriv : orderOf g ≠ 1 := by
    intro one
    obtain ⟨a, ha, ne, _⟩ := blocked g hg
    have ao : orderOf a = orderOf g := by
      rw [← Nat.card_zpowers, ← Nat.card_zpowers, common a ha g hg]
    exact ne ((orderOf_eq_one_iff.mp (ao.trans one)).trans (orderOf_eq_one_iff.mp one).symm)
  have prod_pos : 0 < ∏ i ∈ range l, k i :=
    Finset.prod_pos (fun i hi => (bounds i (mem_range.mp hi)).1)
  have le_sub := Nat.le_of_dvd (Nat.sub_pos_of_lt prod_lt) divides
  have le_pow : 10^l ≤ 10^8 := Nat.pow_le_pow_right (by decide) cap
  refine ⟨by omega, by norm_num at le_pow; omega, ?_, l, hlo, cap, k, ?_, divides⟩
  · intro p prime divisor
    by_contra! small
    apply orders (g ^ (orderOf g / p))
    rw [orderOf_pow_orderOf_div (Nat.ne_of_gt pos) divisor]
    exact Finset.mem_Icc.mpr ⟨prime.two_le, small⟩
  · intro i hi
    obtain ⟨a,b⟩ := bounds i hi
    exact ⟨a, by omega⟩

/-- A common generating row supplies unit coordinates and detects all equal powers. -/
theorem generating_coordinates {G : Type*} [Group G] [Finite G] (U : Finset G)
    (g : G) (hg : g ∈ U)
    (shared : ∀ a ∈ U, ∀ b ∈ U, Subgroup.zpowers a = Subgroup.zpowers b) :
    ∃ t : G → ZMod (orderOf g), t g = 1 ∧ Set.InjOn t U ∧
      (∀ x ∈ U, IsUnit (t x)) ∧
      ∀ x ∈ U, ∀ y ∈ U, ∀ i j : ℕ,
        x ^ i = y ^ j ↔ t x * (i : ZMod (orderOf g)) = t y * j := by
  classical
  let exp : G → ℕ := fun x => if h : ∃ k : ℕ, g ^ k = x then h.choose else 0
  have repr (x : G) (hx : x ∈ U) : g ^ exp x = x := by
    have mem : x ∈ Subgroup.zpowers g := shared x hx g hg ▸ Subgroup.mem_zpowers x
    obtain ⟨k, _, eqn⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp mem)
    have hex : ∃ k : ℕ, g ^ k = x := ⟨k,eqn⟩
    simpa only [exp,dif_pos hex] using hex.choose_spec
  let t : G → ZMod (orderOf g) := fun x => (exp x : ZMod (orderOf g))
  have convert (i j : ℕ) : g ^ i = g ^ j ↔ (i : ZMod (orderOf g)) = j :=
    pow_eq_pow_iff_modEq.trans (ZMod.natCast_eq_natCast_iff _ _ _).symm
  have detect (x : G) (hx : x ∈ U) (y : G) (hy : y ∈ U) (i j : ℕ) :
      x ^ i = y ^ j ↔ t x * (i : ZMod (orderOf g)) = t y * j := by
    calc x ^ i = y ^ j ↔ g ^ (exp x * i) = g ^ (exp y * j) := by simp [pow_mul, repr x hx, repr y hy]
         _ ↔ _ := by simpa only [Nat.cast_mul,t] using convert (exp x * i) (exp y * j)
  refine ⟨t, ?_, ?_, ?_, detect⟩
  · simpa [t] using (convert (exp g) 1).mp (by simpa using repr g hg)
  · intro x hx y hy eqn
    simpa using (detect x hx y hy 1 1).mpr (by simpa using eqn)
  · intro x hx
    apply (ZMod.isUnit_iff_coprime _ _).mpr
    apply mem_zpowers_pow_iff.mp
    rw [repr x hx, shared x hx g hg]
    exact Subgroup.mem_zpowers g

theorem common_order_rough {G : Type*} [Group G] [Finite G] (n : ℕ)
    (orders : ∀ x : G, orderOf x ∉ Finset.Icc 2 (n+1)) (g : G) :
    ∀ p : ℕ, p.Prime → p ∣ orderOf g → n + 1 < p := by
  intro p hp hd
  have bad := orders (g ^ (orderOf g / p))
  rw [orderOf_pow_orderOf_div (orderOf_pos g).ne' hd, Finset.mem_Icc] at bad
  exact lt_of_not_ge (fun le => bad ⟨hp.two_le, le⟩)

theorem residue_matching_suffices (n : ℕ) (hn : 8 ≤ n) (solve : ∀ (m : ℕ) (R : Finset (ZMod m)), 8 ≤ R.card → R.card + 2 ≤ n →
    (0 < m ∧ m < n ^ R.card ∧ (∀ p : ℕ, p.Prime → p ∣ m → n+1 < p) ∧
    ∃ l : Fin (R.card+1), 2 ≤ l.val ∧ ∃ k : Fin l.val → Fin n,
      (∀ i, 1 ≤ (k i).val) ∧ m ∣ n^l.val - ∏ i, (k i).val) → 1 ∈ R → (∀ x ∈ R, IsUnit x) →
    (∀ b ∈ R, ∃ a ∈ R, a ≠ b ∧ ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ b * n = a * k) →
    ∀ E : Finset ℕ, E ⊆ Finset.Icc 1 n → E.card = R.card → 1 ∈ E →
    ∃ e : R → E, Function.Injective e ∧
      Function.Injective (fun x : R => x.val * ((e x).val : ZMod m)))
    (G : Type) [CommGroup G] [Finite G]
    (orders : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n+1)) (U : Finset G)
    (shared : ∀ a ∈ U, ∀ b ∈ U, Subgroup.zpowers a = Subgroup.zpowers b)
    (blocked : ∀ b ∈ U, ∃ a ∈ U, a ≠ b ∧ ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ b^n = a^k)
    (room : U.card + 2 ≤ n) (size : 8 ≤ U.card) (E : Finset ℕ)
    (labels : E ⊆ Finset.Icc 1 n) (same : E.card = U.card) (identity : 1 ∈ E) :
    ∃ e : G → ℕ, (∀ x ∈ U, e x ∈ E) ∧ Set.InjOn e U ∧ Set.InjOn (fun x => x ^ e x) U := by
  classical
  obtain ⟨g,hg⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
  obtain ⟨t, tg, inj, units, detect⟩ := generating_coordinates U g hg shared
  let R := U.image t
  have card : R.card = U.card := Finset.card_image_of_injOn inj
  have image (x : G) (hx : x ∈ U) : t x ∈ R := Finset.mem_image_of_mem _ hx
  have admissible : (0 < (orderOf g) ∧ (orderOf g) < n ^ R.card ∧ (∀ p : ℕ, p.Prime → p ∣ (orderOf g) → n+1 < p) ∧
    ∃ l : Fin (R.card+1), 2 ≤ l.val ∧ ∃ k : Fin l.val → Fin n,
      (∀ i, 1 ≤ (k i).val) ∧ (orderOf g) ∣ n^l.val - ∏ i, (k i).val) := by
    obtain ⟨l, low, high, k, hk, prodlt, divides⟩ :=
      common_order_bound n U hg shared blocked
    have positive : 0 < ∏ i ∈ Finset.range l, k i := Finset.prod_pos (fun i hi =>
      (hk i (Finset.mem_range.mp hi)).1)
    have bound := Nat.le_of_dvd (Nat.sub_pos_of_lt prodlt) divides
    have mono := Nat.pow_le_pow_right (show 0 < n by omega) high
    rw [card]
    refine ⟨orderOf_pos g, by omega, common_order_rough n orders g,
      ⟨l, by omega⟩, low, fun i => ⟨k i.val, (hk i.val i.isLt).2⟩, ?_, ?_⟩
    · exact fun i => (hk i.val i.isLt).1
    · change orderOf g ∣ n ^ l - ∏ i : Fin l, k i.val
      rwa [Fin.prod_univ_eq_prod_range]
  have blockR : ∀ b ∈ R, ∃ a ∈ R, a ≠ b ∧ ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ b * n = a * k := by
    intro b hb
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨x,hx,ne,k,lo,hi,eqn⟩ := blocked y hy
    exact ⟨t x,image x hx, fun h => ne (inj hx hy h), k, lo, hi, (detect y hy x hx n k).mp eqn⟩
  obtain ⟨f, sep, rainbow⟩ := solve (orderOf g) R (card ▸ size) (card ▸ room)
    admissible (tg ▸ image g hg) (fun _ h => by obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h; exact units x hx)
    blockR E labels (same.trans card.symm) identity
  let e (x : G) : ℕ := if hx : x ∈ U then (f ⟨t x, image x hx⟩).val else 0
  have eval (x : G) (hx : x ∈ U) : e x = (f ⟨t x, image x hx⟩).val := dif_pos hx
  refine ⟨e, ?_, ?_, ?_⟩
  · intro x hx
    rw [eval x hx]
    exact (f _).property
  · intro x hx y hy eqn
    rw [eval x hx, eval y hy] at eqn
    exact inj hx hy (congrArg Subtype.val (sep (Subtype.ext eqn)))
  · intro x hx y hy eqn
    have h := (detect x hx y hy (e x) (e y)).mp eqn
    rw [eval x hx, eval y hy] at h
    exact inj hx hy (congrArg Subtype.val (@rainbow ⟨t x, image x hx⟩ ⟨t y, image y hy⟩ h))

theorem main : H1 → H2 → OMA.R_arxiv_1811_10503_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro first later n hn G _ _ orders U shared blocked room size E labels same identity
  apply residue_matching_suffices n hn ?_ G orders U shared blocked room size E labels same identity
  by_cases least : n = 10
  · subst n
    intro m R lower upper admissible norm units blockedR cols range count one
    exact first m R (by omega) admissible norm units blockedR cols range count one
  · exact later n (by omega)

end OMA.R_arxiv_1811_10503_R2_H2_R1_H2_R1_H1_R1_H2_R1
