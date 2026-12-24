import OMAReductions.R_Erdos251_erdos_251_R1

/-!
A block complexity criterion for the one-third shift.

For each starting index s, read L consecutive primes by Horner's rule in
base two. Discard the low r bits and retain the next k*m bits. The open
input H1 concerns just the number of distinct integers produced. It does
not prescribe any particular residue or frequency. Only logarithmically
many primes per window are needed if m*k is of order t.

H2, proved below, counts words omitting a digit. Applied in base q = 2^k
it supplies the digit q / 3 somewhere in a window. Earlier primes disappear
modulo 2^L, and the discarded bits absorb the parent's entire error bound.
-/

namespace OMA.R_Erdos251_erdos_251_R1_H2_R1

/-- Diversity of middle bits of finite weighted prime blocks. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ k m t : ℕ, K ≤ k ∧ 5 ≤ t ∧ k*m ≤ 2^t ∧
    let r := 2*t + 12
    let L := r + k*m
    let w (s : ℕ) := ∑ i ∈ Finset.range L,
      2^(L-1-i) * Nat.nth Nat.Prime (s+1+i)
    (2^k - 1)^m < ((Finset.range (2^t)).image
      (fun s => w s / 2^r % ((2^k)^m))).card

/-- At most (q-1)^m distinct m-digit words can avoid one specified digit. -/
def H2 : Prop :=
  ∀ q m d : ℕ, d < q → ∀ S : Finset ℕ, (∀ x ∈ S, x < q^m) →
    (q-1)^m < S.card → ∃ x ∈ S, ∃ j < m, x / q^j % q = d

theorem digit_count : H2 := by
  intro q m d hd
  have hq : 0 < q := by omega
  induction m with
  | zero =>
    intro S hS hcard
    have sub : S ⊆ Finset.range (q^0) := fun x hx => Finset.mem_range.mpr (hS x hx)
    have := Finset.card_le_card sub
    simp only [Finset.card_range, pow_zero] at this hcard
    omega
  | succ m ih =>
    intro S hS hcard
    by_cases hit : ∃ x ∈ S, x % q = d
    · obtain ⟨x, hx, he⟩ := hit
      exact ⟨x, hx, 0, by omega, by simpa using he⟩
    let T := S.image (fun x => x / q)
    let D := (Finset.range q).erase d
    have ht : ∀ y ∈ T, y < q^m := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact (Nat.div_lt_iff_lt_mul hq).mpr (by simpa [pow_succ] using hS x hx)
    have upper : S.card ≤ (T ×ˢ D).card := by
      apply Finset.card_le_card_of_injOn (fun x => (x / q, x % q))
      · intro x hx
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx,
          Finset.mem_erase.mpr ⟨fun he => hit ⟨x, hx, he⟩,
            Finset.mem_range.mpr (Nat.mod_lt x hq)⟩⟩
      · intro x _ y _ he
        obtain ⟨ha, hb⟩ := Prod.mk.inj he
        rw [← Nat.div_add_mod x q, ha, hb, Nat.div_add_mod]
    have hD : D.card = q-1 := by
      unfold D
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hd),
        Finset.card_range]
    rw [Finset.card_product, hD] at upper
    rw [pow_succ] at hcard
    have hlarge : (q-1)^m < T.card :=
      Nat.lt_of_mul_lt_mul_right (hcard.trans_le upper)
    obtain ⟨y, hy, j, hj, he⟩ := ih T ht hlarge
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    refine ⟨x, hx, j+1, by omega, ?_⟩
    rwa [Nat.div_div_eq_div_mul, ← pow_succ'] at he

/-- The full numerator and a single local window agree modulo its place value. -/
lemma window_mod (s L : ℕ) :
    (∑ i ∈ Finset.range (s+1+L), 2^(s+1+L-1-i) * Nat.nth Nat.Prime i) % 2^L =
    (∑ i ∈ Finset.range L, 2^(L-1-i) * Nat.nth Nat.Prime (s+1+i)) % 2^L := by
  rw [Finset.sum_range_add]
  have hd : 2^L ∣ ∑ i ∈ Finset.range (s+1),
      2^(s+1+L-1-i) * Nat.nth Nat.Prime i := by
    apply Finset.dvd_sum
    intro i hi
    have := Finset.mem_range.mp hi
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add, Nat.mod_mod]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show s+1+L-1-(s+1+i) = L-1-i by omega]

lemma read_digit (A W r k m j : ℕ) (hj : j < m)
    (hw : A % 2^(r+k*m) = W % 2^(r+k*m))
    (hd : W / 2^r % ((2^k)^m) / (2^k)^j % 2^k = 2^k / 3) :
    A / 2^(r+k*j) % 2^k = 2^k / 3 := by
  have hw' := congrArg (fun x : ℕ => x / 2^r) hw
  simp only [pow_add, pow_mul, Nat.mod_mul_right_div_self] at hw'
  rw [← hw'] at hd
  have he : (2^k)^m = (2^k)^j * (2^k)^(m-j) := by
    rw [← pow_add, Nat.add_sub_of_le hj.le]
  rw [he, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _
    (dvd_pow_self _ (by omega : m-j ≠ 0)), Nat.div_div_eq_div_mul,
    ← pow_mul, ← pow_add] at hd
  exact hd

lemma tail_budget (t n : ℕ) (hn : n+2 ≤ 3*2^t) :
    34 * (((n : ℝ)+2)^2 + 2*(n+2) + 3) ≤ (2:ℝ)^(2*t+12) := by
  have h : (n : ℝ)+2 ≤ 3*2^t := by exact_mod_cast hn
  have hp : (1 : ℝ) ≤ 2^t := one_le_pow₀ (by norm_num)
  have hs := pow_le_pow_left₀ (by positivity) h 2
  rw [pow_add, mul_comm 2 t, pow_mul]
  nlinarith only [h, hp, hs, sq_nonneg ((2:ℝ)^t-1)]

lemma room (t : ℕ) (ht : 5 ≤ t) : 2*t + 15 ≤ 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t _ ih => rw [pow_succ]; omega

lemma scale_prefix (n : ℕ) :
    (2:ℝ)^(n-1) * (∑ i ∈ Finset.range n, (Nat.nth Nat.Prime i : ℝ) / 2^i) =
      ((∑ i ∈ Finset.range n, 2^(n-1-i) * Nat.nth Nat.Prime i : ℕ) : ℝ) := by
  rw [Finset.mul_sum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    ← pow_sub_mul_pow (2:ℝ) (by omega : i ≤ n-1)]
  field_simp

lemma digit_interval (A b k s n : ℕ) (P E : ℝ)
    (hn : n = s+k+b+1) (hP : (2:ℝ)^(n-1)*P = A)
    (hE : E * (2:ℝ)^n ≤ (2:ℝ)^b)
    (hd : A / 2^b % 2^k = 2^k / 3) :
    ∃ z : ℕ, (2:ℝ)^k * (3*z+1) ≤ 3*2^k*2^s*P + 2 ∧
      3*(2:ℝ)^k*2^s*(P+E) ≤ 2^k*(3*z+1) + 6 := by
  let y := A / 2^b
  let z := y / 2^k
  refine ⟨z, ?_⟩
  have he : 2^k*z + 2^k/3 = y := by
    change y % 2^k = 2^k/3 at hd
    rw [← hd]
    exact Nat.div_add_mod _ _
  have h₁ : 2^k*(3*z+1) ≤ 3*y+2 := by
    rw [← he]; nlinarith [Nat.div_add_mod (2^k) 3, Nat.mod_lt (2^k) (by decide : 0 < 3)]
  have h₂ : 3*y ≤ 2^k*(3*z+1) := by
    rw [← he]; nlinarith [Nat.div_mul_le_self (2^k) 3]
  have h₁' : (2:ℝ)^k*(3*z+1) ≤ 3*y+2 := by exact_mod_cast h₁
  have h₂' : 3*(y:ℝ) ≤ 2^k*(3*z+1) := by exact_mod_cast h₂
  have hb : 0 < (2:ℝ)^b := by positivity
  have heq : (2:ℝ)^k*2^s*P*2^b = A := by
    rw [← hP, hn, Nat.add_sub_cancel, pow_add, pow_add]
    ring
  have lo : (y:ℝ) ≤ 2^k*2^s*P := by
    apply le_of_mul_le_mul_right _ hb
    rw [heq]
    exact_mod_cast Nat.div_mul_le_self A (2^b)
  have hi : (2:ℝ)^k*2^s*P < y+1 := by
    apply lt_of_mul_lt_mul_right _ hb.le
    rw [heq, add_mul, one_mul]
    exact_mod_cast Nat.lt_div_mul_add (a := A) (by positivity : 0 < 2^b)
  have err : (2:ℝ)^k*2^s*E ≤ 1 := by
    rw [hn, pow_succ, pow_add, pow_add] at hE
    apply le_of_mul_le_mul_right _ hb
    linarith only [hE, hb]
  constructor <;> linarith only [lo, hi, err, h₁', h₂']

theorem main : H1 → H2 → OMA.R_Erdos251_erdos_251_R1.H2 := by
  intro blocks count B hB
  obtain ⟨k, m, t, hk, ht, hm, hc⟩ := blocks (6*B)
  let r := 2*t+12
  let L := r+k*m
  let W (a : ℕ) := ∑ i ∈ Finset.range L, 2^(L-1-i) * Nat.nth Nat.Prime (a+1+i)
  let S := (Finset.range (2^t)).image (fun a => W a / 2^r % ((2^k)^m))
  have hq : 0 < (2:ℕ)^k := by positivity
  have hs : ∀ x ∈ S, x < (2^k)^m := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    exact Nat.mod_lt _ (by positivity)
  obtain ⟨x, hx, j, hj, hd⟩ := count (2^k) m (2^k/3) (by omega) S hs hc
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  have ha' := Finset.mem_range.mp ha
  let n := a+1+L
  let A := ∑ i ∈ Finset.range n, 2^(n-1-i) * Nat.nth Nat.Prime i
  let s := a+k*m-(k*j+k)
  let b := r+k*j
  have hpos := Nat.mul_le_mul_left k (show j+1 ≤ m from hj)
  rw [Nat.mul_add, mul_one] at hpos
  have hn : n = s+k+b+1 := by unfold n s b L; omega
  have hdig : A / 2^b % 2^k = 2^k / 3 :=
    read_digit A (W a) r k m j hj (window_mod a L) hd
  let P := ∑ i ∈ Finset.range n, (Nat.nth Nat.Prime i : ℝ) / 2^i
  let E := 34 * (((n : ℝ)+2)^2 + 2*(n+2) + 3) / 2^n
  have hsize : n+2 ≤ 3*2^t := by
    have := room t ht
    unfold n L r
    omega
  have hE : E * (2:ℝ)^n ≤ (2:ℝ)^b := by
    unfold E
    rw [div_mul_cancel₀ _ (by positivity)]
    exact (tail_budget t n hsize).trans (pow_le_pow_right₀ (by norm_num)
      (show 2*t+12 ≤ b from Nat.le_add_right _ _))
  obtain ⟨z, hlo, hhi⟩ := digit_interval A b k s n P E hn (scale_prefix n) hE hdig
  have hk' : 6*(B:ℝ) < 2^k := by exact_mod_cast hk.trans_lt Nat.lt_two_pow_self
  have hb : 0 < (B:ℝ) := by exact_mod_cast hB
  refine ⟨n, s, z, ?_⟩
  change (B:ℝ)*(3*z+1) < B*3*2^s*P+1 ∧ B*3*2^s*(P+E) < B*(3*z+1)+1
  constructor
  · apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (2:ℝ)^k)
    linarith only [mul_le_mul_of_nonneg_left hlo hb.le, hk', hb]
  · apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (2:ℝ)^k)
    linarith only [mul_le_mul_of_nonneg_left hhi hb.le, hk']

end OMA.R_Erdos251_erdos_251_R1_H2_R1
