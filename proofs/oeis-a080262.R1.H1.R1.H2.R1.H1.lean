import OMAReductions.R_oeis_a080262_R1_H1_R1_H2_R1

/-!
Proof of `H1` (Lebesgue 1850, even base), written from scratch.

If `a ^ 2 + 1 = c ^ q` with `a` even and `q` an odd prime, then in `ℤ[i]` the factors `a + i` and
`a - i` are coprime (explicit Bézout identity, as `a ^ 2 + 1` is odd), so `a + i` is a unit times a
`q`-th power; every unit is a `q`-th power, so `a + i = e ^ q`. Then `e - ē ∣ (a + i) - (a - i) = 2i`
forces `Im e = ±1`, and `e = (Im e) i (1 + t i)` with `t = -(Im e)(Re e)` even and nonzero. Taking
imaginary parts, `Re ((1 + t i) ^ q) = ±1`. Expanding, `Re ((1 + t i) ^ q) = 1 - C(q,2) t^2 + R`
where `2 ^ (v + 1) t ^ 2 ∣ R`, `v = v₂ (C(q,2))` (from `C(q,2j) (2j) (2j-1) = 2 C(q,2) C(q-2,2j-2)`),
which rules out both values.
-/

namespace OMA.P_oeis_a080262_R1_H1_R1_H2_R1_H1

open Zsqrtd

/-- The Gaussian integer `i`. -/
def gI : GaussianInt := ⟨0, 1⟩

@[simp] theorem gI_re : gI.re = 0 := rfl

@[simp] theorem gI_im : gI.im = 1 := rfl

theorem gI_sq : gI ^ 2 = -1 := by
  ext <;> simp [gI, sq]

theorem gI_pow_four : gI ^ 4 = 1 := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, gI_sq]
  norm_num

theorem re_gI_pow (k : ℕ) :
    (gI ^ k).re = if k % 4 = 0 then 1 else if k % 4 = 2 then -1 else 0 := by
  have h : gI ^ k = gI ^ (k % 4) := by
    conv_lhs => rw [← Nat.mod_add_div k 4, pow_add, pow_mul, gI_pow_four, one_pow, mul_one]
  rw [h]
  have h4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases h4 with h4 | h4 | h4 | h4 <;> rw [h4] <;> simp [gI, pow_succ]

/-- `Re` as an additive map. -/
def reHom : GaussianInt →+ ℤ where
  toFun := Zsqrtd.re
  map_zero' := rfl
  map_add' := fun _ _ => rfl

theorem re_term (t : ℤ) (q k : ℕ) :
    (((t : GaussianInt) * gI) ^ k * 1 ^ (q - k) * (q.choose k : GaussianInt)).re =
      t ^ k * (q.choose k : ℤ) * (gI ^ k).re := by
  have : ((t : GaussianInt) * gI) ^ k * 1 ^ (q - k) * (q.choose k : GaussianInt) =
      ((t ^ k * (q.choose k : ℤ) : ℤ) : GaussianInt) * gI ^ k := by
    push_cast
    ring
  rw [this, re_smul]

theorem re_expand (t : ℤ) (q : ℕ) :
    ((1 + (t : GaussianInt) * gI) ^ q).re =
      ∑ k ∈ Finset.range (q + 1), t ^ k * (q.choose k : ℤ) * (gI ^ k).re := by
  rw [add_comm, add_pow]
  change reHom _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl (fun k _ => re_term t q k)

theorem choose_identity (n i : ℕ) :
    (n + 2).choose (2 * i + 2) * (2 * i + 2) * (2 * i + 1) =
      2 * (n + 2).choose 2 * n.choose (2 * i) := by
  have h1 := Nat.add_one_mul_choose_eq (n + 1) (2 * i + 1)
  have h2 := Nat.add_one_mul_choose_eq n (2 * i)
  have h3 := Nat.add_one_mul_choose_eq (n + 1) 1
  rw [Nat.choose_one_right] at h3
  calc (n + 2).choose (2 * i + 2) * (2 * i + 2) * (2 * i + 1)
      = (n + 1 + 1) * (n + 1).choose (2 * i + 1) * (2 * i + 1) := by rw [h1]
    _ = (n + 1 + 1) * ((n + 1).choose (2 * i + 1) * (2 * i + 1)) := by ring
    _ = (n + 1 + 1) * ((n + 1) * n.choose (2 * i)) := by rw [← h2]
    _ = ((n + 1 + 1) * (n + 1)) * n.choose (2 * i) := by ring
    _ = 2 * (n + 2).choose 2 * n.choose (2 * i) := by rw [h3]; ring

theorem two_mul_lt_pow (j : ℕ) (hj : 2 ≤ j) : 2 * j < 2 ^ (2 * j - 1) := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have e : 2 ^ (2 * (j + 1) - 1) = 4 * 2 ^ (2 * j - 1) := by
      rw [show 2 * (j + 1) - 1 = (2 * j - 1) + 2 by omega, pow_add]
      ring
    rw [e]
    omega

theorem key_dvd (q j : ℕ) (hq : 3 ≤ q) (hj : 2 ≤ j) :
    2 ^ (padicValNat 2 (q.choose 2) + 1) ∣ 4 ^ (j - 1) * q.choose (2 * j) := by
  set v := padicValNat 2 (q.choose 2)
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 2 := ⟨q - 2, by omega⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hid := choose_identity n i
  have h2v : 2 ^ v ∣ (n + 2).choose 2 := pow_padicValNat_dvd
  have hA : 2 ^ (v + 1) ∣ (n + 2).choose (2 * i + 2) * (2 * i + 2) * (2 * i + 1) := by
    rw [hid, pow_succ, mul_comm (2 ^ v) 2, mul_assoc]
    exact mul_dvd_mul_left 2 (Dvd.dvd.mul_right h2v _)
  obtain ⟨s, o, ho, hso⟩ := Nat.exists_eq_two_pow_mul_odd (n := 2 * i + 2) (by omega)
  have hodd : Odd (o * (2 * i + 1)) := ho.mul ⟨i, rfl⟩
  have hcop : Nat.Coprime (2 ^ (v + 1)) (o * (2 * i + 1)) :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hodd)
  have hB : 2 ^ (v + 1) ∣ ((n + 2).choose (2 * i + 2) * 2 ^ s) * (o * (2 * i + 1)) := by
    have e : ((n + 2).choose (2 * i + 2) * 2 ^ s) * (o * (2 * i + 1)) =
        (n + 2).choose (2 * i + 2) * (2 * i + 2) * (2 * i + 1) := by
      rw [hso]; ring
    rw [e]
    exact hA
  have hC := hcop.dvd_of_dvd_mul_right hB
  have hs : s ≤ 2 * i := by
    have hle : 2 ^ s ≤ 2 * i + 2 := Nat.le_of_dvd (by omega) ⟨o, hso⟩
    have hlt := two_mul_lt_pow (i + 1) (by omega)
    by_contra hc
    have : 2 ^ (2 * (i + 1) - 1) ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h4 : 2 ^ s ∣ 4 ^ (i + 1 - 1) := by
    rw [show i + 1 - 1 = i by omega, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact pow_dvd_pow 2 (by omega)
  rw [show 2 * (i + 1) = 2 * i + 2 by ring, mul_comm]
  exact hC.trans (mul_dvd_mul_left _ h4)

theorem core (t : ℤ) (ht : Even t) (ht0 : t ≠ 0) (q : ℕ) (hq3 : 3 ≤ q) (hqo : Odd q) :
    ((1 + (t : GaussianInt) * gI) ^ q).re ≠ 1 ∧ ((1 + (t : GaussianInt) * gI) ^ q).re ≠ -1 := by
  set v := padicValNat 2 (q.choose 2) with hv
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 3 := ⟨q - 3, by omega⟩
  set S := ∑ i ∈ Finset.range (m + 1),
    t ^ (i + 1 + 1 + 1) * ((m + 3).choose (i + 1 + 1 + 1) : ℤ) * (gI ^ (i + 1 + 1 + 1)).re with hS
  have hA : ((1 + (t : GaussianInt) * gI) ^ (m + 3)).re =
      S - t ^ 2 * ((m + 3).choose 2 : ℤ) + 1 := by
    rw [re_expand, Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ', ← hS]
    simp [re_gI_pow]
    ring
  obtain ⟨r, hr⟩ := ht
  have ht2 : (4 : ℤ) ∣ t ^ 2 := ⟨r ^ 2, by rw [hr]; ring⟩
  have hD : ((2 : ℤ) ^ (v + 1) * t ^ 2) ∣ S := by
    apply Finset.dvd_sum
    intro i _
    set k := i + 1 + 1 + 1 with hk
    rcases Nat.even_or_odd k with hke | hko
    · obtain ⟨j, hj⟩ := hke
      have hj2 : 2 ≤ j := by omega
      have hkey := key_dvd (m + 3) j (by omega) hj2
      have hkeyZ : ((2 : ℤ) ^ (v + 1)) ∣ (4 : ℤ) ^ (j - 1) * ((m + 3).choose (2 * j) : ℤ) := by
        exact_mod_cast hkey
      have h4 : (4 : ℤ) ^ (j - 1) ∣ (t ^ 2) ^ (j - 1) := pow_dvd_pow_of_dvd ht2 _
      have h5 : ((2 : ℤ) ^ (v + 1)) ∣ (t ^ 2) ^ (j - 1) * ((m + 3).choose (2 * j) : ℤ) :=
        hkeyZ.trans (mul_dvd_mul_right h4 _)
      have e : t ^ k * ((m + 3).choose k : ℤ) * (gI ^ k).re =
          t ^ 2 * ((t ^ 2) ^ (j - 1) * ((m + 3).choose (2 * j) : ℤ)) * (gI ^ k).re := by
        have ht2j : t ^ (2 * j) = t ^ 2 * (t ^ 2) ^ (j - 1) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          omega
        rw [show k = 2 * j by omega, ht2j]
        ring
      rw [e, mul_comm ((2 : ℤ) ^ (v + 1)) (t ^ 2)]
      exact Dvd.dvd.mul_right (mul_dvd_mul_left _ h5) _
    · have h0 : (gI ^ k).re = 0 := by
        rw [re_gI_pow]
        obtain ⟨j, hj⟩ := hko
        have : k % 4 = 1 ∨ k % 4 = 3 := by omega
        rcases this with h | h <;> simp [h]
      rw [h0, mul_zero]
      exact dvd_zero _
  have hc2 : (m + 3).choose 2 ≠ 0 := (Nat.choose_pos (by omega)).ne'
  constructor
  · intro h1
    rw [hA] at h1
    have hSeq : S = t ^ 2 * ((m + 3).choose 2 : ℤ) := by linarith
    rw [hSeq, mul_comm ((2 : ℤ) ^ (v + 1)) (t ^ 2)] at hD
    have h' : ((2 : ℤ) ^ (v + 1)) ∣ ((m + 3).choose 2 : ℤ) :=
      (mul_dvd_mul_iff_left (pow_ne_zero 2 ht0)).mp hD
    have h'' : 2 ^ (v + 1) ∣ (m + 3).choose 2 := by exact_mod_cast h'
    exact pow_succ_padicValNat_not_dvd hc2 h''
  · intro h1
    rw [hA] at h1
    obtain ⟨w, hw⟩ := hD
    have e1 : S = 4 * (2 ^ (v + 1) * r ^ 2 * w) := by rw [hw, hr]; ring
    have e2 : t ^ 2 * ((m + 3).choose 2 : ℤ) = 4 * (r ^ 2 * ((m + 3).choose 2 : ℤ)) := by
      rw [hr]; ring
    rw [e1, e2] at h1
    generalize 2 ^ (v + 1) * r ^ 2 * w = X at h1
    generalize r ^ 2 * ((m + 3).choose 2 : ℤ) = Y at h1
    omega

theorem units_pow_four (u : GaussianIntˣ) : (u : GaussianInt) ^ 4 = 1 := by
  have hn : Zsqrtd.norm (u : GaussianInt) = 1 :=
    (Zsqrtd.norm_eq_one_iff' (by norm_num) _).mpr u.isUnit
  generalize (u : GaussianInt) = x at hn ⊢
  obtain ⟨xr, xi⟩ := x
  rw [Zsqrtd.norm_def] at hn
  simp only at hn
  have h1 : xr * xr + xi * xi = 1 := by linarith
  have hr1 : xr * xr ≤ 1 := by nlinarith [mul_self_nonneg xi]
  have hi1 : xi * xi ≤ 1 := by nlinarith [mul_self_nonneg xr]
  have hr : -1 ≤ xr ∧ xr ≤ 1 := by constructor <;> nlinarith
  have hi : -1 ≤ xi ∧ xi ≤ 1 := by constructor <;> nlinarith
  have hr' : xr = -1 ∨ xr = 0 ∨ xr = 1 := by omega
  have hi' : xi = -1 ∨ xi = 0 ∨ xi = 1 := by omega
  rcases hr' with rfl | rfl | rfl <;> rcases hi' with rfl | rfl | rfl <;>
    first
    | (norm_num at h1; done)
    | rfl
    | decide
    | (ext <;> simp [pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul])

theorem H1_holds : OMA.R_oeis_a080262_R1_H1_R1_H2_R1.H1 := by
  intro a c q hq hq2 ha2 hae _ hac
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  have hqo : Odd q := hq.odd_of_ne_two hq2
  obtain ⟨k, hk⟩ := hae
  set z : GaussianInt := ⟨a, 1⟩ with hzdef
  set zb : GaussianInt := ⟨a, -1⟩ with hzbdef
  have hzz : z * zb = ((c : ℤ) : GaussianInt) ^ q := by
    have hc : ((c : ℤ)) ^ q = (a : ℤ) ^ 2 + 1 := by exact_mod_cast hac.symm
    rw [← Int.cast_pow, hc]
    ext
    · rw [re_intCast]
      simp only [re_mul, im_mul, z, zb]
      ring
    · rw [im_intCast]
      simp only [re_mul, im_mul, z, zb]
      ring
  have hcop : IsCoprime z zb := by
    refine ⟨⟨a, -1 + 2 * (k : ℤ) ^ 2⟩, ⟨0, -2 * (k : ℤ) ^ 2⟩, ?_⟩
    ext <;> simp [z, zb, hk] <;> ring
  obtain ⟨d, u, hdu⟩ := exists_associated_pow_of_mul_eq_pow' hcop hzz
  have hu4 := units_pow_four u
  have hqq : (q * q) % 4 = 1 := by
    have : q % 4 = 1 ∨ q % 4 = 3 := by
      obtain ⟨r, hr⟩ := hqo
      omega
    rcases this with h | h <;> simp [Nat.mul_mod, h]
  have hu : ((u : GaussianInt) ^ q) ^ q = u := by
    rw [← pow_mul, ← Nat.mod_add_div (q * q) 4, hqq, pow_add, pow_mul, hu4, one_pow, mul_one,
      pow_one]
  set e := d * (u : GaussianInt) ^ q with hedef
  have hze : z = e ^ q := by
    rw [hedef, mul_pow, hu, hdu]
  have hzbe : zb = (star e) ^ q := by
    rw [← star_pow, ← hze]
    ext <;> simp [z, zb]
  have hdiv : e - star e ∣ z - zb := by
    rw [hze, hzbe]
    exact sub_dvd_pow_sub_pow _ _ _
  obtain ⟨w, hw⟩ := hdiv
  have hes : e - star e = ⟨0, 2 * e.im⟩ := by
    ext <;> simp
    ring
  have hzz' : z - zb = ⟨0, 2⟩ := by
    ext <;> simp [z, zb] <;> ring
  rw [hes, hzz'] at hw
  have hn := congrArg Zsqrtd.norm hw
  rw [Zsqrtd.norm_mul, Zsqrtd.norm_def, Zsqrtd.norm_def] at hn
  simp only at hn
  have hN := GaussianInt.norm_nonneg w
  have hb2 : e.im ^ 2 * w.norm = 1 := by nlinarith
  have hb1 : e.im ^ 2 = 1 := by
    have h0 : 0 ≤ e.im ^ 2 := sq_nonneg _
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hb2 with h | h
    · exact h
    · nlinarith
  have hβ : e.im = 1 ∨ e.im = -1 := by
    have : (e.im - 1) * (e.im + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  -- norms
  have hnorm : (e.re ^ 2 + 1) ^ q = (a : ℤ) ^ 2 + 1 := by
    have h1 : Zsqrtd.norm z = (a : ℤ) ^ 2 + 1 := by
      rw [Zsqrtd.norm_def]; simp [z]; ring
    have h2 : Zsqrtd.norm e = e.re ^ 2 + 1 := by
      rw [Zsqrtd.norm_def]; nlinarith [hb1]
    rw [← h1, hze, ← h2]
    exact (map_pow Zsqrtd.normMonoidHom e q).symm
  have hαe : Even e.re := by
    by_contra hodd
    rw [Int.not_even_iff_odd] at hodd
    obtain ⟨r, hr⟩ := hodd
    have h2 : (2 : ℤ) ∣ (e.re ^ 2 + 1) ^ q :=
      Dvd.dvd.pow ⟨2 * r ^ 2 + 2 * r + 1, by rw [hr]; ring⟩ (by omega)
    rw [hnorm] at h2
    obtain ⟨s, hs⟩ := h2
    have h3 : (2 : ℤ) ∣ 1 := ⟨s - 2 * (k : ℤ) ^ 2, by
      have : ((a : ℕ) : ℤ) = (k : ℤ) + k := by rw [hk]; push_cast; ring
      rw [this] at hs
      linarith⟩
    norm_num at h3
  have hα0 : e.re ≠ 0 := by
    intro h0
    rw [h0] at hnorm
    simp at hnorm
    have : (a : ℤ) = 0 := by nlinarith
    omega
  set t := -e.im * e.re with htdef
  have ht : Even t := hαe.mul_left _
  have ht0 : t ≠ 0 := by
    apply mul_ne_zero _ hα0
    rcases hβ with h | h <;> rw [h] <;> norm_num
  have heq : e = ((e.im : ℤ) : GaussianInt) * gI * (1 + ((t : ℤ) : GaussianInt) * gI) := by
    have hb : e.im * e.im = 1 := by nlinarith [hb1]
    ext
    · simp [gI, htdef]
      linear_combination (-e.re) * hb
    · simp [gI]
  have hz2 : z = (((e.im : ℤ) : GaussianInt) * gI) ^ q * (1 + ((t : ℤ) : GaussianInt) * gI) ^ q := by
    rw [hze, ← mul_pow, ← heq]
  have hζ : ((((e.im : ℤ) : GaussianInt) * gI) ^ q).re = 0 := by
    obtain ⟨m, hm⟩ := hqo
    have hsq : (((e.im : ℤ) : GaussianInt) * gI) ^ 2 = -1 := by
      rw [mul_pow, gI_sq, ← Int.cast_pow, hb1]
      simp
    rw [hm, pow_succ, pow_mul, hsq]
    rcases neg_one_pow_eq_or GaussianInt m with h | h <;> rw [h] <;> simp [gI]
  have him : z.im = 1 := rfl
  rw [hz2, Zsqrtd.im_mul, hζ, zero_mul, zero_add] at him
  have hc := core t ht ht0 q hq3 hqo
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' him with ⟨_, h⟩ | ⟨_, h⟩
  · exact hc.1 h
  · exact hc.2 h

end OMA.P_oeis_a080262_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a080262_R1_H1_R1_H2_R1.H1 :=
  OMA.P_oeis_a080262_R1_H1_R1_H2_R1_H1.H1_holds
