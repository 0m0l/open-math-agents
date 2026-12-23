import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R4_H2_R1
import Mathlib

/-! Assign components to their least descendant leaves and bound the product along each path. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R4_H2_R1

open Relation

private theorem odd_edge_growth {x y : ℕ} (hx : Odd x) (hy : Odd y)
    (hx1 : 1 < x) (hd : x ∣ 1 + y) : 2 * x - 1 ≤ y := by
  obtain ⟨k, hk⟩ := hd
  have hxmod := Nat.odd_iff.mp hx
  have hymod := Nat.odd_iff.mp hy
  have hkmod : k % 2 = 0 := by
    have h := congrArg (· % 2) hk
    rw [Nat.add_mod, Nat.mul_mod, hxmod, hymod] at h
    simpa using h.symm
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk
  have hk2 : 2 ≤ k := by omega
  have hlarge := Nat.mul_le_mul_left x hk2
  omega

private theorem leaf_is_mersenne {p e k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : 0 < e) (heq : p ^ e + 1 = 2 ^ k) : ∃ j : ℕ, j.Prime ∧ p ^ e = 2 ^ j - 1 := by
  have hpodd := hp.odd_of_ne_two hp2
  have hle : p ≤ p ^ e := by
    simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ e by omega)
  have hk : 2 ≤ k := by
    by_contra! hk'
    interval_cases k <;> norm_num at heq <;> have := hp.two_le <;> omega
  have heodd : Odd e := by
    by_contra hn
    have heven : Even e := Nat.not_odd_iff_even.mp hn
    obtain ⟨t, ht⟩ := heven
    have hsq : 1 ≡ p ^ 2 [MOD 8] := (Nat.modEq_iff_dvd' (by have : 0 < p ^ 2 := pow_pos hp.pos _; omega)).mpr
      (Nat.eight_dvd_sq_sub_one_of_odd hpodd)
    have hmod := (hsq.pow t).add_right 1
    rw [one_pow, ← pow_mul, two_mul, ← ht] at hmod
    have hmod4 := hmod.of_dvd (by decide : 4 ∣ 8)
    rw [heq] at hmod4
    have hdiv : 4 ∣ 2 ^ k := by
      change (2 : ℕ) ^ 2 ∣ 2 ^ k
      exact pow_dvd_pow 2 hk
    have hzero := Nat.modEq_zero_iff_dvd.mpr hdiv
    have hbad := hmod4.trans hzero
    exact (show ¬ ((2 : ℕ) ≡ 0 [MOD 4]) by decide) hbad
  have he1 : e = 1 := by
    by_contra hn
    have hegt : 1 < e := by omega
    have hlt : p < p ^ e := by
      simpa using Nat.pow_lt_pow_right hp.one_lt hegt
    have hd : p + 1 ∣ 2 ^ k := by
      rw [← heq]
      simpa using (heodd.nat_add_dvd_pow_add_pow (x := p) (y := 1))
    obtain ⟨j, hj, hjpow⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    have hjlt : j < k := by
      have hm : 2 ^ j < 2 ^ k := by omega
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hm
    have hsq : 1 ≡ p ^ 2 [MOD 2 * (p + 1)] := by
      apply (Nat.modEq_iff_dvd' (by have : 0 < p ^ 2 := pow_pos hp.pos _; omega)).mpr
      obtain ⟨u, hu⟩ := hpodd
      refine ⟨u, Nat.sub_eq_of_eq_add ?_⟩
      rw [hu]
      ring
    obtain ⟨t, ht⟩ := heodd
    have hmod := ((hsq.pow t).mul_right p).add_right 1
    rw [one_pow, one_mul, ← pow_mul, ← pow_succ, ← ht, heq] at hmod
    have hmodulus : 2 * (p + 1) = 2 ^ (j + 1) := by rw [hjpow, pow_succ, mul_comm]
    have hzero : 2 ^ k ≡ 0 [MOD 2 * (p + 1)] :=
      Nat.modEq_zero_iff_dvd.mpr (hmodulus.symm ▸ pow_dvd_pow 2 (by omega : j + 1 ≤ k))
    have hd' := Nat.modEq_zero_iff_dvd.mp (hmod.trans hzero)
    rw [hmodulus, hjpow, Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2 : ℕ))] at hd'
    omega
  have hform : p ^ e = 2 ^ k - 1 := by omega
  have hpM : (mersenne k).Prime := by
    rw [mersenne, ← hform, he1, pow_one]
    exact hp
  exact ⟨k, hpM.of_mersenne, hform⟩

private theorem telescoping_cap (S : Finset ℕ) (A : ℕ) (hA : 1 < A)
    (hmin : ∀ x ∈ S, A ≤ x)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x < y → 2 * x - 1 ≤ y) :
    (∏ x ∈ S, ((x : ℚ) + 1) / x) ≤ ((A : ℚ) + 1) / ((A : ℚ) - 1) := by
  induction S using Finset.induction_on_min generalizing A with
  | empty =>
    simp only [Finset.prod_empty]
    have ha : (1 : ℚ) < A := by exact_mod_cast hA
    apply (le_div_iff₀ (sub_pos.mpr ha)).mpr
    linarith
  | insert x S hlt ih =>
    have hxS : x ∉ S := fun hx => (lt_irrefl x) (hlt x hx)
    have hx : A ≤ x := hmin x (Finset.mem_insert_self _ _)
    have hx1 : 1 < x := hA.trans_le hx
    have ht := ih (2 * x - 1) (by omega)
      (fun y hy => hsep x (Finset.mem_insert_self _ _) y (Finset.mem_insert_of_mem hy) (hlt y hy))
      (fun u hu v hv => hsep u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv))
    have haQ : (1 : ℚ) < A := by exact_mod_cast hA
    have hxQ : (1 : ℚ) < x := by exact_mod_cast hx1
    have haxQ : (A : ℚ) ≤ x := by exact_mod_cast hx
    have hxQ0 : (0 : ℚ) < x := by linarith
    have hxden : (0 : ℚ) < (x : ℚ) - 1 := by linarith
    have hsub : (((2 * x - 1 : ℕ) : ℚ)) = 2 * (x : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      rfl
    rw [Finset.prod_insert hxS]
    calc
      _ ≤ (((x : ℚ) + 1) / x) * (((((2 * x - 1 : ℕ) : ℚ)) + 1) /
          ((((2 * x - 1 : ℕ) : ℚ)) - 1)) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _ = ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
        rw [hsub]
        have hd : (2 * (x : ℚ) - 1 - 1) ≠ 0 := by linarith
        field_simp [ne_of_gt hxQ0, ne_of_gt hxden, hd,
          show (x : ℚ) * 2 - 1 - 1 ≠ 0 by linarith]; ring
      _ ≤ _ := by
        apply (div_le_div_iff₀ hxden (sub_pos.mpr haQ)).mpr
        nlinarith

private theorem bound_leaf_paths : H2 := by
  classical
  intro n hn htwo
  dsimp only
  intro hsupply hvaluation huniq
  let V := fun p : ℕ => p ^ n.factorization p
  let C := (n.primeFactors.erase 2).image V
  let L := C.filter (fun y => ¬ ∃ z ∈ C, z ∣ 1 + y)
  let edge := fun x y => x ∈ C ∧ y ∈ C ∧ x ∣ 1 + y
  have component : ∀ p ∈ n.primeFactors.erase 2, p.Prime ∧ p ≠ 2 ∧ 0 < n.factorization p := by
    intro p hp
    obtain ⟨hp2, hmem⟩ := Finset.mem_erase.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hmem
    exact ⟨hprime, hp2, hprime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hmem)⟩
  have codd : ∀ x ∈ C, Odd x ∧ 1 < x := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hprime, hp2, he⟩ := component p hp
    have hd : p ∣ V p := dvd_pow_self _ he.ne'
    have hle : p ≤ V p := Nat.le_of_dvd (pow_pos hprime.pos _) hd
    exact ⟨(hprime.odd_of_ne_two hp2).pow, hprime.one_lt.trans_le hle⟩
  have grow : ∀ {x y}, edge x y → 2 * x - 1 ≤ y := fun h =>
    odd_edge_growth (codd _ h.1).1 (codd _ h.2.1).1 (codd _ h.1).2 h.2.2
  have strict : ∀ {x y}, edge x y → x < y := by
    intro x y h
    have hs := grow h
    have hx := (codd x h.1).2
    omega
  have unique : Relator.RightUnique edge := by
    intro x y z hxy hxz
    obtain ⟨p, hp, he⟩ := Finset.mem_image.mp hxy.1
    obtain ⟨q, hq, hqv⟩ := Finset.mem_image.mp hxy.2.1
    obtain ⟨t, ht, htv⟩ := Finset.mem_image.mp hxz.2.1
    have hd : p ∣ x := he ▸ dvd_pow_self p (component p hp).2.2.ne'
    have hq' : p ∣ 1 + V q := by rw [hqv]; exact hd.trans hxy.2.2
    have ht' : p ∣ 1 + V t := by rw [htv]; exact hd.trans hxz.2.2
    have hqt := huniq p hp q (Finset.mem_of_mem_erase hq) t (Finset.mem_of_mem_erase ht) hq' ht'
    exact hqv.symm.trans (hqt ▸ htv)
  have reach_le : ∀ {y x}, ReflTransGen edge y x → y ≤ x := by
    intro y x h
    induction h with
    | refl => exact le_rfl
    | tail _ hstep ih => exact ih.trans (strict hstep).le
  have desc : ∀ x ∈ C, ∃ y ∈ L, ReflTransGen edge y x := by
    intro x
    induction x using Nat.strong_induction_on with
    | h x ih =>
      intro hx
      by_cases hb : ∃ z ∈ C, z ∣ 1 + x
      · obtain ⟨z, hz, hd⟩ := hb
        have hzx : edge z x := ⟨hz, hx, hd⟩
        obtain ⟨y, hy, hr⟩ := ih z (strict hzx) hz
        exact ⟨y, hy, hr.tail hzx⟩
      · exact ⟨x, Finset.mem_filter.mpr ⟨hx, hb⟩, ReflTransGen.refl⟩
  let leaf := fun x => if hx : x ∈ C then Nat.find (desc x hx) else 0
  have leaf_spec : ∀ x ∈ C, leaf x ∈ L ∧ ReflTransGen edge (leaf x) x := by
    intro x hx
    have h := Nat.find_spec (desc x hx)
    simpa only [leaf, dif_pos hx] using h
  have leaf_min : ∀ x ∈ C, ∀ y ∈ L, ReflTransGen edge y x → leaf x ≤ y := by
    intro x hx y hy hreach
    simpa only [leaf, dif_pos hx] using (Nat.find_min' (desc x hx) ⟨hy, hreach⟩)
  have leaf_self : ∀ y ∈ L, leaf y = y := by
    intro y hy
    obtain ⟨hyC, hy0⟩ := Finset.mem_filter.mp hy
    rcases (leaf_spec y hyC).2.cases_tail with he | ⟨z, _, hzy⟩
    · exact he.symm
    · exact (hy0 ⟨z, hzy.1, hzy.2.2⟩).elim
  have minimal : ∀ x ∈ C, ∀ z ∈ C, z ∣ 1 + x → leaf x ≤ leaf z := fun x hx z hz hd =>
    leaf_min x hx _ (leaf_spec z hz).1 ((leaf_spec z hz).2.tail ⟨hz, hx, hd⟩)
  have mersenne_leaf : ∀ y ∈ L, ∃ k : ℕ, k.Prime ∧ y = 2 ^ k - 1 := by
    intro y hy
    obtain ⟨hyC, hy0⟩ := Finset.mem_filter.mp hy
    obtain ⟨p, hp, hpy⟩ := Finset.mem_image.mp hyC
    rcases (1 + y).eq_two_pow_or_exists_odd_prime_and_dvd with ⟨k, hk⟩ | ⟨r, hprime, hd, hodd⟩
    · rw [← hpy, add_comm] at hk
      obtain ⟨hpp, hp2, he⟩ := component p hp
      rw [← hpy]
      exact leaf_is_mersenne hpp hp2 he hk
    · have hr2 : r ≠ 2 := fun he => by rw [he] at hodd; norm_num at hodd
      have hd' : r ∣ 1 + V p := by rwa [hpy]
      have hv := hvaluation p (Finset.mem_of_mem_erase hp) r hprime hr2 hd'
      change n.factorization r = (1 + V p).factorization r at hv
      have hrval := hprime.factorization_pos_of_dvd (by omega : 1 + V p ≠ 0) hd'
      have hrpos : 0 < n.factorization r := hv.symm ▸ hrval
      have hdvd := (hprime.pow_dvd_iff_le_factorization hn).mpr (le_refl (n.factorization r))
      have hrdvd := (dvd_pow_self r hrpos.ne').trans hdvd
      have hrmem : r ∈ n.primeFactors.erase 2 :=
        Finset.mem_erase.mpr ⟨hr2, hprime.mem_primeFactors hrdvd hn⟩
      have hrfull : V r ∣ 1 + V p :=
        (hprime.pow_dvd_iff_le_factorization (by omega : 1 + V p ≠ 0)).mpr hv.le
      rw [hpy] at hrfull
      exact (hy0 ⟨V r, Finset.mem_image.mpr ⟨r, hrmem, rfl⟩, hrfull⟩).elim
  refine ⟨leaf, fun x hx => ⟨(leaf_spec x hx).1, reach_le (leaf_spec x hx).2⟩,
    fun y hy => ⟨leaf_self y hy, mersenne_leaf y hy⟩, minimal, ?_, ?_⟩
  · intro y hy x hx hxy
    obtain ⟨hxC, hxleaf⟩ := Finset.mem_filter.mp hx
    rcases (leaf_spec x hxC).2.cases_tail with he | ⟨z, hreach, hzx⟩
    · exact (hxy (he.trans hxleaf)).elim
    · have h1 : y ≤ leaf z := hxleaf ▸ minimal x hxC z hzx.1 hzx.2.2
      have h2 : leaf z ≤ y := leaf_min z hzx.1 y hy (hxleaf ▸ hreach)
      refine ⟨z, ⟨Finset.mem_filter.mpr ⟨hzx.1, h2.antisymm h1⟩, hzx.2.2⟩, ?_⟩
      rintro w ⟨hw, hd⟩
      obtain ⟨hwC, hwleaf⟩ := Finset.mem_filter.mp hw
      have hwx : edge w x := ⟨hwC, hxC, hd⟩
      have hzreach : ReflTransGen edge y z := hxleaf ▸ hreach
      have hwreach : ReflTransGen edge y w := hwleaf ▸ (leaf_spec w hwC).2
      have immediate {u v : ℕ} (hux : edge u x) (hvx : edge v x)
          (hr : ReflTransGen edge u v) : u = v := by
        rcases hr.cases_head with he | ⟨b, hub, hbv⟩
        · exact he
        · have hbx : b = x := unique hub hux
          have hxv : x ≤ v := hbx ▸ reach_le hbv
          exact ((strict hvx).not_ge hxv).elim
      rcases ReflTransGen.total_of_right_unique unique hwreach hzreach with h | h
      · exact immediate hwx hzx h
      · exact (immediate hzx hwx h).symm
  · intro y hy S hS A hA hmin
    apply telescoping_cap S A hA hmin
    intro x hx z hz hxz
    obtain ⟨hxC, hxleaf⟩ := Finset.mem_filter.mp (hS hx)
    obtain ⟨hzC, hzleaf⟩ := Finset.mem_filter.mp (hS hz)
    have hxr : ReflTransGen edge y x := hxleaf ▸ (leaf_spec x hxC).2
    have hzr : ReflTransGen edge y z := hzleaf ▸ (leaf_spec z hzC).2
    rcases ReflTransGen.total_of_right_unique unique hxr hzr with h | h
    · rcases h.cases_head with he | ⟨v, hxv, hvz⟩
      · exact (hxz.ne he).elim
      · exact (grow hxv).trans (reach_le hvz)
    · exact (Nat.not_le_of_lt hxz (reach_le h)).elim

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R4_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R4_H2_R1.H2 :=
  OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R4_H2_R1.bound_leaf_paths
