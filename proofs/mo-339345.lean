import OMAStatements.S_mo_339345

open OMA.S_mo_339345

namespace OMA.P_mo_339345

abbrev oneVal : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)

lemma oneVal_ne_one : oneVal ≠ 1 := by decide

lemma oneVal_mul_oneVal : oneVal * oneVal = 1 := by decide

lemma mod2_eq_one_or (a : Multiplicative (ZMod 2)) : a = 1 ∨ a = oneVal := by
  have h : Multiplicative.toAdd a = 0 ∨ Multiplicative.toAdd a = 1 := by
    generalize Multiplicative.toAdd a = x
    fin_cases x
    · left; rfl
    · right; rfl
  rcases h with h | h
  · left; exact Multiplicative.toAdd.injective (by simpa using h)
  · right; exact Multiplicative.toAdd.injective (by simpa using h)

lemma mod2_mul_self (a : Multiplicative (ZMod 2)) : a * a = 1 := by
  rcases mod2_eq_one_or a with rfl | rfl <;> decide

lemma mod2_inv (a : Multiplicative (ZMod 2)) : a⁻¹ = a := by
  rcases mod2_eq_one_or a with rfl | rfl <;> decide

lemma mod2_mul_eq_oneVal_of_ne {a b : Multiplicative (ZMod 2)} (h : a ≠ b) : a * b = oneVal := by
  rcases mod2_eq_one_or a with rfl | rfl <;> rcases mod2_eq_one_or b with rfl | rfl
  · exact absurd rfl h
  · decide
  · decide
  · exact absurd rfl h

def unitsToMod2 : ℤˣ →* Multiplicative (ZMod 2) where
  toFun u := if u = 1 then 1 else oneVal
  map_one' := by simp
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;> decide

lemma unitsToMod2_eq_one_iff (u : ℤˣ) : unitsToMod2 u = 1 ↔ u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

def sgnProd (n : ℕ) : HyperOct n →* Multiplicative (ZMod 2) where
  toFun x := ∏ i : Fin n, x.left i
  map_one' := by simp
  map_mul' x y := by
    change ∏ i : Fin n, (x.left i * y.left (x.right⁻¹ i)) = (∏ i, x.left i) * (∏ i, y.left i)
    rw [Finset.prod_mul_distrib]
    congr 1
    exact Equiv.prod_comp x.right⁻¹ y.left

def permSign (n : ℕ) : HyperOct n →* Multiplicative (ZMod 2) :=
  unitsToMod2.comp (Equiv.Perm.sign.comp SemidirectProduct.rightHom)

lemma permSign_eq_one_iff {n : ℕ} (x : HyperOct n) :
    permSign n x = 1 ↔ x.right ∈ alternatingGroup (Fin n) := by
  simp [permSign, unitsToMod2_eq_one_iff, Equiv.Perm.mem_alternatingGroup]

lemma conj_inl {n : ℕ} (g : HyperOct n) (v : Sgn n) :
    g * SemidirectProduct.inl v * g⁻¹ = SemidirectProduct.inl (permAct n g.right v) := by
  apply SemidirectProduct.ext
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.inv_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, SemidirectProduct.mul_right, mul_one]
    have h1 : permAct n g.right (permAct n g.right⁻¹ g.left⁻¹) = g.left⁻¹ := by
      rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      rfl
    rw [h1, mul_assoc, mul_comm (permAct n g.right v), ← mul_assoc, mul_inv_cancel, one_mul]
  · simp [SemidirectProduct.mul_right, SemidirectProduct.inv_right, SemidirectProduct.right_inl]

def basisVec {n : ℕ} (i : Fin n) : Sgn n := fun j => if j = i then oneVal else 1

def pairVec {n : ℕ} (i j : Fin n) : Sgn n := basisVec i * basisVec j

def allOnes (n : ℕ) : Sgn n := fun _ => oneVal

lemma prod_basisVec {n : ℕ} (i : Fin n) : ∏ k : Fin n, basisVec i k = oneVal := by
  simp [basisVec]

lemma prod_pairVec {n : ℕ} (i j : Fin n) : ∏ k : Fin n, pairVec i j k = 1 := by
  change ∏ k : Fin n, (basisVec i k * basisVec j k) = 1
  rw [Finset.prod_mul_distrib, prod_basisVec, prod_basisVec, oneVal_mul_oneVal]

lemma permAct_basisVec {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    permAct n σ (basisVec i) = basisVec (σ i) := by
  funext j
  change basisVec i (σ⁻¹ j) = basisVec (σ i) j
  by_cases h : j = σ i
  · subst h; simp [basisVec]
  · have h' : σ⁻¹ j ≠ i := by
      intro hc; apply h; rw [← hc]; simp
    simp [basisVec, h]; exact h'

lemma permAct_pairVec {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    permAct n σ (pairVec i j) = pairVec (σ i) (σ j) := by
  simp [pairVec, map_mul, permAct_basisVec]

lemma pairVec_self {n : ℕ} (i : Fin n) : pairVec i i = 1 := by
  funext k
  change basisVec i k * basisVec i k = 1
  exact mod2_mul_self _

-- The 9 normal subgroups
def N_bot (n : ℕ) : Subgroup (HyperOct n) := ⊥

def N_diag (n : ℕ) : Subgroup (HyperOct n) where
  carrier := {x | x.right = 1 ∧ ∀ i j : Fin n, x.left i = x.left j}
  one_mem' := ⟨rfl, fun _ _ => rfl⟩
  mul_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨by simp [SemidirectProduct.mul_right, hx1, hy1], fun i j => ?_⟩
    change x.left i * y.left (x.right⁻¹ i) = x.left j * y.left (x.right⁻¹ j)
    rw [hx2 i j, hy2 (x.right⁻¹ i) (x.right⁻¹ j)]
  inv_mem' := by
    rintro x ⟨hx1, hx2⟩
    refine ⟨by simp [SemidirectProduct.inv_right, hx1], fun i j => ?_⟩
    change (x.left (x.right⁻¹⁻¹ i))⁻¹ = (x.left (x.right⁻¹⁻¹ j))⁻¹
    rw [hx2 (x.right⁻¹⁻¹ i) (x.right⁻¹⁻¹ j)]

def N_E (n : ℕ) : Subgroup (HyperOct n) := (sgnProd n).ker ⊓ SemidirectProduct.rightHom.ker
def N_V (n : ℕ) : Subgroup (HyperOct n) := SemidirectProduct.rightHom.ker
def N_EA (n : ℕ) : Subgroup (HyperOct n) := (sgnProd n).ker ⊓ (permSign n).ker
def N_VA (n : ℕ) : Subgroup (HyperOct n) := (permSign n).ker
def N_ES (n : ℕ) : Subgroup (HyperOct n) := (sgnProd n).ker
def N_K (n : ℕ) : Subgroup (HyperOct n) := (sgnProd n * permSign n).ker
def N_top (n : ℕ) : Subgroup (HyperOct n) := ⊤

lemma N_diag_normal (n : ℕ) : (N_diag n).Normal := by
  constructor
  rintro x ⟨hx1, hx2⟩ g
  have hx : x = SemidirectProduct.inl x.left := by
    apply SemidirectProduct.ext <;> simp [hx1]
  rw [hx, conj_inl]
  refine ⟨by simp, fun i j => ?_⟩
  exact hx2 (g.right⁻¹ i) (g.right⁻¹ j)

lemma N_bot_normal (n : ℕ) : (N_bot n).Normal := Subgroup.normal_bot
lemma N_E_normal (n : ℕ) : (N_E n).Normal := Subgroup.normal_inf_normal _ _
lemma N_V_normal (n : ℕ) : (N_V n).Normal := MonoidHom.normal_ker _
lemma N_EA_normal (n : ℕ) : (N_EA n).Normal := Subgroup.normal_inf_normal _ _
lemma N_VA_normal (n : ℕ) : (N_VA n).Normal := MonoidHom.normal_ker _
lemma N_ES_normal (n : ℕ) : (N_ES n).Normal := MonoidHom.normal_ker _
lemma N_K_normal (n : ℕ) : (N_K n).Normal := MonoidHom.normal_ker _
lemma N_top_normal (n : ℕ) : (N_top n).Normal := Subgroup.normal_top

lemma N_E_le_of_pairVec_mem {n : ℕ} (hn : 1 ≤ n) {N : Subgroup (HyperOct n)} [N.Normal]
    {a b : Fin n} (hab : a ≠ b) (hmem : SemidirectProduct.inl (pairVec a b) ∈ N) :
    N_E n ≤ N := by
  have hall : ∀ i j : Fin n, SemidirectProduct.inl (pairVec i j) ∈ N := by
    intro i j
    by_cases hij : i = j
    · subst hij; rw [pairVec_self, map_one]; exact N.one_mem
    · let σ₁ : Equiv.Perm (Fin n) := Equiv.swap a i
      let σ₂ : Equiv.Perm (Fin n) := Equiv.swap (σ₁ b) j
      let σ : Equiv.Perm (Fin n) := σ₂ * σ₁
      have hσ₁a : σ₁ a = i := Equiv.swap_apply_left a i
      have hσ₁b : σ₁ b ≠ i := by
        intro hc
        exact hab (σ₁.injective (hσ₁a.trans hc.symm))
      have hσa : σ a = i := by
        change σ₂ (σ₁ a) = i
        rw [hσ₁a]
        exact Equiv.swap_apply_of_ne_of_ne hσ₁b.symm hij
      have hσb : σ b = j := by
        change σ₂ (σ₁ b) = j
        exact Equiv.swap_apply_left _ _
      have hconj := Subgroup.Normal.conj_mem ‹N.Normal› _ hmem (SemidirectProduct.inr σ)
      rw [conj_inl, SemidirectProduct.right_inr, permAct_pairVec, hσa, hσb] at hconj
      exact hconj
  intro x hx
  rcases hx with ⟨hxprod, hxright⟩
  change ∏ k : Fin n, x.left k = 1 at hxprod
  change x.right = 1 at hxright
  let i0 : Fin n := ⟨0, by omega⟩
  let f : Fin n → Sgn n := fun k => if x.left k = 1 then 1 else pairVec k i0
  have hf_mem : ∀ k, SemidirectProduct.inl (f k) ∈ N := by
    intro k
    dsimp [f]
    split_ifs
    · rw [map_one]; exact N.one_mem
    · exact hall k i0
  have hprod_mem : SemidirectProduct.inl (∏ k : Fin n, f k) ∈ N :=
    (N.comap SemidirectProduct.inl).prod_mem (fun k _ => hf_mem k)
  have hfeq : ∀ j : Fin n, j ≠ i0 → (∏ k : Fin n, f k) j = x.left j := by
    intro j hj
    rw [Finset.prod_apply]
    rw [Finset.prod_eq_single j]
    · dsimp [f]
      split_ifs with h
      · exact h.symm
      · simp [pairVec, basisVec, hj]
        rcases mod2_eq_one_or (x.left j) with h1 | h1
        · exact absurd h1 h
        · exact h1.symm
    · intro k _ hkj
      dsimp [f]
      split_ifs
      · rfl
      · simp [pairVec, basisVec, Ne.symm hkj, hj]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hprod_f : ∏ j : Fin n, (∏ k : Fin n, f k) j = 1 := by
    simp_rw [Finset.prod_apply]
    rw [Finset.prod_comm]
    apply Finset.prod_eq_one
    intro k _
    dsimp [f]
    split_ifs
    · simp
    · exact prod_pairVec k i0
  have hfi0 : (∏ k : Fin n, f k) i0 = x.left i0 := by
    have h1 := hprod_f.trans hxprod.symm
    rw [← Finset.mul_prod_erase Finset.univ (fun j => (∏ k, f k) j) (Finset.mem_univ i0)] at h1
    rw [← Finset.mul_prod_erase Finset.univ (fun j => x.left j) (Finset.mem_univ i0)] at h1
    have herase : ∏ j ∈ Finset.univ.erase i0, (∏ k, f k) j = ∏ j ∈ Finset.univ.erase i0, x.left j := by
      apply Finset.prod_congr rfl
      intro j hj
      exact hfeq j (Finset.ne_of_mem_erase hj)
    rw [herase] at h1
    exact mul_right_cancel h1
  have hxeq : x = SemidirectProduct.inl (∏ k : Fin n, f k) := by
    apply SemidirectProduct.ext
    · funext j
      by_cases hj : j = i0
      · subst hj; exact hfi0.symm
      · exact (hfeq j hj).symm
    · simp [hxright]
  rw [hxeq]
  exact hprod_mem

lemma classify_le_V {n : ℕ} (hn : 5 ≤ n) {N : Subgroup (HyperOct n)} [N.Normal] (hV : N ≤ N_V n) :
    N = N_bot n ∨ N = N_diag n ∨ N = N_E n ∨ N = N_V n := by
  by_cases hdiag : N ≤ N_diag n
  · by_cases hall : SemidirectProduct.inl (allOnes n) ∈ N
    · right; left
      apply le_antisymm hdiag
      rintro x ⟨hx1, hx2⟩
      let i0 : Fin n := ⟨0, by omega⟩
      rcases mod2_eq_one_or (x.left i0) with h0 | h0
      · have hx : x = 1 := by
          apply SemidirectProduct.ext
          · funext j; rw [hx2 j i0, h0]; rfl
          · exact hx1
        rw [hx]; exact N.one_mem
      · have hx : x = SemidirectProduct.inl (allOnes n) := by
          apply SemidirectProduct.ext
          · funext j; rw [hx2 j i0, h0]; rfl
          · exact hx1
        rw [hx]; exact hall
    · left
      apply le_antisymm _ bot_le
      intro x hx
      rcases hdiag hx with ⟨hx1, hx2⟩
      let i0 : Fin n := ⟨0, by omega⟩
      rcases mod2_eq_one_or (x.left i0) with h0 | h0
      · change x = 1
        apply SemidirectProduct.ext
        · funext j; rw [hx2 j i0, h0]; rfl
        · exact hx1
      · exfalso; apply hall
        have hx' : SemidirectProduct.inl (allOnes n) = x := by
          apply SemidirectProduct.ext
          · funext j; rw [hx2 j i0, h0]; rfl
          · exact hx1.symm
        rw [hx']; exact hx
  · have hE : N_E n ≤ N := by
      have hex : ∃ x ∈ N, x ∉ N_diag n := Set.not_subset.mp hdiag
      rcases hex with ⟨x, hxN, hxnd⟩
      have hx1 : x.right = 1 := hV hxN
      have hne : ∃ i j : Fin n, x.left i ≠ x.left j := by
        by_contra h
        push Not at h
        exact hxnd ⟨hx1, h⟩
      rcases hne with ⟨i, j, hij⟩
      have hij' : i ≠ j := fun hc => hij (by rw [hc])
      let σ : Equiv.Perm (Fin n) := Equiv.swap i j
      have hconj := Subgroup.Normal.conj_mem ‹N.Normal› x hxN (SemidirectProduct.inr σ)
      have hmem : x * (SemidirectProduct.inr σ * x * (SemidirectProduct.inr σ)⁻¹) ∈ N :=
        N.mul_mem hxN hconj
      have hxeq : x = SemidirectProduct.inl x.left := by
        apply SemidirectProduct.ext <;> simp [hx1]
      have hprod_eq : x * (SemidirectProduct.inr σ * x * (SemidirectProduct.inr σ)⁻¹) =
          SemidirectProduct.inl (pairVec i j) := by
        rw [hxeq, conj_inl, SemidirectProduct.right_inr, ← map_mul]
        congr 1
        funext k
        change x.left k * x.left (σ⁻¹ k) = basisVec i k * basisVec j k
        rw [Equiv.swap_inv]
        by_cases hki : k = i
        · subst hki
          simp [basisVec, hij', mod2_mul_eq_oneVal_of_ne hij]
        · by_cases hkj : k = j
          · subst hkj
            simp [basisVec, Ne.symm hij', mod2_mul_eq_oneVal_of_ne hij.symm]
          · simp [Equiv.swap_apply_of_ne_of_ne hki hkj, basisVec, hki, hkj, mod2_mul_self]
      rw [hprod_eq] at hmem
      exact N_E_le_of_pairVec_mem (by omega) hij' hmem
    by_cases hEs : N ≤ N_E n
    · right; right; left; exact le_antisymm hEs hE
    · right; right; right
      apply le_antisymm hV
      have hex : ∃ x ∈ N, x ∉ N_E n := Set.not_subset.mp hEs
      rcases hex with ⟨x, hxN, hxnE⟩
      have hxprod : sgnProd n x = oneVal := by
        rcases mod2_eq_one_or (sgnProd n x) with h | h
        · exfalso; exact hxnE ⟨h, hV hxN⟩
        · exact h
      intro z hzV
      rcases mod2_eq_one_or (sgnProd n z) with hz1 | hz1
      · exact hE ⟨hz1, hzV⟩
      · have hzx : z * x⁻¹ ∈ N_E n := by
          refine ⟨?_, ?_⟩
          · change sgnProd n (z * x⁻¹) = 1
            rw [map_mul, map_inv, hz1, hxprod, mod2_inv, oneVal_mul_oneVal]
          · change (z * x⁻¹).right = 1
            have hx1 : x.right = 1 := hV hxN
            have hz1' : z.right = 1 := hzV
            simp [SemidirectProduct.mul_right, SemidirectProduct.inv_right, hx1, hz1']
        have hmul := N.mul_mem (hE hzx) hxN
        simpa using hmul

lemma classify_ge_EA {n : ℕ} (hn : 5 ≤ n) {N : Subgroup (HyperOct n)} (hEA : N_EA n ≤ N) :
    N = N_EA n ∨ N = N_VA n ∨ N = N_ES n ∨ N = N_K n ∨ N = N_top n := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1]
  let a : HyperOct n := SemidirectProduct.inl (basisVec i0)
  let b : HyperOct n := SemidirectProduct.inr (Equiv.swap i0 i1)
  let c : HyperOct n := a * b
  have ha_s : sgnProd n a = oneVal := prod_basisVec i0
  have ha_p : permSign n a = 1 := by simp [a, permSign]
  have hb_s : sgnProd n b = 1 := by simp [b, sgnProd]
  have hb_p : permSign n b = oneVal := by
    simp [b, permSign, Equiv.Perm.sign_swap h01, unitsToMod2]
  have hc_s : sgnProd n c = oneVal := by simp [c, map_mul, ha_s, hb_s]
  have hc_p : permSign n c = oneVal := by simp [c, map_mul, ha_p, hb_p]
  have hmem_iff : ∀ x y : HyperOct n, sgnProd n x = sgnProd n y → permSign n x = permSign n y →
      (x ∈ N ↔ y ∈ N) := by
    intro x y hs hp
    have hxy : x * y⁻¹ ∈ N_EA n := by
      refine ⟨?_, ?_⟩
      · change sgnProd n (x * y⁻¹) = 1
        rw [map_mul, map_inv, hs, mul_inv_cancel]
      · change permSign n (x * y⁻¹) = 1
        rw [map_mul, map_inv, hp, mul_inv_cancel]
    have hxyN := hEA hxy
    constructor
    · intro hx
      have : y = (x * y⁻¹)⁻¹ * x := by group
      rw [this]; exact N.mul_mem (N.inv_mem hxyN) hx
    · intro hy
      have : x = (x * y⁻¹) * y := by group
      rw [this]; exact N.mul_mem hxyN hy
  by_cases ha : a ∈ N <;> by_cases hb : b ∈ N <;> by_cases hc : c ∈ N
  · right; right; right; right
    ext x
    simp only [N_top, Subgroup.mem_top, iff_true]
    rcases mod2_eq_one_or (sgnProd n x) with hs | hs <;>
      rcases mod2_eq_one_or (permSign n x) with hp | hp
    · exact hEA ⟨hs, hp⟩
    · exact (hmem_iff x b (hs.trans hb_s.symm) (hp.trans hb_p.symm)).mpr hb
    · exact (hmem_iff x a (hs.trans ha_s.symm) (hp.trans ha_p.symm)).mpr ha
    · exact (hmem_iff x c (hs.trans hc_s.symm) (hp.trans hc_p.symm)).mpr hc
  · exact absurd (N.mul_mem ha hb) hc
  · have : b = a⁻¹ * c := by simp [c]
    exact absurd (this ▸ N.mul_mem (N.inv_mem ha) hc) hb
  · right; left
    ext x
    change x ∈ N ↔ permSign n x = 1
    rcases mod2_eq_one_or (sgnProd n x) with hs | hs <;>
      rcases mod2_eq_one_or (permSign n x) with hp | hp
    · simp [hp, hEA ⟨hs, hp⟩]
    · simp [hp, oneVal_ne_one, hmem_iff x b (hs.trans hb_s.symm) (hp.trans hb_p.symm), hb]
    · simp [hp, hmem_iff x a (hs.trans ha_s.symm) (hp.trans ha_p.symm), ha]
    · simp [hp, oneVal_ne_one, hmem_iff x c (hs.trans hc_s.symm) (hp.trans hc_p.symm), hc]
  · have : a = c * b⁻¹ := by simp [c]
    exact absurd (this ▸ N.mul_mem hc (N.inv_mem hb)) ha
  · right; right; left
    ext x
    change x ∈ N ↔ sgnProd n x = 1
    rcases mod2_eq_one_or (sgnProd n x) with hs | hs <;>
      rcases mod2_eq_one_or (permSign n x) with hp | hp
    · simp [hs, hEA ⟨hs, hp⟩]
    · simp [hs, hmem_iff x b (hs.trans hb_s.symm) (hp.trans hb_p.symm), hb]
    · simp [hs, oneVal_ne_one, hmem_iff x a (hs.trans ha_s.symm) (hp.trans ha_p.symm), ha]
    · simp [hs, oneVal_ne_one, hmem_iff x c (hs.trans hc_s.symm) (hp.trans hc_p.symm), hc]
  · right; right; right; left
    ext x
    change x ∈ N ↔ sgnProd n x * permSign n x = 1
    rcases mod2_eq_one_or (sgnProd n x) with hs | hs <;>
      rcases mod2_eq_one_or (permSign n x) with hp | hp
    · simp [hs, hp, hEA ⟨hs, hp⟩]
    · simp [hs, hp, oneVal_ne_one, hmem_iff x b (hs.trans hb_s.symm) (hp.trans hb_p.symm), hb]
    · simp [hs, hp, oneVal_ne_one, hmem_iff x a (hs.trans ha_s.symm) (hp.trans ha_p.symm), ha]
    · simp [hs, hp, oneVal_mul_oneVal, hmem_iff x c (hs.trans hc_s.symm) (hp.trans hc_p.symm), hc]
  · left
    ext x
    change x ∈ N ↔ sgnProd n x = 1 ∧ permSign n x = 1
    rcases mod2_eq_one_or (sgnProd n x) with hs | hs <;>
      rcases mod2_eq_one_or (permSign n x) with hp | hp
    · simp [hs, hp, hEA ⟨hs, hp⟩]
    · simp [hs, hp, oneVal_ne_one, hmem_iff x b (hs.trans hb_s.symm) (hp.trans hb_p.symm), hb]
    · simp [hs, hp, oneVal_ne_one, hmem_iff x a (hs.trans ha_s.symm) (hp.trans ha_p.symm), ha]
    · simp [hs, hp, oneVal_ne_one, hmem_iff x c (hs.trans hc_s.symm) (hp.trans hc_p.symm), hc]

lemma classify_normal {n : ℕ} (hn : 5 ≤ n) (N : Subgroup (HyperOct n)) [N.Normal] :
    N = N_bot n ∨ N = N_diag n ∨ N = N_E n ∨ N = N_V n ∨
    N = N_EA n ∨ N = N_VA n ∨ N = N_ES n ∨ N = N_K n ∨ N = N_top n := by
  by_cases hV : N ≤ N_V n
  · rcases classify_le_V hn hV with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · have hPnorm : (N.map SemidirectProduct.rightHom).Normal :=
      Subgroup.Normal.map ‹N.Normal› SemidirectProduct.rightHom SemidirectProduct.rightHom_surjective
    have hPnt : Nontrivial (N.map SemidirectProduct.rightHom) := by
      have hex : ∃ x ∈ N, x ∉ N_V n := Set.not_subset.mp hV
      rcases hex with ⟨x, hxN, hxnV⟩
      refine ⟨⟨⟨x.right, ⟨x, hxN, rfl⟩⟩, 1, ?_⟩⟩
      intro hc
      apply hxnV
      exact congrArg Subtype.val hc
    have hcard : 5 ≤ Nat.card (Fin n) := by simpa using hn
    have hAP : alternatingGroup (Fin n) ≤ N.map SemidirectProduct.rightHom :=
      Equiv.Perm.alternatingGroup_le_of_normal hcard hPnt
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let i2 : Fin n := ⟨2, by omega⟩
    have h01 : i0 ≠ i1 := by simp [i0, i1]
    have h12 : i1 ≠ i2 := by simp [i1, i2]
    have h02 : i0 ≠ i2 := by simp [i0, i2]
    let σ : Equiv.Perm (Fin n) := Equiv.swap i0 i1 * Equiv.swap i1 i2
    have hσA : σ ∈ alternatingGroup (Fin n) := by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap h01,
        Equiv.Perm.sign_swap h12]
      decide
    rcases hAP hσA with ⟨x, hxN, hxσ⟩
    have hxright : x.right = σ := hxσ
    let g : HyperOct n := SemidirectProduct.inl (basisVec i0)
    have hcomm_mem : g * (x * g⁻¹ * x⁻¹) ∈ N := by
      have h1 : g * x * g⁻¹ ∈ N := Subgroup.Normal.conj_mem ‹N.Normal› x hxN g
      have h2 : (g * x * g⁻¹) * x⁻¹ ∈ N := N.mul_mem h1 (N.inv_mem hxN)
      simpa [mul_assoc] using h2
    have hcomm_eq : g * (x * g⁻¹ * x⁻¹) = SemidirectProduct.inl (pairVec i0 i1) := by
      have hginv : g⁻¹ = SemidirectProduct.inl (basisVec i0) := by
        dsimp only [g]
        rw [← map_inv]
        congr 1
        funext k
        exact mod2_inv _
      rw [hginv, conj_inl, hxright, permAct_basisVec]
      have hσ0 : σ i0 = i1 := by
        change Equiv.swap i0 i1 (Equiv.swap i1 i2 i0) = i1
        rw [Equiv.swap_apply_of_ne_of_ne h01 h02, Equiv.swap_apply_left]
      rw [hσ0, ← map_mul]
      rfl
    rw [hcomm_eq] at hcomm_mem
    have hE : N_E n ≤ N := N_E_le_of_pairVec_mem (by omega) h01 hcomm_mem
    have hinrA : alternatingGroup (Fin n) ≤ N.comap SemidirectProduct.inr := by
      rw [← commutator_alternatingGroup_eq_self hcard, Subgroup.commutator_le]
      intro τ₁ hτ₁ τ₂ hτ₂
      rcases hAP hτ₁ with ⟨x₁, hx₁N, hx₁r⟩
      rcases hAP hτ₂ with ⟨x₂, hx₂N, hx₂r⟩
      let c : HyperOct n := x₁ * x₂ * x₁⁻¹ * x₂⁻¹
      have hcN : c ∈ N :=
        N.mul_mem (N.mul_mem (N.mul_mem hx₁N hx₂N) (N.inv_mem hx₁N)) (N.inv_mem hx₂N)
      have hc_right : c.right = τ₁ * τ₂ * τ₁⁻¹ * τ₂⁻¹ := by
        have h1 : x₁.right = τ₁ := hx₁r
        have h2 : x₂.right = τ₂ := hx₂r
        simp [c, SemidirectProduct.mul_right, SemidirectProduct.inv_right, h1, h2]
      have hc_sgn : sgnProd n c = 1 := by
        simp only [c, map_mul, map_inv]
        rw [mul_assoc, mul_mul_mul_comm, mul_inv_cancel, mul_inv_cancel, one_mul]
      have hdiff : SemidirectProduct.inr (τ₁ * τ₂ * τ₁⁻¹ * τ₂⁻¹) * c⁻¹ ∈ N_E n := by
        refine ⟨?_, ?_⟩
        · change sgnProd n (SemidirectProduct.inr (τ₁ * τ₂ * τ₁⁻¹ * τ₂⁻¹) * c⁻¹) = 1
          rw [map_mul, map_inv, hc_sgn, inv_one, mul_one]
          simp [sgnProd]
        · change (SemidirectProduct.inr (τ₁ * τ₂ * τ₁⁻¹ * τ₂⁻¹) * c⁻¹).right = 1
          simp [SemidirectProduct.mul_right, SemidirectProduct.inv_right, hc_right]
      have hmul := N.mul_mem (hE hdiff) hcN
      change SemidirectProduct.inr (τ₁ * τ₂ * τ₁⁻¹ * τ₂⁻¹) ∈ N
      simpa using hmul
    have hEA : N_EA n ≤ N := by
      intro z ⟨hzs, hzp⟩
      rw [← SemidirectProduct.inl_left_mul_inr_right z]
      apply N.mul_mem
      · apply hE
        exact ⟨by simpa [sgnProd] using hzs, by simp⟩
      · exact hinrA ((permSign_eq_one_iff z).mp hzp)
    rcases classify_ge_EA hn hEA with h | h | h | h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))

def normalList (n : ℕ) : Fin 9 → {N : Subgroup (HyperOct n) // N.Normal}
  | 0 => ⟨N_bot n, N_bot_normal n⟩
  | 1 => ⟨N_diag n, N_diag_normal n⟩
  | 2 => ⟨N_E n, N_E_normal n⟩
  | 3 => ⟨N_V n, N_V_normal n⟩
  | 4 => ⟨N_EA n, N_EA_normal n⟩
  | 5 => ⟨N_VA n, N_VA_normal n⟩
  | 6 => ⟨N_ES n, N_ES_normal n⟩
  | 7 => ⟨N_K n, N_K_normal n⟩
  | 8 => ⟨N_top n, N_top_normal n⟩

def idx0 {n : ℕ} (hn : 5 ≤ n) : Fin n := ⟨0, by omega⟩
def idx1 {n : ℕ} (hn : 5 ≤ n) : Fin n := ⟨1, by omega⟩
def idx2 {n : ℕ} (hn : 5 ≤ n) : Fin n := ⟨2, by omega⟩

def test1 {n : ℕ} : HyperOct n := SemidirectProduct.inl (allOnes n)
def test2 {n : ℕ} (hn : 5 ≤ n) : HyperOct n := SemidirectProduct.inl (pairVec (idx0 hn) (idx1 hn))
def test3 {n : ℕ} (hn : 5 ≤ n) : HyperOct n := SemidirectProduct.inl (basisVec (idx0 hn))
def test4 {n : ℕ} (hn : 5 ≤ n) : HyperOct n :=
  SemidirectProduct.inr (Equiv.swap (idx0 hn) (idx1 hn) * Equiv.swap (idx1 hn) (idx2 hn))
def test5 {n : ℕ} (hn : 5 ≤ n) : HyperOct n :=
  SemidirectProduct.inr (Equiv.swap (idx0 hn) (idx1 hn))
def test6 {n : ℕ} (hn : 5 ≤ n) : HyperOct n := test3 hn * test5 hn

noncomputable def normalIndex {n : ℕ} (hn : 5 ≤ n) (N : Subgroup (HyperOct n)) : Fin 9 :=
  open Classical in
  if test4 hn ∈ N then
    if test3 hn ∈ N then
      if test5 hn ∈ N then 8 else 5
    else
      if test5 hn ∈ N then 6 else if test6 hn ∈ N then 7 else 4
  else
    if test3 hn ∈ N then 3
    else if test2 hn ∈ N then 2
    else if test1 ∈ N then 1
    else 0

lemma normalIndex_normalList {n : ℕ} (hn : 5 ≤ n) (k : Fin 9) :
    normalIndex hn (normalList n k).1 = k := by
  have h01 : idx0 hn ≠ idx1 hn := by simp [idx0, idx1]
  have h12 : idx1 hn ≠ idx2 hn := by simp [idx1, idx2]
  have h02 : idx0 hn ≠ idx2 hn := by simp [idx0, idx2]
  let σ3 : Equiv.Perm (Fin n) := Equiv.swap (idx0 hn) (idx1 hn) * Equiv.swap (idx1 hn) (idx2 hn)
  have hσ3_ne : σ3 ≠ 1 := by
    intro h
    have h0 : σ3 (idx0 hn) = idx0 hn := by rw [h]; rfl
    have h1 : σ3 (idx0 hn) = idx1 hn := by
      change Equiv.swap (idx0 hn) (idx1 hn) (Equiv.swap (idx1 hn) (idx2 hn) (idx0 hn)) = idx1 hn
      rw [Equiv.swap_apply_of_ne_of_ne h01 h02, Equiv.swap_apply_left]
    exact h01 (h0.symm.trans h1)
  have hσ3_sign : permSign n (test4 hn) = 1 := by
    simp [test4, permSign, Equiv.Perm.sign_swap h01, Equiv.Perm.sign_swap h12]
  have hσ2_sign : permSign n (test5 hn) = oneVal := by
    simp [test5, permSign, Equiv.Perm.sign_swap h01, unitsToMod2]
  have he1_ne : (test1 : HyperOct n) ≠ 1 := by
    intro h
    have := congrArg (fun x : HyperOct n => x.left (idx0 hn)) h
    exact oneVal_ne_one this
  have he2_ne : test2 hn ≠ 1 := by
    intro h
    have := congrArg (fun x : HyperOct n => x.left (idx0 hn)) h
    simp [test2, pairVec, basisVec, h01] at this
  have he3_ne : test3 hn ≠ 1 := by
    intro h
    have := congrArg (fun x : HyperOct n => x.left (idx0 hn)) h
    simp [test3, basisVec] at this
  have he4_ne : test4 hn ≠ 1 := by
    intro h
    exact hσ3_ne (congrArg SemidirectProduct.right h)
  have he3_not_diag : test3 hn ∉ N_diag n := by
    rintro ⟨_, h⟩
    have := h (idx0 hn) (idx1 hn)
    simp [test3, basisVec, Ne.symm h01] at this
  have he2_not_diag : test2 hn ∉ N_diag n := by
    rintro ⟨_, h⟩
    have := h (idx0 hn) (idx2 hn)
    simp [test2, pairVec, basisVec, h01, Ne.symm h02, Ne.symm h12] at this
  have he1_diag : (test1 : HyperOct n) ∈ N_diag n := ⟨rfl, fun _ _ => rfl⟩
  have he3_sgn : sgnProd n (test3 hn) = oneVal := prod_basisVec (idx0 hn)
  have he2_sgn : sgnProd n (test2 hn) = 1 := prod_pairVec (idx0 hn) (idx1 hn)
  have he4_sgn : sgnProd n (test4 hn) = 1 := by simp [test4, sgnProd]
  have he5_sgn : sgnProd n (test5 hn) = 1 := by simp [test5, sgnProd]
  fin_cases k
  · -- 0: N_bot
    dsimp only [normalList, normalIndex]
    rw [if_neg (by simpa [N_bot] using he4_ne), if_neg (by simpa [N_bot] using he3_ne),
      if_neg (by simpa [N_bot] using he2_ne), if_neg (by simpa [N_bot] using he1_ne)]
    rfl
  · -- 1: N_diag
    have he4_nd : test4 hn ∉ N_diag n := fun ⟨h, _⟩ => hσ3_ne h
    dsimp only [normalList, normalIndex]
    rw [if_neg he4_nd, if_neg he3_not_diag, if_neg he2_not_diag, if_pos he1_diag]
    rfl
  · -- 2: N_E
    have he4_nE : test4 hn ∉ N_E n := fun ⟨_, h⟩ => hσ3_ne h
    have he3_nE : test3 hn ∉ N_E n := fun ⟨h, _⟩ => oneVal_ne_one (he3_sgn.symm.trans h)
    have he2_E : test2 hn ∈ N_E n := ⟨he2_sgn, rfl⟩
    dsimp only [normalList, normalIndex]
    rw [if_neg he4_nE, if_neg he3_nE, if_pos he2_E]
    rfl
  · -- 3: N_V
    have he4_nV : test4 hn ∉ N_V n := fun h => hσ3_ne h
    have he3_V : test3 hn ∈ N_V n := rfl
    dsimp only [normalList, normalIndex]
    rw [if_neg he4_nV, if_pos he3_V]
    rfl
  · -- 4: N_EA
    have he4_EA : test4 hn ∈ N_EA n := ⟨he4_sgn, hσ3_sign⟩
    have he3_nEA : test3 hn ∉ N_EA n := fun ⟨h, _⟩ => oneVal_ne_one (he3_sgn.symm.trans h)
    have he5_nEA : test5 hn ∉ N_EA n := fun ⟨_, h⟩ => oneVal_ne_one (hσ2_sign.symm.trans h)
    have he6_nEA : test6 hn ∉ N_EA n := by
      rintro ⟨h, _⟩
      change sgnProd n (test3 hn * test5 hn) = 1 at h
      rw [map_mul, he3_sgn, he5_sgn, mul_one] at h
      exact oneVal_ne_one h
    dsimp only [normalList, normalIndex]
    rw [if_pos he4_EA, if_neg he3_nEA, if_neg he5_nEA, if_neg he6_nEA]
    rfl
  · -- 5: N_VA
    have he4_VA : test4 hn ∈ N_VA n := hσ3_sign
    have he3_VA : test3 hn ∈ N_VA n := by simp [N_VA, test3, permSign]
    have he5_nVA : test5 hn ∉ N_VA n := fun h => oneVal_ne_one (hσ2_sign.symm.trans h)
    dsimp only [normalList, normalIndex]
    rw [if_pos he4_VA, if_pos he3_VA, if_neg he5_nVA]
    rfl
  · -- 6: N_ES
    have he4_ES : test4 hn ∈ N_ES n := he4_sgn
    have he3_nES : test3 hn ∉ N_ES n := fun h => oneVal_ne_one (he3_sgn.symm.trans h)
    have he5_ES : test5 hn ∈ N_ES n := he5_sgn
    dsimp only [normalList, normalIndex]
    rw [if_pos he4_ES, if_neg he3_nES, if_pos he5_ES]
    rfl
  · -- 7: N_K
    have he4_K : test4 hn ∈ N_K n := by
      change sgnProd n _ * permSign n _ = 1
      rw [he4_sgn, hσ3_sign, mul_one]
    have he3_nK : test3 hn ∉ N_K n := by
      intro h
      change sgnProd n _ * permSign n _ = 1 at h
      have hp : permSign n (test3 hn) = 1 := by simp [test3, permSign]
      rw [he3_sgn, hp, mul_one] at h
      exact oneVal_ne_one h
    have he5_nK : test5 hn ∉ N_K n := by
      intro h
      change sgnProd n _ * permSign n _ = 1 at h
      rw [he5_sgn, hσ2_sign, one_mul] at h
      exact oneVal_ne_one h
    have he6_K : test6 hn ∈ N_K n := by
      change sgnProd n (test3 hn * test5 hn) * permSign n (test3 hn * test5 hn) = 1
      have hp : permSign n (test3 hn) = 1 := by simp [test3, permSign]
      rw [map_mul, map_mul, he3_sgn, he5_sgn, hp, hσ2_sign, mul_one, one_mul, oneVal_mul_oneVal]
    dsimp only [normalList, normalIndex]
    rw [if_pos he4_K, if_neg he3_nK, if_neg he5_nK, if_pos he6_K]
    rfl
  · -- 8: N_top
    dsimp only [normalList, normalIndex, N_top]
    rw [if_pos (Subgroup.mem_top _), if_pos (Subgroup.mem_top _), if_pos (Subgroup.mem_top _)]
    rfl

lemma normalList_bijective {n : ℕ} (hn : 5 ≤ n) : Function.Bijective (normalList n) := by
  constructor
  · intro i j hij
    have := congrArg (fun x => normalIndex hn x.1) hij
    simpa [normalIndex_normalList hn] using this
  · rintro ⟨N, hN⟩
    have := hN
    rcases classify_normal hn N with h | h | h | h | h | h | h | h | h
    · exact ⟨0, Subtype.ext h.symm⟩
    · exact ⟨1, Subtype.ext h.symm⟩
    · exact ⟨2, Subtype.ext h.symm⟩
    · exact ⟨3, Subtype.ext h.symm⟩
    · exact ⟨4, Subtype.ext h.symm⟩
    · exact ⟨5, Subtype.ext h.symm⟩
    · exact ⟨6, Subtype.ext h.symm⟩
    · exact ⟨7, Subtype.ext h.symm⟩
    · exact ⟨8, Subtype.ext h.symm⟩

end OMA.P_mo_339345

theorem OMA.solution : type_of% @OMA.S_mo_339345.main := by
  intro n hn
  have e : Fin 9 ≃ {N : Subgroup (HyperOct n) // N.Normal} :=
    Equiv.ofBijective (OMA.P_mo_339345.normalList n) (OMA.P_mo_339345.normalList_bijective hn)
  rw [← Nat.card_congr e]
  simp
