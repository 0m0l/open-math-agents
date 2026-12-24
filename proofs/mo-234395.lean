import OMAStatements.S_mo_234395
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod

-- Credit: @yhay81

open OMA.S_mo_234395

namespace OMA.P_mo_234395

section

abbrev K (p : ℕ) := LaurentSeries (ZMod p)

def mVal (p N : ℕ) : ℕ := p * (N + 1) - 1

noncomputable def cElem (p N : ℕ) : K p :=
  HahnSeries.single (-(mVal p N : ℤ)) (1 : ZMod p)

noncomputable def polyF (p N : ℕ) : Polynomial (K p) :=
  Polynomial.X ^ p - Polynomial.X - Polynomial.C (cElem p N)

lemma two_le_prime (p : ℕ) [hp : Fact p.Prime] : 2 ≤ p :=
  hp.out.two_le

lemma one_le_mVal (p N : ℕ) [hp : Fact p.Prime] : 1 ≤ mVal p N := by
  have hp2 : 2 ≤ p := two_le_prime p
  have hmul : 2 ≤ p * (N + 1) := by nlinarith
  unfold mVal
  omega

lemma mVal_add_one (p N : ℕ) [hp : Fact p.Prime] :
    (mVal p N : ℤ) + 1 = (p : ℤ) * ((N : ℤ) + 1) := by
  have h1 : 1 ≤ p * (N + 1) := one_le_mVal p N |> fun _ => by
    have hp2 : 2 ≤ p := two_le_prime p
    nlinarith
  rw [mVal, Nat.cast_sub h1]
  push_cast
  ring

lemma cElem_ne_zero (p N : ℕ) [hp : Fact p.Prime] : cElem p N ≠ 0 := by
  haveI : NeZero (1 : ZMod p) := ⟨one_ne_zero⟩
  exact HahnSeries.single_ne_zero one_ne_zero

lemma cElem_order (p N : ℕ) [hp : Fact p.Prime] :
    (cElem p N).order = -(mVal p N : ℤ) :=
  HahnSeries.order_single one_ne_zero

lemma polyF_eq_sub (p N : ℕ) :
    polyF p N = Polynomial.X ^ p - (Polynomial.X + Polynomial.C (cElem p N)) := by
  simp [polyF, sub_sub]

lemma degree_X_add_C_lt (p N : ℕ) [hp : Fact p.Prime] :
    (Polynomial.X + Polynomial.C (cElem p N)).degree < (p : WithBot ℕ) := by
  have hp2 : 2 ≤ p := two_le_prime p
  have h1 : (Polynomial.X + Polynomial.C (cElem p N)).degree ≤ ((1 : ℕ) : WithBot ℕ) := by
    refine le_trans (Polynomial.degree_add_le _ _) (max_le Polynomial.degree_X_le ?_)
    exact le_trans Polynomial.degree_C_le (by simp)
  exact lt_of_le_of_lt h1 (Nat.cast_lt.mpr (by omega))

lemma polyF_monic (p N : ℕ) [hp : Fact p.Prime] : (polyF p N).Monic := by
  rw [polyF_eq_sub]
  exact Polynomial.monic_X_pow_sub (degree_X_add_C_lt p N)

lemma polyF_natDegree (p N : ℕ) [hp : Fact p.Prime] : (polyF p N).natDegree = p := by
  rw [polyF_eq_sub]
  have hdeg : (Polynomial.X + Polynomial.C (cElem p N)).degree < (Polynomial.X ^ p : Polynomial (K p)).degree := by
    rw [Polynomial.degree_X_pow]
    exact degree_X_add_C_lt p N
  have h := Polynomial.degree_sub_eq_left_of_degree_lt hdeg
  rw [Polynomial.degree_X_pow] at h
  have hne : Polynomial.X ^ p - (Polynomial.X + Polynomial.C (cElem p N)) ≠ 0 :=
    (Polynomial.monic_X_pow_sub (degree_X_add_C_lt p N)).ne_zero
  rw [Polynomial.degree_eq_natDegree hne, Nat.cast_inj] at h
  exact h

noncomputable def vK (p : ℕ) [Fact p.Prime] : AddValuation (K p) (WithTop ℤ) :=
  HahnSeries.addVal ℤ (ZMod p)

def shiftInt (p N : ℕ) (k z : ℤ) : ℤ :=
  (p : ℤ) * z - k * (mVal p N : ℤ)

lemma shiftInt_strictMono (p N : ℕ) [hp : Fact p.Prime] (k : ℤ) :
    StrictMono (shiftInt p N k) := by
  intro a b hab
  have hp0 : (0 : ℤ) < p := Int.natCast_pos.mpr hp.out.pos
  unfold shiftInt
  nlinarith

noncomputable def valTerm (p N : ℕ) [Fact p.Prime] (k : ℤ) (r : K p) : WithTop ℤ :=
  WithTop.map (shiftInt p N k) (vK p r)

lemma valTerm_zero (p N : ℕ) [Fact p.Prime] (k : ℤ) : valTerm p N k 0 = ⊤ := by
  simp [valTerm]

lemma valTerm_ne_zero (p N : ℕ) [Fact p.Prime] (k : ℤ) {r : K p} (hr : r ≠ 0) :
    valTerm p N k r = ((shiftInt p N k r.order : ℤ) : WithTop ℤ) := by
  simp [valTerm, vK, HahnSeries.addVal_apply_of_ne hr]

lemma valTerm_eq_top_iff (p N : ℕ) [Fact p.Prime] (k : ℤ) (r : K p) :
    valTerm p N k r = ⊤ ↔ r = 0 := by
  by_cases hr : r = 0
  · simp [hr, valTerm_zero]
  · simp [hr, valTerm_ne_zero p N k hr]

lemma valTerm_le_valTerm_iff (p N : ℕ) [Fact p.Prime] (k : ℤ) (r₁ r₂ : K p) :
    valTerm p N k r₁ ≤ valTerm p N k r₂ ↔ vK p r₁ ≤ vK p r₂ := by
  cases h₁ : vK p r₁ with
  | top => cases h₂ : vK p r₂ <;> simp [valTerm, h₁, h₂]
  | coe a => cases h₂ : vK p r₂ with
    | top => simp [valTerm, h₁, h₂]
    | coe b => simp [valTerm, h₁, h₂, (shiftInt_strictMono p N k).le_iff_le]

lemma valTerm_lt_valTerm_iff (p N : ℕ) [Fact p.Prime] (k : ℤ) (r₁ r₂ : K p) :
    valTerm p N k r₁ < valTerm p N k r₂ ↔ vK p r₁ < vK p r₂ := by
  cases h₁ : vK p r₁ with
  | top => cases h₂ : vK p r₂ <;> simp [valTerm, h₁, h₂]
  | coe a => cases h₂ : vK p r₂ with
    | top => simp [valTerm, h₁, h₂]
    | coe b => simp [valTerm, h₁, h₂, (shiftInt_strictMono p N k).lt_iff_lt]

lemma valTerm_add (p N : ℕ) [Fact p.Prime] (k : ℤ) (r₁ r₂ : K p) :
    min (valTerm p N k r₁) (valTerm p N k r₂) ≤ valTerm p N k (r₁ + r₂) := by
  rcases le_total (vK p r₁) (vK p r₂) with hle | hle
  · have hm : min (valTerm p N k r₁) (valTerm p N k r₂) = valTerm p N k r₁ :=
      min_eq_left ((valTerm_le_valTerm_iff p N k r₁ r₂).mpr hle)
    rw [hm, valTerm_le_valTerm_iff]
    exact le_trans (le_min le_rfl hle) ((vK p).map_add r₁ r₂)
  · have hm : min (valTerm p N k r₁) (valTerm p N k r₂) = valTerm p N k r₂ :=
      min_eq_right ((valTerm_le_valTerm_iff p N k r₂ r₁).mpr hle)
    rw [hm, valTerm_le_valTerm_iff]
    exact le_trans (le_min hle le_rfl) ((vK p).map_add r₁ r₂)

lemma valTerm_le_add (p N : ℕ) [Fact p.Prime] (k : ℤ) {g : WithTop ℤ} {r₁ r₂ : K p}
    (h₁ : g ≤ valTerm p N k r₁) (h₂ : g ≤ valTerm p N k r₂) : g ≤ valTerm p N k (r₁ + r₂) :=
  le_trans (le_min h₁ h₂) (valTerm_add p N k r₁ r₂)

lemma valTerm_lt_add (p N : ℕ) [Fact p.Prime] (k : ℤ) {g : WithTop ℤ} {r₁ r₂ : K p}
    (h₁ : g < valTerm p N k r₁) (h₂ : g < valTerm p N k r₂) : g < valTerm p N k (r₁ + r₂) :=
  lt_of_lt_of_le (lt_min h₁ h₂) (valTerm_add p N k r₁ r₂)

lemma valTerm_lt_sum (p N : ℕ) [Fact p.Prime] (k : ℤ) {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {f : ι → K p} {g : WithTop ℤ} (hg : g < ⊤)
    (hf : ∀ i ∈ s, g < valTerm p N k (f i)) : g < valTerm p N k (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa [valTerm_zero] using hg
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact valTerm_lt_add p N k (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma valTerm_add_eq_of_lt (p N : ℕ) [Fact p.Prime] (k : ℤ) {r₁ r₂ : K p}
    (h : valTerm p N k r₁ < valTerm p N k r₂) :
    valTerm p N k (r₁ + r₂) = valTerm p N k r₁ := by
  have hv : vK p r₁ < vK p r₂ := (valTerm_lt_valTerm_iff p N k r₁ r₂).mp h
  have heq := (vK p).map_add_eq_of_lt_left hv
  simp [valTerm, heq]

lemma valTerm_mul (p N : ℕ) [Fact p.Prime] (k₁ k₂ : ℤ) (r₁ r₂ : K p) :
    valTerm p N (k₁ + k₂) (r₁ * r₂) = valTerm p N k₁ r₁ + valTerm p N k₂ r₂ := by
  by_cases h₁ : r₁ = 0
  · simp [h₁, valTerm_zero]
  by_cases h₂ : r₂ = 0
  · simp [h₂, valTerm_zero]
  have h₁₂ : r₁ * r₂ ≠ 0 := mul_ne_zero h₁ h₂
  rw [valTerm_ne_zero p N (k₁ + k₂) h₁₂, valTerm_ne_zero p N k₁ h₁, valTerm_ne_zero p N k₂ h₂]
  rw [← WithTop.coe_add, WithTop.coe_eq_coe, HahnSeries.order_mul h₁ h₂]
  unfold shiftInt
  ring

lemma valTerm_mul_cElem (p N : ℕ) [hp : Fact p.Prime] (k : ℤ) (r : K p) :
    valTerm p N k (r * cElem p N) = valTerm p N (k + p) r := by
  by_cases hr : r = 0
  · simp [hr, valTerm_zero]
  have hrc : r * cElem p N ≠ 0 := mul_ne_zero hr (cElem_ne_zero p N)
  rw [valTerm_ne_zero p N k hrc, valTerm_ne_zero p N (k + p) hr]
  rw [WithTop.coe_eq_coe, HahnSeries.order_mul hr (cElem_ne_zero p N), cElem_order p N]
  unfold shiftInt
  ring

lemma valTerm_eq_iff_index_eq (p N : ℕ) [hp : Fact p.Prime] {i j : ℕ}
    (hi : i < p) (hj : j < p) {r₁ r₂ : K p} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (heq : valTerm p N i r₁ = valTerm p N j r₂) : i = j := by
  rw [valTerm_ne_zero p N i hr₁, valTerm_ne_zero p N j hr₂, WithTop.coe_eq_coe] at heq
  unfold shiftInt at heq
  have hm := mVal_add_one p N
  have hmul : (i : ℤ) - j = (p : ℤ) * (((i : ℤ) - j) * ((N : ℤ) + 1) - (r₁.order - r₂.order)) := by
    nlinarith
  set q : ℤ := ((i : ℤ) - j) * ((N : ℤ) + 1) - (r₁.order - r₂.order)
  rcases lt_trichotomy q 0 with hq | hq | hq
  · have : (p : ℤ) * q ≤ -(p : ℤ) := by nlinarith [two_le_prime p]
    omega
  · rw [hq, mul_zero] at hmul
    omega
  · have : (p : ℤ) ≤ (p : ℤ) * q := by nlinarith [two_le_prime p]
    omega

noncomputable abbrev pb (p N : ℕ) [Fact p.Prime] :
    PowerBasis (K p) (AdjoinRoot (polyF p N)) :=
  AdjoinRoot.powerBasis' (polyF_monic p N)

lemma pb_dim (p N : ℕ) [hp : Fact p.Prime] : (pb p N).dim = p :=
  polyF_natDegree p N

lemma pb_basis_nonempty (p N : ℕ) [hp : Fact p.Prime] :
    (Finset.univ : Finset (Fin (polyF p N).natDegree)).Nonempty := by
  refine ⟨⟨0, ?_⟩, Finset.mem_univ _⟩
  rw [polyF_natDegree]
  exact hp.out.pos

noncomputable def vFun (p N : ℕ) [hp : Fact p.Prime] (x : AdjoinRoot (polyF p N)) : WithTop ℤ :=
  Finset.univ.inf' (pb_basis_nonempty p N) fun i =>
    valTerm p N i.val ((pb p N).basis.repr x i)

lemma vFun_zero (p N : ℕ) [hp : Fact p.Prime] : vFun p N 0 = ⊤ := by
  unfold vFun
  refine le_antisymm le_top (Finset.le_inf' (pb_basis_nonempty p N) _ fun i _ => ?_)
  let i' : Fin (pb p N).dim := ⟨i.val, i.isLt⟩
  change ⊤ ≤ valTerm p N i'.val ((pb p N).basis.repr 0 i')
  simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply, valTerm_zero, le_refl]

lemma vFun_eq_top_iff (p N : ℕ) [hp : Fact p.Prime] (x : AdjoinRoot (polyF p N)) :
    vFun p N x = ⊤ ↔ x = 0 := by
  constructor
  · intro hx
    apply (pb p N).basis.repr.injective
    refine Finsupp.ext fun i => ?_
    let i' : Fin (polyF p N).natDegree := ⟨i.val, i.isLt⟩
    have hle : ⊤ ≤ valTerm p N i'.val ((pb p N).basis.repr x i') := by
      rw [← hx]
      exact Finset.inf'_le _ (Finset.mem_univ i')
    have htop : valTerm p N i'.val ((pb p N).basis.repr x i') = ⊤ := le_antisymm le_top hle
    have h0 := (valTerm_eq_top_iff p N i'.val _).mp htop
    simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
    exact show ((pb p N).basis.repr x) i = 0 from h0
  · rintro rfl
    exact vFun_zero p N

lemma repr_algebraMap (p N : ℕ) [hp : Fact p.Prime] (a : K p)
    (i : Fin (polyF p N).natDegree) :
    (pb p N).basis.repr (algebraMap (K p) (AdjoinRoot (polyF p N)) a) i =
      if i.val = 0 then a else 0 := by
  let i0 : Fin (pb p N).dim := ⟨0, by rw [pb_dim]; exact hp.out.pos⟩
  let c : Fin (pb p N).dim → K p := fun j => if j = i0 then a else 0
  have hsum : algebraMap (K p) (AdjoinRoot (polyF p N)) a =
      ∑ j : Fin (pb p N).dim, c j • (pb p N).basis j := by
    rw [Finset.sum_eq_single i0]
    · have hbi0 : (pb p N).basis i0 = 1 := by
        rw [(pb p N).basis_eq_pow i0]
        simp [i0]
      simp [c, hbi0, Algebra.smul_def]
    · intro j _ hj
      simp [c, hj]
    · intro hmem
      exact absurd (Finset.mem_univ i0) hmem
  have hrep := congr_fun ((pb p N).basis.repr_sum_self c) ⟨i.val, i.isLt⟩
  rw [← hsum] at hrep
  change (pb p N).basis.repr (algebraMap (K p) (AdjoinRoot (polyF p N)) a) ⟨i.val, i.isLt⟩ = _
  rw [hrep]
  simp [c, i0, Fin.ext_iff]

lemma vFun_algebraMap (p N : ℕ) [hp : Fact p.Prime] {a : K p} (ha : a ≠ 0) :
    vFun p N (algebraMap (K p) (AdjoinRoot (polyF p N)) a) =
      (((p : ℤ) * a.order : ℤ) : WithTop ℤ) := by
  let i0 : Fin (polyF p N).natDegree := ⟨0, by rw [polyF_natDegree]; exact hp.out.pos⟩
  have hle : vFun p N (algebraMap (K p) (AdjoinRoot (polyF p N)) a) ≤
      (((p : ℤ) * a.order : ℤ) : WithTop ℤ) := by
    have h := Finset.inf'_le (fun i => valTerm p N i.val ((pb p N).basis.repr (algebraMap (K p) _ a) i))
      (Finset.mem_univ i0)
    rw [repr_algebraMap p N a i0] at h
    refine le_trans h ?_
    simp [i0, valTerm_ne_zero p N 0 ha, shiftInt]
  have hge : (((p : ℤ) * a.order : ℤ) : WithTop ℤ) ≤
      vFun p N (algebraMap (K p) (AdjoinRoot (polyF p N)) a) := by
    refine Finset.le_inf' (pb_basis_nonempty p N) _ fun i _ => ?_
    rw [repr_algebraMap p N a i]
    by_cases hi : i.val = 0
    · simp [hi, valTerm_ne_zero p N 0 ha, shiftInt]
    · simp [hi, valTerm_zero]
  exact le_antisymm hle hge

lemma vFun_one (p N : ℕ) [hp : Fact p.Prime] : vFun p N 1 = 0 := by
  have h := vFun_algebraMap p N (a := (1 : K p)) one_ne_zero
  rw [map_one, HahnSeries.order_one, mul_zero] at h
  exact h.trans WithTop.coe_zero

lemma vFun_add (p N : ℕ) [hp : Fact p.Prime] (x y : AdjoinRoot (polyF p N)) :
    min (vFun p N x) (vFun p N y) ≤ vFun p N (x + y) := by
  refine Finset.le_inf' (pb_basis_nonempty p N) _ fun i _ => ?_
  let i' : Fin (pb p N).dim := ⟨i.val, i.isLt⟩
  change min (vFun p N x) (vFun p N y) ≤ valTerm p N i'.val ((pb p N).basis.repr (x + y) i')
  rw [map_add, Finsupp.add_apply]
  exact valTerm_le_add p N i'.val
    (le_trans (min_le_left _ _) (Finset.inf'_le _ (Finset.mem_univ i)))
    (le_trans (min_le_right _ _) (Finset.inf'_le _ (Finset.mem_univ i)))

noncomputable def termMul (p N : ℕ) [hp : Fact p.Prime] (a b : K p)
    (i j k : Fin (polyF p N).natDegree) : K p :=
  if i.val + j.val < p then
    if k.val = i.val + j.val then a * b else 0
  else
    (if k.val = i.val + j.val - p + 1 then a * b else 0) +
      (if k.val = i.val + j.val - p then a * b * cElem p N else 0)

lemma root_pow_p_eq (p N : ℕ) [hp : Fact p.Prime] :
    AdjoinRoot.root (polyF p N) ^ p =
      AdjoinRoot.root (polyF p N) + algebraMap (K p) (AdjoinRoot (polyF p N)) (cElem p N) := by
  have h : Polynomial.aeval (AdjoinRoot.root (polyF p N)) (polyF p N) = 0 := by
    rw [Polynomial.aeval_def, AdjoinRoot.algebraMap_eq]
    exact AdjoinRoot.eval₂_root (polyF p N)
  have h' : Polynomial.aeval (AdjoinRoot.root (polyF p N))
      (Polynomial.X ^ p - Polynomial.X - Polynomial.C (cElem p N)) = 0 := h
  rw [map_sub, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at h'
  exact sub_eq_zero.mp (by rw [sub_sub] at h'; exact h')

lemma sum_termMul_smul (p N : ℕ) [hp : Fact p.Prime] (a b : K p)
    (i j : Fin (polyF p N).natDegree) :
    ∑ k : Fin (polyF p N).natDegree, (termMul p N a b i j k) • (pb p N).basis k =
      (a * b) • (AdjoinRoot.root (polyF p N)) ^ (i.val + j.val) := by
  have hd : (polyF p N).natDegree = p := polyF_natDegree p N
  have hi : i.val < p := lt_of_lt_of_eq i.isLt hd
  have hj : j.val < p := lt_of_lt_of_eq j.isLt hd
  by_cases hlt : i.val + j.val < p
  · let k0 : Fin (polyF p N).natDegree :=
      ⟨i.val + j.val, lt_of_lt_of_eq hlt hd.symm⟩
    have hsum : ∑ k : Fin (polyF p N).natDegree, (termMul p N a b i j k) • (pb p N).basis k =
        (a * b) • (pb p N).basis k0 := by
      rw [Finset.sum_eq_single k0]
      · simp [termMul, hlt, k0]
      · intro k _ hk
        have hne : k.val ≠ i.val + j.val := by
          intro h
          apply hk
          exact Fin.ext h
        simp [termMul, hlt, hne]
      · intro hmem
        exact absurd (Finset.mem_univ k0) hmem
    rw [hsum, (pb p N).basis_eq_pow k0]
    rfl
  · have hp2 : 2 ≤ p := two_le_prime p
    have hge : p ≤ i.val + j.val := Nat.le_of_not_lt hlt
    have hr_lt : i.val + j.val - p + 1 < p := by omega
    have hr0_lt : i.val + j.val - p < p := by omega
    let k1 : Fin (polyF p N).natDegree :=
      ⟨i.val + j.val - p + 1, lt_of_lt_of_eq hr_lt hd.symm⟩
    let k0 : Fin (polyF p N).natDegree :=
      ⟨i.val + j.val - p, lt_of_lt_of_eq hr0_lt hd.symm⟩
    have hterm : ∀ k : Fin (polyF p N).natDegree,
        (termMul p N a b i j k) • (pb p N).basis k =
          (if k = k1 then (a * b) • (pb p N).basis k else 0) +
            (if k = k0 then (a * b * cElem p N) • (pb p N).basis k else 0) := by
      intro k
      unfold termMul
      rw [if_neg hlt]
      have hk1 : k.val = i.val + j.val - p + 1 ↔ k = k1 := by simp [k1, Fin.ext_iff]
      have hk0 : k.val = i.val + j.val - p ↔ k = k0 := by simp [k0, Fin.ext_iff]
      simp_rw [hk1, hk0]
      rw [add_smul]
      split_ifs <;> simp
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [(pb p N).basis_eq_pow k1, (pb p N).basis_eq_pow k0]
    simp only [pb, AdjoinRoot.powerBasis'_gen, k1, k0]
    have hexp : i.val + j.val = (i.val + j.val - p) + p := by omega
    conv_rhs => rw [hexp, pow_add, root_pow_p_eq p N]
    simp only [Algebra.smul_def, map_mul, mul_add, mul_assoc, pow_add, pow_one]
    ring

lemma repr_mul_eq (p N : ℕ) [hp : Fact p.Prime] (x y : AdjoinRoot (polyF p N))
    (k : Fin (polyF p N).natDegree) :
    (pb p N).basis.repr (x * y) k =
      ∑ ij : Fin (polyF p N).natDegree × Fin (polyF p N).natDegree,
        termMul p N ((pb p N).basis.repr x ij.1) ((pb p N).basis.repr y ij.2) ij.1 ij.2 k := by
  have hx : x = ∑ i : Fin (pb p N).dim, ((pb p N).basis.repr x i) • (pb p N).basis i :=
    ((pb p N).basis.sum_repr x).symm
  have hy : y = ∑ j : Fin (pb p N).dim, ((pb p N).basis.repr y j) • (pb p N).basis j :=
    ((pb p N).basis.sum_repr y).symm
  let w : Fin (pb p N).dim → K p := fun k' =>
    ∑ ij : Fin (pb p N).dim × Fin (pb p N).dim,
      termMul p N ((pb p N).basis.repr x ij.1) ((pb p N).basis.repr y ij.2)
        ⟨ij.1.val, ij.1.isLt⟩ ⟨ij.2.val, ij.2.isLt⟩ ⟨k'.val, k'.isLt⟩
  have hxy : x * y = ∑ k' : Fin (pb p N).dim, w k' • (pb p N).basis k' := by
    conv_lhs => rw [hx, hy]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    have hprod : ∀ ij : Fin (pb p N).dim × Fin (pb p N).dim,
        ((pb p N).basis.repr x ij.1 • (pb p N).basis ij.1) *
          ((pb p N).basis.repr y ij.2 • (pb p N).basis ij.2) =
        ∑ k' : Fin (pb p N).dim,
          (termMul p N ((pb p N).basis.repr x ij.1) ((pb p N).basis.repr y ij.2)
            ⟨ij.1.val, ij.1.isLt⟩ ⟨ij.2.val, ij.2.isLt⟩ ⟨k'.val, k'.isLt⟩) •
            (pb p N).basis k' := by
      intro ij
      have hsum := sum_termMul_smul p N ((pb p N).basis.repr x ij.1)
        ((pb p N).basis.repr y ij.2) ⟨ij.1.val, ij.1.isLt⟩ ⟨ij.2.val, ij.2.isLt⟩
      have hsum' : ∑ k' : Fin (pb p N).dim,
          (termMul p N ((pb p N).basis.repr x ij.1) ((pb p N).basis.repr y ij.2)
            ⟨ij.1.val, ij.1.isLt⟩ ⟨ij.2.val, ij.2.isLt⟩ ⟨k'.val, k'.isLt⟩) •
            (pb p N).basis k' =
          ((pb p N).basis.repr x ij.1 * (pb p N).basis.repr y ij.2) •
            AdjoinRoot.root (polyF p N) ^ (ij.1.val + ij.2.val) := hsum
      rw [hsum', (pb p N).basis_eq_pow ij.1, (pb p N).basis_eq_pow ij.2]
      simp only [AdjoinRoot.powerBasis'_gen, Algebra.smul_def, map_mul, pow_add]
      ring
    simp_rw [hprod]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [← Finset.sum_smul]
  have hrep := congr_fun ((pb p N).basis.repr_sum_self w) ⟨k.val, k.isLt⟩
  rw [← hxy] at hrep
  exact hrep

lemma termMul_valTerm_ge (p N : ℕ) [hp : Fact p.Prime] (a b : K p)
    (i j k : Fin (polyF p N).natDegree) :
    valTerm p N i.val a + valTerm p N j.val b ≤ valTerm p N k.val (termMul p N a b i j k) := by
  unfold termMul
  by_cases hlt : i.val + j.val < p
  · rw [if_pos hlt]
    by_cases hk : k.val = i.val + j.val
    · rw [if_pos hk, hk, Nat.cast_add, valTerm_mul]
    · rw [if_neg hk, valTerm_zero]
      exact le_top
  · rw [if_neg hlt]
    have hp2 : 2 ≤ p := two_le_prime p
    have hge : p ≤ i.val + j.val := Nat.le_of_not_lt hlt
    refine valTerm_le_add p N k.val ?_ ?_
    · by_cases hk1 : k.val = i.val + j.val - p + 1
      · rw [if_pos hk1]
        by_cases ha : a = 0
        · simp [ha, valTerm_zero]
        by_cases hb : b = 0
        · simp [hb, valTerm_zero]
        have hmul : valTerm p N (i.val + j.val) (a * b) =
            valTerm p N i.val a + valTerm p N j.val b :=
          valTerm_mul p N i.val j.val a b
        rw [← hmul, valTerm_ne_zero p N k.val (mul_ne_zero ha hb),
          valTerm_ne_zero p N (i.val + j.val) (mul_ne_zero ha hb), WithTop.coe_le_coe]
        unfold shiftInt
        have hm1 : 1 ≤ (mVal p N : ℤ) := by exact_mod_cast one_le_mVal p N
        have hk_le : (k.val : ℤ) ≤ (i.val : ℤ) + j.val := by omega
        nlinarith
      · rw [if_neg hk1, valTerm_zero]
        exact le_top
    · by_cases hk0 : k.val = i.val + j.val - p
      · rw [if_pos hk0, valTerm_mul_cElem]
        have hsum_k : (k.val : ℤ) + p = (i.val : ℤ) + j.val := by omega
        rw [hsum_k, valTerm_mul]
      · rw [if_neg hk0, valTerm_zero]
        exact le_top

lemma termMul_valTerm_gt_of_ne (p N : ℕ) [hp : Fact p.Prime] (a b : K p)
    (i j k : Fin (polyF p N).natDegree) (hk : k.val ≠ (i.val + j.val) % p)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    valTerm p N i.val a + valTerm p N j.val b < valTerm p N k.val (termMul p N a b i j k) := by
  have hd : (polyF p N).natDegree = p := polyF_natDegree p N
  have hi : i.val < p := lt_of_lt_of_eq i.isLt hd
  have hj : j.val < p := lt_of_lt_of_eq j.isLt hd
  unfold termMul
  by_cases hlt : i.val + j.val < p
  · rw [if_pos hlt]
    have hk' : k.val ≠ i.val + j.val := by
      rwa [Nat.mod_eq_of_lt hlt] at hk
    rw [if_neg hk', valTerm_zero, valTerm_ne_zero p N i.val ha, valTerm_ne_zero p N j.val hb,
      ← WithTop.coe_add]
    exact WithTop.coe_lt_top _
  · rw [if_neg hlt]
    have hge : p ≤ i.val + j.val := Nat.le_of_not_lt hlt
    have hmod : (i.val + j.val) % p = i.val + j.val - p := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    have hk0 : k.val ≠ i.val + j.val - p := by rwa [← hmod]
    rw [if_neg hk0, add_zero]
    by_cases hk1 : k.val = i.val + j.val - p + 1
    · rw [if_pos hk1]
      have hmul : valTerm p N (i.val + j.val) (a * b) =
          valTerm p N i.val a + valTerm p N j.val b :=
        valTerm_mul p N i.val j.val a b
      rw [← hmul, valTerm_ne_zero p N k.val (mul_ne_zero ha hb),
        valTerm_ne_zero p N (i.val + j.val) (mul_ne_zero ha hb), WithTop.coe_lt_coe]
      unfold shiftInt
      have hp2 : 2 ≤ p := two_le_prime p
      have hm1 : 1 ≤ (mVal p N : ℤ) := by exact_mod_cast one_le_mVal p N
      have hk_lt : (k.val : ℤ) < (i.val : ℤ) + j.val := by omega
      nlinarith
    · rw [if_neg hk1, valTerm_zero, valTerm_ne_zero p N i.val ha,
        valTerm_ne_zero p N j.val hb, ← WithTop.coe_add]
      exact WithTop.coe_lt_top _

lemma termMul_valTerm_eq_at_mod (p N : ℕ) [hp : Fact p.Prime] (a b : K p)
    (i j : Fin (polyF p N).natDegree) (k : Fin (polyF p N).natDegree)
    (hk : k.val = (i.val + j.val) % p) :
    valTerm p N k.val (termMul p N a b i j k) = valTerm p N i.val a + valTerm p N j.val b := by
  have hd : (polyF p N).natDegree = p := polyF_natDegree p N
  have hi : i.val < p := lt_of_lt_of_eq i.isLt hd
  have hj : j.val < p := lt_of_lt_of_eq j.isLt hd
  unfold termMul
  by_cases hlt : i.val + j.val < p
  · have hk' : k.val = i.val + j.val := by rwa [Nat.mod_eq_of_lt hlt] at hk
    rw [if_pos hlt, if_pos hk', hk', Nat.cast_add, valTerm_mul]
  · have hge : p ≤ i.val + j.val := Nat.le_of_not_lt hlt
    have hmod : (i.val + j.val) % p = i.val + j.val - p := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    have hk0 : k.val = i.val + j.val - p := by rwa [← hmod]
    have hk1 : k.val ≠ i.val + j.val - p + 1 := by omega
    rw [if_neg hlt, if_neg hk1, if_pos hk0, zero_add, valTerm_mul_cElem]
    have hsum_k : (k.val : ℤ) + p = (i.val : ℤ) + j.val := by omega
    rw [hsum_k, valTerm_mul]

lemma exists_unique_min_term (p N : ℕ) [hp : Fact p.Prime]
    {x : AdjoinRoot (polyF p N)} (hx : x ≠ 0) :
    ∃ i0 : Fin (polyF p N).natDegree,
      (pb p N).basis.repr x i0 ≠ 0 ∧
      vFun p N x = valTerm p N i0.val ((pb p N).basis.repr x i0) ∧
      ∀ i : Fin (polyF p N).natDegree, i ≠ i0 →
        vFun p N x < valTerm p N i.val ((pb p N).basis.repr x i) := by
  obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_inf' (pb_basis_nonempty p N)
    (fun i => valTerm p N i.val ((pb p N).basis.repr x i))
  have hv_eq : vFun p N x = valTerm p N i0.val ((pb p N).basis.repr x i0) := hi0
  have hv_ne_top : vFun p N x ≠ ⊤ := fun h => hx ((vFun_eq_top_iff p N x).mp h)
  have hrep_ne : (pb p N).basis.repr x i0 ≠ 0 := by
    intro h0
    rw [h0, valTerm_zero] at hv_eq
    exact hv_ne_top hv_eq
  refine ⟨i0, hrep_ne, hv_eq, fun i hi => ?_⟩
  have hle : vFun p N x ≤ valTerm p N i.val ((pb p N).basis.repr x i) :=
    Finset.inf'_le _ (Finset.mem_univ i)
  refine lt_of_le_of_ne hle ?_
  intro heq
  rw [hv_eq] at heq
  by_cases hri : (pb p N).basis.repr x i = 0
  · rw [hri, valTerm_zero] at heq
    exact hv_ne_top (hv_eq.trans heq)
  · have hd : (polyF p N).natDegree = p := polyF_natDegree p N
    have hidx := valTerm_eq_iff_index_eq p N (lt_of_lt_of_eq i0.isLt hd) (lt_of_lt_of_eq i.isLt hd)
      hrep_ne hri heq
    exact hi (Fin.ext hidx.symm)

lemma vFun_mul (p N : ℕ) [hp : Fact p.Prime] (x y : AdjoinRoot (polyF p N)) :
    vFun p N (x * y) = vFun p N x + vFun p N y := by
  by_cases hx : x = 0
  · simp [hx, vFun_zero]
  by_cases hy : y = 0
  · simp [hy, vFun_zero]
  obtain ⟨i0, hi0_ne, hi0_eq, hi0_lt⟩ := exists_unique_min_term p N hx
  obtain ⟨j0, hj0_ne, hj0_eq, hj0_lt⟩ := exists_unique_min_term p N hy
  have hvxy_lt : vFun p N x + vFun p N y < ⊤ := by
    rw [hi0_eq, hj0_eq, valTerm_ne_zero p N i0.val hi0_ne, valTerm_ne_zero p N j0.val hj0_ne,
      ← WithTop.coe_add]
    exact WithTop.coe_lt_top _
  have hij_gt : ∀ ij : Fin (polyF p N).natDegree × Fin (polyF p N).natDegree,
      ij ≠ (i0, j0) → ∀ k : Fin (polyF p N).natDegree,
        vFun p N x + vFun p N y <
          valTerm p N k.val (termMul p N ((pb p N).basis.repr x ij.1)
            ((pb p N).basis.repr y ij.2) ij.1 ij.2 k) := by
    intro ij hij k
    have hsum_lt : vFun p N x + vFun p N y <
        valTerm p N ij.1.val ((pb p N).basis.repr x ij.1) +
          valTerm p N ij.2.val ((pb p N).basis.repr y ij.2) := by
      have hxle : vFun p N x ≤ valTerm p N ij.1.val ((pb p N).basis.repr x ij.1) :=
        Finset.inf'_le _ (Finset.mem_univ ij.1)
      have hyle : vFun p N y ≤ valTerm p N ij.2.val ((pb p N).basis.repr y ij.2) :=
        Finset.inf'_le _ (Finset.mem_univ ij.2)
      have hx_ne : vFun p N x ≠ ⊤ := fun h => hx ((vFun_eq_top_iff p N x).mp h)
      have hy_ne : vFun p N y ≠ ⊤ := fun h => hy ((vFun_eq_top_iff p N y).mp h)
      by_cases h1 : ij.1 = i0
      · have h2 : ij.2 ≠ j0 := fun h => hij (Prod.ext h1 h)
        exact WithTop.add_lt_add_of_le_of_lt hx_ne hxle (hj0_lt ij.2 h2)
      · exact WithTop.add_lt_add_of_lt_of_le hy_ne (hi0_lt ij.1 h1) hyle
    exact lt_of_lt_of_le hsum_lt (termMul_valTerm_ge p N _ _ ij.1 ij.2 k)
  let k0 : Fin (polyF p N).natDegree :=
    ⟨(i0.val + j0.val) % p, lt_of_lt_of_eq (Nat.mod_lt _ hp.out.pos) (polyF_natDegree p N).symm⟩
  have hk0_eq : valTerm p N k0.val ((pb p N).basis.repr (x * y) k0) = vFun p N x + vFun p N y := by
    rw [repr_mul_eq p N x y k0, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (i0, j0))]
    have hmain : valTerm p N k0.val
        (termMul p N ((pb p N).basis.repr x i0) ((pb p N).basis.repr y j0) i0 j0 k0) =
        vFun p N x + vFun p N y := by
      rw [termMul_valTerm_eq_at_mod p N _ _ i0 j0 k0 rfl, hi0_eq, hj0_eq]
    have hrest : valTerm p N k0.val
        (termMul p N ((pb p N).basis.repr x i0) ((pb p N).basis.repr y j0) i0 j0 k0) <
        valTerm p N k0.val (∑ ij ∈ Finset.univ.erase (i0, j0),
          termMul p N ((pb p N).basis.repr x ij.1) ((pb p N).basis.repr y ij.2) ij.1 ij.2 k0) := by
      rw [hmain]
      refine valTerm_lt_sum p N k0.val hvxy_lt fun ij hij => ?_
      exact hij_gt ij (Finset.ne_of_mem_erase hij) k0
    rw [valTerm_add_eq_of_lt p N k0.val hrest, hmain]
  have hle : vFun p N (x * y) ≤ vFun p N x + vFun p N y := by
    rw [← hk0_eq]
    exact Finset.inf'_le _ (Finset.mem_univ k0)
  have hge : vFun p N x + vFun p N y ≤ vFun p N (x * y) := by
    refine Finset.le_inf' (pb_basis_nonempty p N) _ fun k _ => ?_
    rw [repr_mul_eq p N x y k]
    by_cases hk : k = k0
    · rw [hk, ← repr_mul_eq p N x y k0, hk0_eq]
    · have hk_val : k.val ≠ (i0.val + j0.val) % p := fun h => hk (Fin.ext h)
      refine le_of_lt (valTerm_lt_sum p N k.val hvxy_lt fun ij _ => ?_)
      by_cases hij : ij = (i0, j0)
      · rw [hij, hi0_eq, hj0_eq]
        exact termMul_valTerm_gt_of_ne p N _ _ i0 j0 k hk_val hi0_ne hj0_ne
      · exact hij_gt ij hij k
  exact le_antisymm hle hge

lemma adjoinRoot_isDomain (p N : ℕ) [hp : Fact p.Prime] :
    IsDomain (AdjoinRoot (polyF p N)) := by
  have : Nontrivial (AdjoinRoot (polyF p N)) := ⟨⟨1, 0, fun h10 => by
    have hv := congrArg (vFun p N) h10
    rw [vFun_one, vFun_zero] at hv
    exact WithTop.zero_ne_top hv⟩⟩
  have : NoZeroDivisors (AdjoinRoot (polyF p N)) := ⟨fun {x y} hxy => by
    by_contra! hne
    have htop : vFun p N (x * y) = ⊤ := by rw [hxy, vFun_zero]
    rw [vFun_mul] at htop
    rcases WithTop.add_eq_top.mp htop with hx | hy
    · exact hne.1 ((vFun_eq_top_iff p N x).mp hx)
    · exact hne.2 ((vFun_eq_top_iff p N y).mp hy)⟩
  exact NoZeroDivisors.to_isDomain _

lemma polyF_irreducible (p N : ℕ) [hp : Fact p.Prime] : Irreducible (polyF p N) := by
  have hprime_ideal : (Ideal.span ({polyF p N} : Set (Polynomial (K p)))).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).mp (adjoinRoot_isDomain p N)
  have hne : polyF p N ≠ 0 := (polyF_monic p N).ne_zero
  exact ((Ideal.span_singleton_prime hne).mp hprime_ideal).irreducible

instance instFactIrreduciblePolyF (p N : ℕ) [hp : Fact p.Prime] :
    Fact (Irreducible (polyF p N)) :=
  ⟨polyF_irreducible p N⟩

noncomputable def buildVal (p N : ℕ) [hp : Fact p.Prime] :
    AddValuation (AdjoinRoot (polyF p N)) (WithTop ℤ) :=
  AddValuation.of (vFun p N) (vFun_zero p N) (vFun_one p N) (vFun_add p N) (vFun_mul p N)

lemma vK_natCast_nonneg (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ((0 : ℤ) : WithTop ℤ) ≤ vK p (m : K p) := by
  induction m with
  | zero => simp [vK]
  | succ m ih =>
    rw [Nat.cast_succ]
    exact (vK p).map_le_add ih (by simp [vK])

lemma addVal_natCast_nonneg {L : Type*} [Ring L] (v : AddValuation L (WithTop ℤ)) (m : ℕ) :
    ((0 : ℤ) : WithTop ℤ) ≤ v (m : L) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ]
    exact v.map_le_add ih (by simp)

lemma charP_K (p : ℕ) [hp : Fact p.Prime] : CharP (K p) p := by
  have hinj : Function.Injective (HahnSeries.C : ZMod p →+* K p) :=
    HahnSeries.C_injective
  exact charP_of_injective_ringHom hinj p

lemma charP_L (p N : ℕ) [hp : Fact p.Prime] : CharP (AdjoinRoot (polyF p N)) p := by
  have : CharP (K p) p := charP_K p
  have hinj : Function.Injective (algebraMap (K p) (AdjoinRoot (polyF p N))) := by
    rw [AdjoinRoot.algebraMap_eq]
    apply AdjoinRoot.of.injective_of_degree_ne_zero
    rw [Polynomial.degree_eq_natDegree (polyF_monic p N).ne_zero, polyF_natDegree]
    have hp2 : 2 ≤ p := two_le_prime p
    exact Nat.cast_ne_zero.mpr (by omega)
  exact charP_of_injective_algebraMap hinj p

lemma root_add_one_is_root (p N : ℕ) [hp : Fact p.Prime] :
    (polyF p N).eval₂ (Algebra.ofId (K p) (AdjoinRoot (polyF p N)))
      (AdjoinRoot.root (polyF p N) + 1) = 0 := by
  have : CharP (AdjoinRoot (polyF p N)) p := charP_L p N
  change Polynomial.aeval (AdjoinRoot.root (polyF p N) + 1)
      (Polynomial.X ^ p - Polynomial.X - Polynomial.C (cElem p N)) = 0
  rw [map_sub, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    add_pow_char, one_pow]
  have h0 := root_pow_p_eq p N
  linear_combination h0

lemma root_sub_one_is_root (p N : ℕ) [hp : Fact p.Prime] :
    (polyF p N).eval₂ (Algebra.ofId (K p) (AdjoinRoot (polyF p N)))
      (AdjoinRoot.root (polyF p N) - 1) = 0 := by
  have : CharP (AdjoinRoot (polyF p N)) p := charP_L p N
  change Polynomial.aeval (AdjoinRoot.root (polyF p N) - 1)
      (Polynomial.X ^ p - Polynomial.X - Polynomial.C (cElem p N)) = 0
  rw [map_sub, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    sub_pow_char, one_pow]
  have h0 := root_pow_p_eq p N
  linear_combination h0

noncomputable def shiftEquiv (p N : ℕ) [hp : Fact p.Prime] :
    AdjoinRoot (polyF p N) ≃ₐ[K p] AdjoinRoot (polyF p N) :=
  AlgEquiv.ofAlgHom
    (AdjoinRoot.liftAlgHom (polyF p N) (Algebra.ofId (K p) _)
      (AdjoinRoot.root (polyF p N) + 1) (root_add_one_is_root p N))
    (AdjoinRoot.liftAlgHom (polyF p N) (Algebra.ofId (K p) _)
      (AdjoinRoot.root (polyF p N) - 1) (root_sub_one_is_root p N))
    (AdjoinRoot.algHom_ext (by simp))
    (AdjoinRoot.algHom_ext (by simp))

lemma val_root (p N : ℕ) [hp : Fact p.Prime] :
    buildVal p N (AdjoinRoot.root (polyF p N)) = ((-(mVal p N : ℤ) : ℤ) : WithTop ℤ) := by
  have hd : (polyF p N).natDegree = p := polyF_natDegree p N
  have hp2 : 2 ≤ p := two_le_prime p
  let i1 : Fin (pb p N).dim := ⟨1, by rw [pb_dim]; omega⟩
  have hroot : AdjoinRoot.root (polyF p N) = (pb p N).basis i1 := by
    rw [(pb p N).basis_eq_pow i1]
    simp [pb, i1]
  have hrep : ∀ i : Fin (polyF p N).natDegree,
      (pb p N).basis.repr (AdjoinRoot.root (polyF p N)) i =
        if i.val = 1 then (1 : K p) else 0 := by
    intro i
    let i' : Fin (pb p N).dim := ⟨i.val, i.isLt⟩
    change (pb p N).basis.repr (AdjoinRoot.root (polyF p N)) i' = _
    rw [hroot, (pb p N).basis.repr_self]
    by_cases hi : i.val = 1
    · have hik : i1 = i' := Fin.ext hi.symm
      rw [hik, Finsupp.single_eq_same, if_pos hi]
    · have hik : i1 ≠ i' := fun h => hi (congrArg Fin.val h).symm
      rw [Finsupp.single_eq_of_ne hik.symm, if_neg hi]
  let i1' : Fin (polyF p N).natDegree := ⟨1, by rw [hd]; omega⟩
  show vFun p N (AdjoinRoot.root (polyF p N)) = _
  unfold vFun
  simp_rw [hrep]
  refine le_antisymm ?_ ?_
  · have h := Finset.inf'_le (fun i : Fin (polyF p N).natDegree =>
        valTerm p N i.val (if i.val = 1 then (1 : K p) else 0)) (Finset.mem_univ i1')
    have hi1' : i1'.val = 1 := rfl
    rw [hi1', Nat.cast_one, if_pos rfl, valTerm_ne_zero p N 1 one_ne_zero] at h
    refine le_trans h ?_
    simp [shiftInt, HahnSeries.order_one]
  · refine Finset.le_inf' (pb_basis_nonempty p N) _ fun i _ => ?_
    by_cases hi : i.val = 1
    · rw [if_pos hi, hi, Nat.cast_one, valTerm_ne_zero p N 1 one_ne_zero]
      simp [shiftInt, HahnSeries.order_one]
    · rw [if_neg hi, valTerm_zero]
      exact le_top

lemma order_ge_of_valTerm_nonneg (p N : ℕ) [hp : Fact p.Prime] {i : ℕ}
    (_hi0 : 0 < i) (hip : i < p) {r : K p} (hr : r ≠ 0)
    (hval : ((0 : ℤ) : WithTop ℤ) ≤ valTerm p N i r) :
    (i : ℤ) * ((N : ℤ) + 1) ≤ r.order := by
  rw [valTerm_ne_zero p N i hr, WithTop.coe_le_coe] at hval
  unfold shiftInt at hval
  have hm := mVal_add_one p N
  have hmul : (p : ℤ) * ((i : ℤ) * ((N : ℤ) + 1) - r.order) ≤ (i : ℤ) := by
    nlinarith
  by_contra! hlt
  have h1 : (p : ℤ) ≤ (p : ℤ) * ((i : ℤ) * ((N : ℤ) + 1) - r.order) := by
    have hpos : 1 ≤ (i : ℤ) * ((N : ℤ) + 1) - r.order := by omega
    nlinarith [two_le_prime p]
  omega

end

end OMA.P_mo_234395

theorem OMA.solution : type_of% @OMA.S_mo_234395.main := by
  intro p hp N
  let v := OMA.P_mo_234395.buildVal p N
  let n : ℕ := p * (N + 1)
  refine ⟨AdjoinRoot (OMA.P_mo_234395.polyF p N),
    inferInstance, inferInstance, v, n, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Module.finrank K L = p
    rw [(OMA.P_mo_234395.pb p N).finrank, OMA.P_mo_234395.pb_dim p N]
  · -- 2. Uniformizer pi
    let tPow : OMA.P_mo_234395.K p := HahnSeries.single ((N : ℤ) + 1) (1 : ZMod p)
    have ht_ne : tPow ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
    have ht_ord : tPow.order = (N : ℤ) + 1 := HahnSeries.order_single one_ne_zero
    refine ⟨algebraMap (OMA.P_mo_234395.K p) (AdjoinRoot (OMA.P_mo_234395.polyF p N)) tPow *
        AdjoinRoot.root (OMA.P_mo_234395.polyF p N), ?_⟩
    rw [v.map_mul]
    have hv1 : v (algebraMap (OMA.P_mo_234395.K p) (AdjoinRoot (OMA.P_mo_234395.polyF p N)) tPow) =
        (((p : ℤ) * ((N : ℤ) + 1) : ℤ) : WithTop ℤ) := by
      change OMA.P_mo_234395.vFun p N (algebraMap _ _ tPow) = _
      rw [OMA.P_mo_234395.vFun_algebraMap p N ht_ne, ht_ord]
    rw [hv1, OMA.P_mo_234395.val_root p N, ← WithTop.coe_add, WithTop.coe_eq_coe]
    linarith [OMA.P_mo_234395.mVal_add_one p N]
  · -- 3. Valuation on K
    intro x hx
    change OMA.P_mo_234395.vFun p N (algebraMap _ _ x) = _
    exact OMA.P_mo_234395.vFun_algebraMap p N hx
  · -- 4. N < n
    have hp2 : 2 ≤ p := OMA.P_mo_234395.two_le_prime p
    dsimp only [n]
    nlinarith
  · -- 5. Nontrivial automorphism in G_{n-1}
    refine ⟨OMA.P_mo_234395.shiftEquiv p N, ?_, ?_⟩
    · intro heq
      have h1 := congrArg (fun f => f (AdjoinRoot.root (OMA.P_mo_234395.polyF p N))) heq
      simp [OMA.P_mo_234395.shiftEquiv] at h1
    · intro x hx
      have hn1 : ((n - 1 + 1 : ℕ) : ℤ) = (n : ℤ) := by
        have hp2 : 2 ≤ p := OMA.P_mo_234395.two_le_prime p
        have hn_pos : 1 ≤ n := by dsimp only [n]; nlinarith
        omega
      rw [hn1]
      have hx_rep : x = ∑ i : Fin (OMA.P_mo_234395.pb p N).dim,
          ((OMA.P_mo_234395.pb p N).basis.repr x i) • (OMA.P_mo_234395.pb p N).basis i :=
        ((OMA.P_mo_234395.pb p N).basis.sum_repr x).symm
      have hdiff : OMA.P_mo_234395.shiftEquiv p N x - x =
          ∑ i : Fin (OMA.P_mo_234395.pb p N).dim,
            algebraMap (OMA.P_mo_234395.K p) (AdjoinRoot (OMA.P_mo_234395.polyF p N))
                ((OMA.P_mo_234395.pb p N).basis.repr x i) *
              ((AdjoinRoot.root (OMA.P_mo_234395.polyF p N) + 1) ^ i.val -
                (AdjoinRoot.root (OMA.P_mo_234395.polyF p N)) ^ i.val) := by
        conv_lhs => rw [hx_rep]
        rw [map_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [(OMA.P_mo_234395.pb p N).basis_eq_pow i]
        simp only [OMA.P_mo_234395.pb, AdjoinRoot.powerBasis'_gen, Algebra.smul_def,
          map_mul, map_pow, AlgEquiv.commutes]
        have hσy : OMA.P_mo_234395.shiftEquiv p N (AdjoinRoot.root (OMA.P_mo_234395.polyF p N)) =
            AdjoinRoot.root (OMA.P_mo_234395.polyF p N) + 1 := by
          simp [OMA.P_mo_234395.shiftEquiv]
        rw [hσy, mul_sub]
      rw [hdiff]
      refine v.map_le_sum fun i _ => ?_
      by_cases hi0 : i.val = 0
      · simp [hi0]
      by_cases hri : (OMA.P_mo_234395.pb p N).basis.repr x i = 0
      · simp [hri]
      have hd : (OMA.P_mo_234395.pb p N).dim = p := OMA.P_mo_234395.pb_dim p N
      have hvi : ((0 : ℤ) : WithTop ℤ) ≤
          OMA.P_mo_234395.valTerm p N i.val ((OMA.P_mo_234395.pb p N).basis.repr x i) := by
        let i' : Fin (OMA.P_mo_234395.polyF p N).natDegree := ⟨i.val, i.isLt⟩
        exact le_trans hx (Finset.inf'_le _ (Finset.mem_univ i'))
      have hord := OMA.P_mo_234395.order_ge_of_valTerm_nonneg p N (Nat.pos_of_ne_zero hi0)
        (lt_of_lt_of_eq i.isLt hd) hri hvi
      have hpow_sub : (AdjoinRoot.root (OMA.P_mo_234395.polyF p N) + 1) ^ i.val -
            (AdjoinRoot.root (OMA.P_mo_234395.polyF p N)) ^ i.val =
          ∑ j ∈ Finset.range i.val,
            ((i.val.choose j : ℕ) : AdjoinRoot (OMA.P_mo_234395.polyF p N)) *
              (AdjoinRoot.root (OMA.P_mo_234395.polyF p N)) ^ j := by
        rw [add_pow, Finset.sum_range_succ]
        simp [add_sub_cancel_right, mul_comm]
      rw [hpow_sub, Finset.mul_sum]
      refine v.map_le_sum fun j hj => ?_
      have hj_lt : j < i.val := Finset.mem_range.mp hj
      rw [← mul_assoc, v.map_mul, v.map_mul, v.map_pow]
      have hva : v (algebraMap (OMA.P_mo_234395.K p) (AdjoinRoot (OMA.P_mo_234395.polyF p N))
          ((OMA.P_mo_234395.pb p N).basis.repr x i)) =
          (((p : ℤ) * ((OMA.P_mo_234395.pb p N).basis.repr x i).order : ℤ) : WithTop ℤ) :=
        OMA.P_mo_234395.vFun_algebraMap p N hri
      have hvc : ((0 : ℤ) : WithTop ℤ) ≤
          v ((i.val.choose j : ℕ) : AdjoinRoot (OMA.P_mo_234395.polyF p N)) :=
        OMA.P_mo_234395.addVal_natCast_nonneg v (i.val.choose j)
      have hvy : v (AdjoinRoot.root (OMA.P_mo_234395.polyF p N)) =
          ((-(OMA.P_mo_234395.mVal p N : ℤ) : ℤ) : WithTop ℤ) :=
        OMA.P_mo_234395.val_root p N
      rw [hva, hvy]
      have hsum_le : ((n : ℤ) : WithTop ℤ) ≤
          (((p : ℤ) * ((OMA.P_mo_234395.pb p N).basis.repr x i).order : ℤ) : WithTop ℤ) +
            ((0 : ℤ) : WithTop ℤ) + j • ((-(OMA.P_mo_234395.mVal p N : ℤ) : ℤ) : WithTop ℤ) := by
        rw [← WithTop.coe_nsmul, nsmul_eq_mul, ← WithTop.coe_add, ← WithTop.coe_add,
          WithTop.coe_le_coe]
        have hm := OMA.P_mo_234395.mVal_add_one p N
        have hp0 : (0 : ℤ) < p := Int.natCast_pos.mpr hp.out.pos
        have hij_ge : (1 : ℤ) ≤ (i.val : ℤ) - j := by omega
        have hn_eq : (n : ℤ) = (p : ℤ) * ((N : ℤ) + 1) := by
          dsimp only [n]; push_cast; ring
        have hstep1 : (p : ℤ) * ((i.val : ℤ) * ((N : ℤ) + 1)) ≤
            (p : ℤ) * ((OMA.P_mo_234395.pb p N).basis.repr x i).order :=
          Int.mul_le_mul_of_nonneg_left hord hp0.le
        have hstep2 : (p : ℤ) * ((N : ℤ) + 1) ≤
            (p : ℤ) * ((i.val : ℤ) * ((N : ℤ) + 1)) + (j : ℤ) * (-(OMA.P_mo_234395.mVal p N : ℤ)) := by
          nlinarith
        linarith
      exact le_trans hsum_le (add_le_add (add_le_add le_rfl hvc) le_rfl)
  · -- 6. Triviality of G_n
    intro σ hσ
    apply AlgEquiv.coe_toAlgHom_injective
    apply AdjoinRoot.algHom_ext
    change σ (AdjoinRoot.root (OMA.P_mo_234395.polyF p N)) =
      AdjoinRoot.root (OMA.P_mo_234395.polyF p N)
    set y := AdjoinRoot.root (OMA.P_mo_234395.polyF p N)
    set z := σ y - y
    by_contra hne
    have hz_ne : z ≠ 0 := sub_ne_zero.mpr hne
    have : CharP (AdjoinRoot (OMA.P_mo_234395.polyF p N)) p := OMA.P_mo_234395.charP_L p N
    have hpoly : y ^ p - y = algebraMap (OMA.P_mo_234395.K p)
        (AdjoinRoot (OMA.P_mo_234395.polyF p N)) (OMA.P_mo_234395.cElem p N) := by
      have h0 := OMA.P_mo_234395.root_pow_p_eq p N
      exact sub_eq_iff_eq_add'.mpr h0
    have hσpoly : (σ y) ^ p - σ y = algebraMap (OMA.P_mo_234395.K p)
        (AdjoinRoot (OMA.P_mo_234395.polyF p N)) (OMA.P_mo_234395.cElem p N) := by
      have h := congrArg σ hpoly
      simpa only [map_sub, map_pow, σ.commutes] using h
    have hzp : z ^ p = z := by
      dsimp only [z]
      rw [sub_pow_char]
      linear_combination hσpoly - hpoly
    have hvz_ne : v z ≠ ⊤ := (v.ne_top_iff).mpr hz_ne
    obtain ⟨vz, hvz⟩ := WithTop.ne_top_iff_exists.mp hvz_ne
    have hvz0 : vz = 0 := by
      have hpv := congrArg v hzp
      rw [v.map_pow, ← hvz, ← WithTop.coe_nsmul, nsmul_eq_mul, WithTop.coe_eq_coe] at hpv
      have hp2 : 2 ≤ p := OMA.P_mo_234395.two_le_prime p
      nlinarith
    have hvz_zero : v z = 0 := by rw [← hvz, hvz0, WithTop.coe_zero]
    let tPow : OMA.P_mo_234395.K p := HahnSeries.single ((N : ℤ) + 1) (1 : ZMod p)
    have ht_ne : tPow ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
    have ht_ord : tPow.order = (N : ℤ) + 1 := HahnSeries.order_single one_ne_zero
    let pi : AdjoinRoot (OMA.P_mo_234395.polyF p N) :=
      algebraMap (OMA.P_mo_234395.K p) (AdjoinRoot (OMA.P_mo_234395.polyF p N)) tPow * y
    have hvpi : v pi = ((1 : ℤ) : WithTop ℤ) := by
      dsimp only [pi]
      rw [v.map_mul]
      have hv1 : v (algebraMap (OMA.P_mo_234395.K p)
          (AdjoinRoot (OMA.P_mo_234395.polyF p N)) tPow) =
          (((p : ℤ) * ((N : ℤ) + 1) : ℤ) : WithTop ℤ) := by
        change OMA.P_mo_234395.vFun p N (algebraMap _ _ tPow) = _
        rw [OMA.P_mo_234395.vFun_algebraMap p N ht_ne, ht_ord]
      rw [hv1, OMA.P_mo_234395.val_root p N, ← WithTop.coe_add, WithTop.coe_eq_coe]
      linarith [OMA.P_mo_234395.mVal_add_one p N]
    have hram := hσ pi (by rw [hvpi]; exact WithTop.coe_le_coe.mpr (by omega))
    have hσpi : σ pi - pi = algebraMap (OMA.P_mo_234395.K p)
        (AdjoinRoot (OMA.P_mo_234395.polyF p N)) tPow * z := by
      dsimp only [pi, z]
      rw [map_mul, σ.commutes, mul_sub]
    rw [hσpi, v.map_mul, hvz_zero, add_zero] at hram
    have hv1 : v (algebraMap (OMA.P_mo_234395.K p)
        (AdjoinRoot (OMA.P_mo_234395.polyF p N)) tPow) =
        (((p : ℤ) * ((N : ℤ) + 1) : ℤ) : WithTop ℤ) := by
      change OMA.P_mo_234395.vFun p N (algebraMap _ _ tPow) = _
      rw [OMA.P_mo_234395.vFun_algebraMap p N ht_ne, ht_ord]
    rw [hv1, WithTop.coe_le_coe] at hram
    have hn_eq : ((n + 1 : ℕ) : ℤ) = (p : ℤ) * ((N : ℤ) + 1) + 1 := by
      dsimp only [n]; push_cast; ring
    linarith
