import OMAStatements.S_mo_217526
import Mathlib

namespace OMA.Aux217526
open OMA.S_mo_217526 Filter Topology

theorem two_eq (X : ℕ) (hX : 3 ≤ X) : gaps 2 X = pairs 2 X := by
  classical
  unfold gaps pairs cnt
  congr 2
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hp, hi, h1, h2, _⟩
    exact ⟨hp, hi, h1, h2, trivial⟩
  · rintro ⟨hp, hi, h1, h2, _⟩
    refine ⟨hp, hi, h1, h2, fun j hj hk hprime => ?_⟩
    have := h1.eq_two_or_odd
    have := hprime.eq_two_or_odd
    omega

theorem loss6 (X : ℕ) (hX : 3 ≤ X) :
    pairs 6 X - gaps 6 X = cnt 6 (fun p => (p+2).Prime ∨ (p+4).Prime) X := by
  classical
  let t := (Finset.Icc X (2*X)).filter (fun p => p+6 ≤ 2*X ∧ p.Prime ∧ (p+6).Prime)
  let ok := fun p : ℕ => ∀ j : ℕ, 0 < j → j < 6 → ¬(p+j).Prime
  have h₁ : pairs 6 X = t.card := by simp [pairs, cnt, t]
  have h₂ : gaps 6 X = (t.filter ok).card := by simp [gaps, cnt, t, ok, Finset.filter_filter, and_assoc]
  have h₃ : cnt 6 (fun p => (p+2).Prime ∨ (p+4).Prime) X = (t.filter fun p => ¬ ok p).card := by
    unfold cnt
    congr 2
    ext p
    simp only [t, Finset.mem_filter, Finset.mem_Icc, ok, not_forall]
    constructor
    · rintro ⟨hx, hu, hp, hq, hh⟩
      refine ⟨⟨hx, hu, hp, hq⟩, ?_⟩
      rcases hh with h | h
      · exact ⟨2, by omega, by omega, by simpa using h⟩
      · exact ⟨4, by omega, by omega, by simpa using h⟩
    · rintro ⟨⟨hx, hu, hp, hq⟩, j, hj, hj', hjp⟩
      have h' : (p+j).Prime := by simpa using hjp
      have := hp.eq_two_or_odd
      have := h'.eq_two_or_odd
      have : j = 2 ∨ j = 4 := by omega
      exact ⟨hx, hu, hp, hq, this.elim (fun e => Or.inl (e ▸ h')) (fun e => Or.inr (e ▸ h'))⟩
  rw [h₁, h₂, h₃, sub_eq_iff_eq_add]
  exact_mod_cast (Finset.card_filter_add_card_filter_not (s := t) ok).symm.trans (Nat.add_comm _ _)

theorem of_loss (A : ℝ) (hA : 0 < A)
    (h2 : Tendsto (fun X => pairs 2 X / scale X) atTop (𝓝 A))
    (h6 : Tendsto (fun X => pairs 6 X / scale X) atTop (𝓝 (2*A)))
    (hloss : Tendsto (fun X => (pairs 6 X - gaps 6 X) / scale X) atTop (𝓝 0)) :
    Tendsto (fun X => gaps 6 X / gaps 2 X) atTop (𝓝 2) := by
  have hgap : Tendsto (fun X => gaps 6 X / scale X) atTop (𝓝 (2*A)) := by
    simpa only [sub_div, sub_sub_cancel, sub_zero] using h6.sub hloss
  have h := hgap.div h2 hA.ne'
  rw [mul_div_cancel_right₀ _ hA.ne'] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with X hX
  rw [two_eq X hX]
  have hpos : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hs : scale X ≠ 0 := by
    unfold scale
    exact div_ne_zero (by positivity) (pow_ne_zero _ (Real.log_pos hpos).ne')
  change _ / scale X / (_ / scale X) = _
  rw [div_div_div_cancel_right₀ hs]

end OMA.Aux217526
namespace OMA.Aux217526
open Finset Real
noncomputable def invNat : ℕ →* ℝ where
  toFun m := (m:ℝ)⁻¹
  map_one' := by simp
  map_mul' := by simp [mul_comm]

lemma euler_lower (Y : ℕ) :
    Real.log (Y+1 : ℕ) ≤ ∏ p ∈ Y.primesLE, (1-(p:ℝ)⁻¹)⁻¹ := by
  have he := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := invNat) (fun {p} hp => by
      change ‖(p:ℝ)⁻¹‖ < 1
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)) (Y+1)
  let s := Finset.Icc 1 Y
  let emb : ↥s ↪ (Y+1).smoothNumbers :=
    ⟨fun m => ⟨m.1,Nat.mem_smoothNumbers_of_lt ((Finset.mem_Icc.mp m.2).1) (by have := (Finset.mem_Icc.mp m.2).2; omega)⟩,
      fun m n h => Subtype.ext (congrArg (fun z : (Y+1).smoothNumbers => z.val) h)⟩
  have hh := sum_le_hasSum (Finset.univ.map emb) (fun i _ => show 0 ≤ ((i.val:ℝ)⁻¹) by positivity) he.2
  rw [Finset.sum_map] at hh
  change (∑ i : ↥s, ((i.1:ℝ)⁻¹)) ≤ ∏ p ∈ Y.primesLE, (1-(p:ℝ)⁻¹)⁻¹ at hh
  rw [Finset.sum_coe_sort s (fun i : ℕ => (i:ℝ)⁻¹)] at hh
  calc
    _ ≤ (harmonic Y : ℝ) := log_add_one_le_harmonic _
    _ = ∑ i ∈ s,(i:ℝ)⁻¹ := by simp [s,harmonic_eq_sum_Icc]
    _ ≤ _ := hh

noncomputable def wgt (p : ℕ) : ℝ := 3/((p:ℝ)-3)
def pset (Y : ℕ) := Y.primesLE.filter (7 ≤ ·)
noncomputable def massW (s : Finset ℕ) := ∏ p ∈ s, wgt p
def modW (s : Finset ℕ) := ∏ p ∈ s, p

lemma wgt_pos {p : ℕ} (h : 7 ≤ p) : 0 < wgt p := by
  have h' : (7:ℝ) ≤ p := by exact_mod_cast h
  exact div_pos (by norm_num) (by linarith)

lemma mass_pos {s : Finset ℕ} (hs : ∀ p ∈ s, 7 ≤ p) : 0 < massW s :=
  Finset.prod_pos fun p hp => wgt_pos (hs _ hp)

lemma factor_cube (p : ℕ) (h : 7 ≤ p) : ((1-(p:ℝ)⁻¹)⁻¹)^3 ≤ 1+wgt p := by
  have hp : (7:ℝ) ≤ p := by exact_mod_cast h
  have he : (1-(p:ℝ)⁻¹)⁻¹ = (p:ℝ)/(p-1) := by field_simp
  rw [he,div_pow,wgt]
  have hpos : (0:ℝ) < (p-1:ℝ)^3 := pow_pos (by linarith) _
  apply (div_le_iff₀ hpos).mpr
  have ht : 0 < (p:ℝ)-3 := by linarith
  rw [show 1+3/((p:ℝ)-3) = (p:ℝ)/(p-3) by field_simp; ring, div_mul_eq_mul_div, le_div_iff₀ ht]
  nlinarith [mul_nonneg (show 0 ≤ (p:ℝ) by positivity) (show 0 ≤ 3*(p:ℝ)-1 by linarith)]

lemma full_lower (Y : ℕ) (hY : 6 ≤ Y) :
    (Real.log (Y+1:ℕ))^3 ≤ 64 * ∏ p ∈ pset Y, (1+wgt p) := by
  let r := fun p : ℕ => (1-(p:ℝ)⁻¹)⁻¹
  have hsplit : Y.primesLE = {2,3,5} ∪ pset Y := by
    ext p
    simp only [Nat.mem_primesLE, Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
      pset,Finset.mem_filter]
    constructor
    · rintro ⟨hl,hp⟩
      by_cases h : 7≤p
      · tauto
      · have : p ≤ 6 := by omega
        interval_cases p <;> norm_num at *
    · rintro ((rfl|rfl|rfl) | ⟨hp,_⟩)
      all_goals first | exact hp | exact ⟨by omega,by decide⟩
  have hd : Disjoint ({2,3,5}:Finset ℕ) (pset Y) := by
    rw [Finset.disjoint_left]
    intro p hp hq; have := (Finset.mem_filter.mp hq).2
    simp at hp; omega
  have he := euler_lower Y
  change Real.log (Y+1:ℕ) ≤ ∏ p ∈ Y.primesLE,r p at he
  rw [hsplit,Finset.prod_union hd] at he
  have h0 : 0 ≤ Real.log (Y+1:ℕ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Y+1 by omega))
  have h := pow_le_pow_left₀ h0 he 3
  rw [mul_pow, ← Finset.prod_pow (pset Y)] at h
  have hsmall : (∏ p ∈ ({2,3,5}:Finset ℕ), r p)^3 ≤ 64 := by norm_num [r]
  have hp0 {p : ℕ} (hp : p ∈ pset Y) : 0 ≤ r p := by
    have hh : (7:ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2
    dsimp [r]; apply inv_nonneg.mpr
    have := inv_lt_one_of_one_lt₀ (by linarith : (1:ℝ)<p)
    linarith
  exact h.trans (mul_le_mul hsmall (Finset.prod_le_prod (fun p hp => pow_nonneg (hp0 hp) _) (fun p hp => factor_cube p (Finset.mem_filter.mp hp).2)) (Finset.prod_nonneg fun p hp => pow_nonneg (hp0 hp) _) (by norm_num))

lemma log_weights (n : ℕ) :
    ∑ p ∈ ((2:ℕ)^n).primesLE, Real.log ((p:ℕ):ℝ) / (p:ℝ) ≤ (n:ℝ)*(2*Real.log 4) := by
  induction n with
  | zero => simp only [pow_zero,show Nat.primesLE 1 = ∅ by decide,Finset.sum_empty,Nat.cast_zero,zero_mul,le_refl]
  | succ n ih =>
    let y := 2^n
    let z := 2^(n+1)
    have hy : 0 < y := by dsimp [y]; positivity
    have hyz : y ≤ z := Nat.pow_le_pow_right (by decide) (by omega)
    have zz : (z:ℝ) = 2*y := by simp [z,y,pow_succ,mul_comm]
    have hs : y.primesLE ⊆ z.primesLE := Nat.primesLE_mono hyz
    have hu := Finset.sum_sdiff hs (f := fun p : ℕ => Real.log ((p:ℕ):ℝ) / (p:ℝ))
    have he : ∑ p ∈ z.primesLE \ y.primesLE, Real.log ((p:ℕ):ℝ) / (p:ℝ) ≤
        (∑ p ∈ z.primesLE, Real.log ((p:ℕ):ℝ)) / y := by
      rw [Finset.sum_div]
      apply le_trans (Finset.sum_le_sum (s := z.primesLE \ y.primesLE) (g := fun p : ℕ => Real.log ((p:ℕ):ℝ) / (y:ℝ)) ?_) ?_
      · intro p hp
        obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hp
        have hpr := Nat.prime_of_mem_primesLE h1
        have hlt : y < p := by by_contra! hh; exact h2 (Nat.mem_primesLE.mpr ⟨hh,hpr⟩)
        exact div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast hpr.one_le)) (by exact_mod_cast hy) (by exact_mod_cast hlt.le)
      · apply Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        intro p hp _
        exact div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)) (by positivity)
    rw [← Chebyshev.theta_eq_sum_primesLE_log] at he
    have htheta := Chebyshev.theta_le_log4_mul_x (by positivity : 0 ≤ (z:ℝ))
    have he' : (∑ p ∈ z.primesLE \ y.primesLE, Real.log ((p:ℕ):ℝ) / (p:ℝ)) ≤ 2*Real.log 4 :=
      he.trans ((div_le_iff₀ (by exact_mod_cast hy)).mpr (by calc
        _ ≤ Real.log 4*(z:ℝ) := htheta
        _ = _ := by rw [zz]; ring))
    change (∑ p ∈ z.primesLE, Real.log ((p:ℕ):ℝ)/(p:ℝ)) ≤ _
    push_cast
    change (∑ p ∈ y.primesLE,Real.log ((p:ℕ):ℝ)/p) ≤ _ at ih
    linarith only [hu,he',ih]

open Finset Real
noncomputable def fullW (P : Finset ℕ) := ∏ p ∈ P, (1+wgt p)
noncomputable def logW (s : Finset ℕ) := ∑ p ∈ s, Real.log ((p:ℕ):ℝ)
noncomputable def pressure (P : Finset ℕ) := ∑ p ∈ P, 3*(Real.log ((p:ℕ):ℝ)/(p:ℝ))
def short (P : Finset ℕ) (D : ℕ) := P.powerset.filter (fun s => modW s ≤ D)
noncomputable def shortW (P : Finset ℕ) (D : ℕ) := ∑ s ∈ short P D,massW s

lemma sum_mass (P : Finset ℕ) : (∑ s ∈ P.powerset, massW s) = fullW P := by
  simp [massW,fullW,Finset.prod_one_add]

lemma sum_moment (P : Finset ℕ) (hP : ∀ p∈P, 7≤p) :
    (∑ s ∈ P.powerset, massW s*logW s) = fullW P * pressure P := by
  induction P using Finset.induction_on with
  | empty => simp [logW,massW,fullW,pressure]
  | @insert a P ha ih =>
    have ha7 := hP _ (Finset.mem_insert_self _ _)
    have haa : (7:ℝ) ≤ a := by exact_mod_cast ha7
    have hsub := fun p hp => hP p (Finset.mem_insert_of_mem hp)
    rw [Finset.sum_powerset_insert ha, ih hsub]
    have hsum : (∑ s ∈ P.powerset, massW (insert a s)*logW (insert a s)) =
        (wgt a*Real.log a)*fullW P + wgt a*(fullW P*pressure P) := by
      rw [← ih hsub,← sum_mass,Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s hs
      have hna : a ∉ s := fun h => ha (Finset.mem_powerset.mp hs h)
      simp only [massW,logW,Finset.prod_insert hna,Finset.sum_insert hna]
      ring
    rw [hsum]
    simp only [fullW,pressure,Finset.prod_insert ha,Finset.sum_insert ha]
    change fullW P * pressure P + (wgt a * Real.log a * fullW P + wgt a * (fullW P * pressure P)) = ((1+wgt a)*fullW P)*(3*(Real.log a/a)+pressure P)
    have he : (1+wgt a)*(3*((Real.log a)/a)) = wgt a*Real.log a := by
      unfold wgt
      field_simp [show (a:ℝ) ≠ 0 by linarith,show (a:ℝ)-3 ≠ 0 by linarith]; ring
    linear_combination -fullW P * he

lemma pressure_bound (n : ℕ) : pressure (pset (2^n)) ≤ 6*(n:ℝ)*Real.log 4 := by
  unfold pressure
  rw [← Finset.mul_sum]
  have hh := log_weights n
  have he : (∑ p ∈ pset (2^n),Real.log ((p:ℕ):ℝ)/p) ≤ ∑ p ∈ ((2:ℕ)^n).primesLE,Real.log ((p:ℕ):ℝ)/p := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro p hp _
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)) (by positivity)
  linarith

lemma truncated_mass (n : ℕ) (hn : 3 ≤ n) :
    let Y := 2^n
    let P := pset Y
    let D := Y^32
    ((n:ℝ)*Real.log 2)^3 ≤ 128 * shortW P D := by
  dsimp only
  let Y : ℕ := 2^n
  let P := pset Y
  let D := Y^32
  change ((n:ℝ)*Real.log 2)^3 ≤ 128 * shortW P D
  have hP (p) (hp : p∈P) : 7≤p := (Finset.mem_filter.mp hp).2
  have sub (s) (hs : s ∈ P.powerset) := fun p hp => hP p (Finset.mem_powerset.mp hs hp)
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have logY : Real.log (Y:ℝ) = n*Real.log 2 := by simp [Y,Real.log_pow]
  have hD : 0 < D := by dsimp [D,Y]; positivity
  have logD : Real.log (D:ℝ) = 32*((n:ℝ)*Real.log 2) := by simp [D,Real.log_pow,logY]
  have log4 : Real.log 4 = 2*Real.log 2 := by rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  have hfull : 0 ≤ fullW P := Finset.prod_nonneg fun p hp => (by have := wgt_pos (hP p hp); linarith)
  let tail := P.powerset.filter (fun s => ¬ modW s ≤ D)
  let Ht := ∑ s ∈ tail, massW s
  have he : shortW P D + Ht = fullW P := (Finset.sum_filter_add_sum_filter_not _ _ _).trans (sum_mass P)
  have hm : Real.log (D:ℝ) * Ht ≤ fullW P * pressure P := by
    rw [← sum_moment P hP]
    dsimp only [Ht]; rw [Finset.mul_sum]
    apply le_trans (Finset.sum_le_sum (g := fun s => massW s*logW s) ?_) ?_
    · intro s hs
      obtain ⟨hps,hgt⟩ := Finset.mem_filter.mp hs
      have hM : 0 < modW s := Finset.prod_pos fun p hp => lt_of_lt_of_le (by decide : 0<7) (sub s hps p hp)
      have hl : Real.log (modW s : ℝ) = logW s := by
        simp only [modW,logW,Nat.cast_prod]
        exact Real.log_prod (fun p hp => by exact_mod_cast (show p≠0 by have := sub s hps p hp; omega))
      rw [mul_comm,← hl]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hD) (by exact_mod_cast (show D ≤ modW s by omega))) (mass_pos (sub s hps)).le
    · apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro s hs _
      exact mul_nonneg (mass_pos (sub s hs)).le (Finset.sum_nonneg fun p hp => Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by have := sub s hs p hp; omega)))
  have hp := pressure_bound n
  rw [log4] at hp
  change pressure P ≤ _ at hp
  have ht : Ht ≤ fullW P / 2 := by
    rw [logD] at hm
    have := hm.trans (mul_le_mul_of_nonneg_left hp hfull)
    have hprod : 0 < (n:ℝ)*Real.log 2 := mul_pos hn0 hl2
    apply le_of_not_gt; intro hc
    nlinarith [mul_pos (sub_pos.mpr hc) hprod, mul_nonneg hfull hprod.le]
  have hy : 6 ≤ Y := (by have : 2^3 ≤ 2^n := Nat.pow_le_pow_right (by decide) hn; change 6 ≤ 2^n; omega)
  have hfl := full_lower Y hy
  change _ ≤ 64*fullW P at hfl
  have hym : n*Real.log 2 ≤ Real.log (Y+1:ℕ) := by
    rw [← logY]; apply Real.log_le_log (by dsimp [Y]; positivity); exact_mod_cast Nat.le_succ Y
  have hh := pow_le_pow_left₀ (mul_nonneg hn0.le hl2.le) hym 3
  linarith only [hh,hfl,he,ht]

end OMA.Aux217526
namespace OMA.Aux217526
open Finset
def modulus (s : Finset ℕ) := ∏ p ∈ s, p

lemma joint_congruence (s : Finset ℕ) (hs : ∀ p ∈ s,p.Prime) (x y : ℕ)
    (hh : ∀ p ∈ s,x ≡ y [MOD p]) : x ≡ y [MOD modulus s] := by
  induction s using Finset.induction_on with
  | empty => change x % 1 = y % 1; omega
  | @insert a s ha ih =>
    have hc : a.Coprime (modulus s) := Nat.coprime_prod_right_iff.mpr fun p hp =>
      (Nat.coprime_primes (hs a (by simp)) (hs p (by simp [hp]))).mpr (by rintro rfl; exact ha hp)
    rw [modulus,Finset.prod_insert ha]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨hh a (by simp),ih (fun p hp => hs p (by simp [hp])) (fun p hp => hh p (by simp [hp]))⟩

set_option maxHeartbeats 600000 in
lemma crt_products (s : Finset ℕ) (hs : ∀ p ∈ s,p.Prime) (f : ℕ → ℕ → ℝ) :
    ∑ n ∈ Finset.range (modulus s), (∏ p ∈ s, f p (n%p)) =
    ∏ p ∈ s, ∑ r ∈ Finset.range p, f p r := by
  classical
  let phi (x : Fin (modulus s)) (p : ↥s) : Fin p.1 := ⟨x.1%p.1,Nat.mod_lt _ (hs _ p.2).pos⟩
  have inj : Function.Injective phi := by
    intro x y h
    have he := joint_congruence s hs x.val y.val (fun p hp => congrArg Fin.val (congrFun h (⟨p,hp⟩:↥s)))
    apply Fin.ext
    simpa [Nat.ModEq,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] using he
  have cb : Fintype.card (Fin (modulus s)) = Fintype.card (∀ p : ↥s, Fin p.1) := by
    calc
      _ = modulus s := Fintype.card_fin _
      _ = ∏ p : ↥s,p.val := (Finset.prod_coe_sort s id).symm
      _ = _ := by rw [Fintype.card_pi]; simp only [Fintype.card_fin]
  let e := Equiv.ofBijective phi ((Fintype.bijective_iff_injective_and_card phi).mpr ⟨inj,cb⟩)
  calc
    _ = ∑ x : Fin (modulus s), ∏ p : ↥s, f p.1 ((e x p).val) := by
      rw [← Fin.sum_univ_eq_sum_range (fun n : ℕ => ∏ p ∈ s, f p (n%p))]
      apply Finset.sum_congr rfl; intro n _
      change _ = ∏ p : ↥s, f p.val (n.val % p.val)
      exact (Finset.prod_coe_sort s _).symm
    _ = ∑ v : (∀ p : ↥s, Fin p.1), ∏ p : ↥s, f p.1 (v p).val := e.sum_comp (fun (v : ∀ p : ↥s,Fin p.val) => ∏ p : ↥s, f p.1 (v p).val)
    _ = ∏ p : ↥s, ∑ r : Fin p.1, f p.1 r.val := (Fintype.prod_sum (fun (p:↥s) (r:Fin p.val) => f p.val r.val)).symm
    _ = _ := by
      simp_rw [Fin.sum_univ_eq_sum_range]
      exact Finset.prod_coe_sort s (fun p : ℕ => ∑ r ∈ range p,f p r)
end OMA.Aux217526
namespace OMA.Aux217526
open Finset

def bad (j p : ℕ) : Finset ℕ := {0,p-j,p-6}
noncomputable def coef (j p r : ℕ) : ℝ := if r∈bad j p then -1 else wgt p

lemma bad_sum (j p : ℕ) (hj : j=2 ∨ j=4) (hp : 7≤p) (a b : ℝ) :
    (∑ r ∈ range p, if r∈bad j p then a else b) = 3*a+((p:ℝ)-3)*b := by
  have hsub : bad j p ⊆ range p := by
    intro x hx
    simp [bad] at hx
    rw [mem_range]; omega
  have hc : (bad j p).card = 3 := by
    simp [bad,show 0 ≠ p-j by omega,show 0 ≠ p-6 by omega,show p-j ≠ p-6 by omega]
  rw [Finset.sum_ite]
  have h1 : ((range p).filter (· ∈ bad j p)) = bad j p := by ext; simp; grind
  have h2 : ((range p).filter (fun x => x ∉ bad j p)) = range p \ bad j p := by ext; simp
  simp only [h1,h2,Finset.sum_const,Finset.card_sdiff_of_subset hsub,Finset.card_range,hc,nsmul_eq_mul,Nat.cast_ofNat,Nat.cast_sub (show 3≤p by omega)]

lemma coef_mean (j p : ℕ) (hj : j=2 ∨ j=4) (hp : 7≤p) :
    (∑ r ∈ range p,coef j p r) = 0 := by
  unfold coef; rw [bad_sum j p hj hp]
  have hh : (7:ℝ)≤p := by exact_mod_cast hp
  unfold wgt; field_simp [show (p:ℝ)-3 ≠ 0 by linarith]; ring

lemma coef_square (j p : ℕ) (hj : j=2 ∨ j=4) (hp : 7≤p) :
    (∑ r ∈ range p,coef j p r*coef j p r) = (p:ℝ)*wgt p := by
  have he r : coef j p r*coef j p r = if r∈bad j p then 1 else (wgt p)^2 := by
    unfold coef; split <;> ring
  simp_rw [he]; rw [bad_sum j p hj hp]
  have hh : (7:ℝ)≤p := by exact_mod_cast hp
  unfold wgt; field_simp [show (p:ℝ)-3 ≠ 0 by linarith]; ring

lemma coef_abs (j p r : ℕ) (hp : 7≤p) : |coef j p r|≤1 := by
  unfold coef; split
  · norm_num
  · rw [abs_of_pos (wgt_pos hp)]
    have hh : (7:ℝ)≤p := by exact_mod_cast hp
    unfold wgt; apply (div_le_one (by linarith)).mpr; linarith

noncomputable def feat (j : ℕ) (s : Finset ℕ) (n : ℕ) : ℝ := ∏ p ∈ s,coef j p (n%p)

lemma feat_abs (j n : ℕ) (s : Finset ℕ) (hs : ∀ p∈s,7≤p) : |feat j s n|≤1 := by
  unfold feat; rw [Finset.abs_prod]
  exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun p hp => coef_abs _ _ _ (hs _ hp))

lemma feat_prime (j n : ℕ) (hj : j=2 ∨ j=4) (hn : n.Prime) (hnj : (n+j).Prime)
    (hn6 : (n+6).Prime) (s : Finset ℕ) (hs : ∀p∈s,p.Prime ∧ 7≤p ∧ p<n) : feat j s n = massW s := by
  apply Finset.prod_congr rfl
  intro p hp
  obtain ⟨hpr,h7,hpn⟩ := hs _ hp
  apply if_neg
  intro hb
  have nn (k : ℕ) (hk : (n+k).Prime) : (n+k)%p ≠ 0 := by
    intro h
    have := (Nat.dvd_prime hk).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have ha := nn 0 (by simpa using hn)
  have hb' := nn j hnj
  have hc := nn 6 hn6
  simp [bad] at hb
  rw [Nat.add_mod] at hb' hc
  rw [Nat.mod_eq_of_lt (show j<p by omega)] at hb'
  rw [Nat.mod_eq_of_lt (show 6<p by omega)] at hc
  simp only [Nat.add_zero] at ha
  rcases hb with h|h|h
  · exact ha h
  · rw [h, Nat.sub_add_cancel (show j≤p by omega), Nat.mod_self] at hb'; contradiction
  · rw [h, Nat.sub_add_cancel (show 6≤p by omega), Nat.mod_self] at hc; contradiction
end OMA.Aux217526
namespace OMA.Aux217526
open Finset

lemma period_sum_le (f : ℕ → ℝ) (L m : ℕ) (hm : 0 < m) (a : ℝ) (ha : 0≤a)
    (hb : ∀ n, f n ≤ 1) (hp : ∀ k i : ℕ, f (m*k+i) = f i)
    (hs : (∑ i ∈ range m,f i) = m*a) :
    (∑ i ∈ range L,f i) ≤ L*a+m := by
  have block (k : ℕ) : (∑ i ∈ range (m*k),f i) = ((m*k:ℕ):ℝ)*a := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,Finset.sum_range_add,ih]
      simp_rw [hp]; rw [hs]; push_cast; ring
  have Lsplit := Nat.div_add_mod L m
  have rem : (∑ i ∈ range (L%m),f (m*(L/m)+i)) ≤ (L%m:ℕ) := by
    simpa using Finset.sum_le_sum (s := range (L%m)) (g := fun _ => (1:ℝ)) (fun i _ => hb (m*(L/m)+i))
  have leL : ((m*(L/m):ℕ):ℝ) ≤ L := by exact_mod_cast (show m*(L/m)≤L by omega)
  have ltM : ((L%m:ℕ):ℝ) ≤ m := by exact_mod_cast (Nat.mod_lt L hm).le
  calc
    _ = (∑ i ∈ range (m*(L/m)),f i) + ∑ i ∈ range (L%m),f (m*(L/m)+i) := by
      conv_lhs => rw [← Lsplit]
      rw [Finset.sum_range_add]
    _ ≤ _ := by rw [block]; linarith [mul_le_mul_of_nonneg_right leL ha]

lemma full_cross (j : ℕ) (hj : j=2 ∨ j=4) (s t : Finset ℕ)
    (hu : ∀ p∈s∪t,p.Prime ∧ 7≤p) :
    (∑ n ∈ range (modulus (s∪t)), feat j s n*feat j t n) =
    (modulus (s∪t):ℝ)*(if s=t then massW s else 0) := by
  classical
  let f := fun p r : ℕ => (if p∈s then coef j p r else 1)*(if p∈t then coef j p r else 1)
  have hfeat (n : ℕ) : feat j s n * feat j t n = ∏ p∈s∪t,f p (n%p) := by
    simp only [f,Finset.prod_mul_distrib,Finset.prod_ite_mem,Finset.union_inter_cancel_left,
      Finset.union_inter_cancel_right,feat]
  simp_rw [hfeat]
  rw [crt_products _ (fun p hp => (hu p hp).1)]
  by_cases he : s=t
  · subst t
    simp only [if_true, eq_self_iff_true,Finset.union_idempotent]
    rw [show (modulus s:ℝ) = ∏ p∈s,(p:ℝ) by simp [modulus],massW,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    simpa [f,hp] using coef_square j p hj (hu _ (mem_union_left _ hp)).2
  · rw [if_neg he,mul_zero]
    obtain ⟨p,hp⟩ : ∃ p, ¬(p∈s ↔ p∈t) := by by_contra! h; exact he (Finset.ext h)
    by_cases hps : p∈s
    · have hpt : p∉t := by tauto
      have hu' := mem_union_left t hps
      apply Finset.prod_eq_zero hu'
      simpa [f,hps,hpt] using coef_mean j p hj (hu _ hu').2
    · have hpt : p∈t := by tauto
      have hu' := mem_union_right s hpt
      apply Finset.prod_eq_zero hu'
      simpa [f,hps,hpt] using coef_mean j p hj (hu _ hu').2

lemma cross_le (j : ℕ) (hj : j=2 ∨ j=4) (s t : Finset ℕ) (L D : ℕ)
    (hu : ∀ p∈s∪t,p.Prime ∧ 7≤p) (hs : modW s≤D) (ht : modW t≤D) :
    (∑ n ∈ range L,feat j s n*feat j t n) ≤ (L:ℝ)*(if s=t then massW s else 0)+(D:ℝ)^2 := by
  let m := modulus (s∪t)
  have h7s p (h : p∈s) := (hu p (mem_union_left t h)).2
  have h7t p (h : p∈t) := (hu p (mem_union_right s h)).2
  have hm : 0 < m := Finset.prod_pos fun p h => (hu p h).1.pos
  have hper (u : Finset ℕ) (hsub : u⊆s∪t) (k i : ℕ) : feat j u (m*k+i) = feat j u i := by
    apply Finset.prod_congr rfl; intro p hp
    have hdiv : p∣m := Finset.dvd_prod_of_mem id (hsub hp)
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hdiv k),Nat.zero_add,Nat.mod_mod]
  have hb (n : ℕ) : feat j s n*feat j t n ≤ 1 := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    simpa using mul_le_mul (feat_abs _ _ s h7s) (feat_abs _ _ t h7t) (abs_nonneg _) (by norm_num)
  have ha : 0≤(if s=t then massW s else 0) := by split <;> first | exact (mass_pos h7s).le | exact le_rfl
  have hh := period_sum_le (fun n => feat j s n*feat j t n) L m hm _ ha hb
    (fun k i => by rw [hper s Finset.subset_union_left k i,hper t Finset.subset_union_right k i])
    (full_cross j hj s t hu)
  have hmul : m * modW (s∩t) = modW s*modW t := Finset.prod_union_inter
  have hpos : 0 < modW (s∩t) := Finset.prod_pos fun p hp => (hu _ (mem_union_left _ (mem_inter.mp hp).1)).1.pos
  have hle : m≤D*D := (Nat.le_mul_of_pos_right m hpos).trans (hmul ▸ Nat.mul_le_mul hs ht)
  exact hh.trans (by gcongr; exact_mod_cast (by simpa [pow_two] using hle : m≤D^2))
end OMA.Aux217526
namespace OMA.Aux217526
open Finset OMA.S_mo_217526

lemma short_card (P : Finset ℕ) (hP : ∀p∈P,p.Prime) (D : ℕ) : (short P D).card ≤ D := by
  have hp {s} (hs : s∈short P D) := fun p h => hP p (mem_powerset.mp (mem_filter.mp hs).1 h)
  have hc : (short P D).card ≤ (Icc 1 D).card := by
    apply Finset.card_le_card_of_injOn modW
    · intro s hs
      exact mem_Icc.mpr ⟨Finset.prod_pos (fun p h => (hp hs p h).pos),(mem_filter.mp hs).2⟩
    · intro s hs t ht he
      exact (Nat.primeFactors_prod (hp hs)).symm.trans ((congrArg Nat.primeFactors he).trans (Nat.primeFactors_prod (hp ht)))
  simpa using hc

lemma moment (j : ℕ) (hj : j=2 ∨ j=4) (P : Finset ℕ) (hP : ∀p∈P,p.Prime ∧ 7≤p) (L D : ℕ) :
    (∑ n ∈ range L, (∑ s ∈ short P D,feat j s n)^2) ≤ (L:ℝ)*shortW P D + (D:ℝ)^4 := by
  classical
  let S := short P D
  have hx (s t : Finset ℕ) (hs : s∈S) (ht : t∈S) := cross_le j hj s t L D
    (fun p hp => hP p ((mem_union.mp hp).elim (fun h => mem_powerset.mp (mem_filter.mp hs).1 h) (fun h => mem_powerset.mp (mem_filter.mp ht).1 h)))
    (mem_filter.mp hs).2 (mem_filter.mp ht).2
  have exp (n : ℕ) : (∑ s∈S,feat j s n)^2 = ∑ s∈S,∑ t∈S, feat j s n*feat j t n := by
    rw [pow_two,Finset.sum_mul]; simp_rw [Finset.mul_sum]
  have hg (s : Finset ℕ) (hs : s∈S) :
      (∑ t∈S, ((L:ℝ)*(if s=t then massW s else 0)+(D:ℝ)^2)) =
      (L:ℝ)*massW s + S.card*(D:ℝ)^2 := by
    rw [Finset.sum_add_distrib,← Finset.mul_sum]; simp [hs]
  have hc : (S.card:ℝ)≤D := by exact_mod_cast short_card P (fun p hp => (hP p hp).1) D
  change (∑ n ∈ range L, (∑ s ∈ S,feat j s n)^2) ≤ _
  calc
    _ = ∑ s∈S,∑ t∈S,∑ n∈range L,feat j s n*feat j t n := by
      simp_rw [exp]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro _ _; rw [Finset.sum_comm]
    _ ≤ ∑ s∈S,∑ t∈S, ((L:ℝ)*(if s=t then massW s else 0)+(D:ℝ)^2) :=
      Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun t ht => hx s t hs ht
    _ = (L:ℝ)*shortW P D + (S.card:ℝ)^2*(D:ℝ)^2 := by
      rw [Finset.sum_congr rfl hg,Finset.sum_add_distrib,← Finset.mul_sum]
      simp only [Finset.sum_const,nsmul_eq_mul]; unfold shortW; dsimp only [S]; ring
    _ ≤ _ := by
      apply add_le_add_right
      calc
        _ ≤ (D:ℝ)^2*(D:ℝ)^2 := by gcongr
        _ = _ := by ring

lemma triples_bound (X Y D j : ℕ) (hj : j=2 ∨ j=4) (hYX : Y < X) (hDX : D^4 ≤ X) (hD : 1≤D) :
    cnt 6 (fun p => (p+j).Prime) X * shortW (pset Y) D ≤ 4*X := by
  classical
  let P := pset Y
  let S := short P D
  let H := shortW P D
  let T := (Finset.Icc X (2*X)).filter (fun p => p+6≤2*X ∧ p.Prime ∧ (p+6).Prime ∧ (p+j).Prime)
  have hp (p) (h : p∈P) : p.Prime ∧ 7≤p :=
    ⟨Nat.prime_of_mem_primesLE (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have hs (s) (h : s∈S) : s⊆P := mem_powerset.mp (mem_filter.mp h).1
  have hH : 1≤H := by
    have he : ∅∈S := mem_filter.mpr ⟨by simp,by simpa [modW] using hD⟩
    have hh := Finset.single_le_sum (f := massW) (fun s h => (mass_pos (fun p h' => (hp _ (hs s h h')).2)).le) he
    change 1 ≤ ∑ s∈S,massW s
    simpa only [massW,Finset.prod_empty] using hh
  have hfeat (n : ℕ) (hn : n∈T) : (∑ s∈S,feat j s n) = H := by
    obtain ⟨hi,_,h1,h6,hj'⟩ := mem_filter.mp hn
    apply Finset.sum_congr rfl; intro s h
    apply feat_prime _ _ hj h1 hj' h6
    intro p h'
    have hh := hs s h h'
    have := (Nat.mem_primesLE.mp (mem_filter.mp hh).1).1
    exact ⟨(hp p hh).1,(hp p hh).2,by have := (mem_Icc.mp hi).1; omega⟩
  have hsub : T⊆range (2*X+1) := by intro n h; exact mem_range.mpr (by have := (mem_Icc.mp (mem_filter.mp h).1).2; omega)
  have hleft : (T.card:ℝ)*H^2 ≤ ∑ n∈range (2*X+1),(∑ s∈S,feat j s n)^2 := by
    calc
      _ = ∑ n∈T,(∑ s∈S,feat j s n)^2 := by
        rw [Finset.sum_congr rfl (fun n hn => congrArg (fun z:ℝ => z^2) (hfeat n hn))]; simp
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => sq_nonneg _)
  have hm := moment j hj P hp (2*X+1) D
  change _ ≤ _ * H + _ at hm
  push_cast at hm
  have hX : (1:ℝ)≤X := by exact_mod_cast (show 1≤X by omega)
  have h4 : (D:ℝ)^4≤X := by exact_mod_cast hDX
  have hcnt : cnt 6 (fun p => (p+j).Prime) X = (T.card:ℝ) := by simp [cnt,T]
  rw [hcnt]; change (T.card:ℝ)*H ≤ 4*X
  apply le_of_not_gt
  intro hc
  have hpos : 0 < H := by linarith
  have hh := mul_pos (sub_pos.mpr hc) hpos
  have := hleft.trans hm
  nlinarith [mul_nonneg (sub_nonneg.mpr hX) hpos.le, mul_nonneg (sub_nonneg.mpr hH) (show (0:ℝ)≤X by positivity)]
end OMA.Aux217526
namespace OMA.Aux217526
open Finset OMA.S_mo_217526 Filter Topology

lemma cnt_or (X : ℕ) (a b : ℕ → Prop) :
    cnt 6 (fun p => a p ∨ b p) X ≤ cnt 6 a X + cnt 6 b X := by
  classical
  unfold cnt
  push_cast
  norm_cast
  apply le_trans (Finset.card_le_card (t := _ ∪ _) ?_) (Finset.card_union_le _ _)
  intro p hp
  simp only [Finset.mem_filter,Finset.mem_union] at *
  tauto

lemma triple_scale (X : ℕ) (hX : 2^384 ≤ X) :
    0 ≤ (pairs 6 X-gaps 6 X)/scale X ∧
    (pairs 6 X-gaps 6 X)/scale X ≤ (1024*256^3)/Real.log X := by
  have hx : 3≤X := le_trans (by decide : 3≤2^384) hX
  have hx0 : X≠0 := by omega
  let n := X.log2/128
  let Y := 2^n
  let D := Y^32
  let H := shortW (pset Y) D
  let c := cnt 6 (fun p => (p+2).Prime ∨ (p+4).Prime) X
  have hh : 384 ≤ X.log2 := (Nat.le_log2 hx0).mpr hX
  have hn : 3≤n := by dsimp [n]; omega
  have hYX : Y<X := (Nat.pow_lt_pow_right (by decide : 1<2) (by dsimp [n]; omega)).trans_le (Nat.log2_self_le hx0)
  have hD : 0 < D := by dsimp [D,Y]; positivity
  have hDX : D^4≤X := by
    dsimp [D,Y]
    rw [← pow_mul,← pow_mul]
    apply (Nat.le_log2 hx0).mp
    dsimp [n]; omega
  have ht2 := triples_bound X Y D 2 (Or.inl rfl) hYX hDX hD
  have ht4 := triples_bound X Y D 4 (Or.inr rfl) hYX hDX hD
  have hmass := truncated_mass n hn
  change ((n:ℝ)*Real.log 2)^3 ≤ 128*H at hmass
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hlog2 : (0:ℝ)<Real.log 2 := Real.log_pos (by norm_num)
  have hH : 0≤H := by linarith [pow_nonneg (mul_nonneg hn'.le hlog2.le) 3]
  have hcnt := cnt_or X (fun p => (p+2).Prime) (fun p => (p+4).Prime)
  change c ≤ _ at hcnt
  have hcH : c*H≤8*X := by
    change _ * H ≤ _ at ht2 ht4
    linarith [mul_le_mul_of_nonneg_right hcnt hH]
  have hp : X ≤ 2^(256*n) := (Nat.lt_log2_self (n := X)).le.trans
    (Nat.pow_le_pow_right (by decide) (by dsimp [n]; omega))
  have hxR : (1:ℝ)<X := by exact_mod_cast (show 1<X by omega)
  have hl : 0<Real.log (X:ℝ) := Real.log_pos hxR
  have hlg := Real.log_le_log (lt_trans zero_lt_one hxR) (show (X:ℝ) ≤ (2:ℝ)^(256*n) by exact_mod_cast hp)
  rw [Real.log_pow] at hlg
  push_cast at hlg
  have hlg' : Real.log X ≤ 256*((n:ℝ)*Real.log 2) := by linarith
  have cub := pow_le_pow_left₀ hl.le hlg' 3
  rw [mul_pow] at cub
  have hc : 0 ≤ c := by dsimp [c,cnt]; positivity
  have hcl : c*(Real.log X)^3 ≤ (1024*256^3)*X := by
    have step := mul_le_mul_of_nonneg_left (cub.trans (mul_le_mul_of_nonneg_left hmass (by norm_num))) hc
    linarith
  rw [loss6 X hx]
  change 0 ≤ c / scale X ∧ c / scale X ≤ _
  constructor
  · exact div_nonneg hc (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  · unfold scale
    rw [div_div_eq_mul_div,div_le_div_iff₀ (by positivity) hl]
    linarith only [hcl]

end OMA.Aux217526

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_217526.main := by
  intro A hA h2 h6
  apply OMA.Aux217526.of_loss A hA h2 h6
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  · filter_upwards [Filter.eventually_ge_atTop (2^384 : ℕ)] with X hX using (OMA.Aux217526.triple_scale X hX).1
  · filter_upwards [Filter.eventually_ge_atTop (2^384 : ℕ)] with X hX using (OMA.Aux217526.triple_scale X hX).2
