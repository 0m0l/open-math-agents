import FormalConjectures.Books.BugeaudDistributionModuloOne.Problem10_8
import Mathlib
section
namespace OMA.cf
def H1:Prop:=
  ∀ (p:ℕ),p.Prime→∀k:ℕ,
    dimH {ξ:ℝ | ∃N:ℕ,∀q≥N,
      (1:ℝ)/ (k+1)≤q*padicNorm p q*distToNearestInt (q*ξ)}=0
def H2:Prop:=
  ∀ (p:ℕ),p.Prime→
    {ξ:ℝ | Filter.atTop.liminf
      (fun q:ℕ↦q*padicNorm p q*distToNearestInt (q*ξ))≠0}⊆
    ⋃k:ℕ,{ξ:ℝ | ∃N:ℕ,∀q≥N,
      (1:ℝ)/ (k+1)≤q*padicNorm p q*distToNearestInt (q*ξ)}
theorem main:H1→H2→type_of%@Bugeaud08.problem_10_8.variants.exceptional_set_dimH_zero:=by
  intro h1 h2 p hp
  have hzero:∀k:ℕ,
      dimH {ξ:ℝ | ∃N:ℕ,∀q≥N,
        (1:ℝ)/ (k+1)≤q*padicNorm p q*distToNearestInt (q*ξ)}=0:=h1 p hp
  have hle:dimH {ξ:ℝ | Filter.atTop.liminf
      (fun q:ℕ↦q*padicNorm p q*distToNearestInt (q*ξ))≠0}≤0:=by
    calc dimH {ξ:ℝ | Filter.atTop.liminf
          (fun q:ℕ↦q*padicNorm p q*distToNearestInt (q*ξ))≠0}
        ≤dimH (⋃k:ℕ,{ξ:ℝ | ∃N:ℕ,∀q≥N,
            (1:ℝ)/ (k+1)≤q*padicNorm p q*distToNearestInt (q*ξ)}):=
          dimH_mono (h2 p hp)
      _=⨆k:ℕ,dimH {ξ:ℝ | ∃N:ℕ,∀q≥N,
            (1:ℝ)/ (k+1)≤q*padicNorm p q*distToNearestInt (q*ξ)}:=by
          rw [dimH_iUnion]
      _=0:=by simp only [hzero,iSup_const]
  exact le_antisymm hle zero_le
end OMA.cf
end
section
section
namespace OMA.cd
private def dy (p:ℕ) (δ ξ:ℝ):Prop:=
  ∃ (m q:ℕ) (b:ℤ) (r:ℝ),0<q∧1≤r∧
    (q:ℝ)/ (r* (p:ℝ)^ (2*m))<δ∧
    r* |(q:ℝ)*ξ- (b:ℝ)| <δ∧
    (p:ℝ)^ (2*m)* (padicNorm p q:ℝ)<δ∧
    (padicNorm p b:ℝ)<δ
private def bS (p:ℕ) (x:ℚ):Prop:=
  ∃ (a:ℤ) (d:ℕ),x=(a:ℚ)/ (p:ℚ)^d
private def bQ (p:ℕ) (δ ξ:ℝ):Prop:=
  ∃ (m:ℕ) (q b:ℚ) (r:ℝ),(q≠0∨b≠0)∧
    bS p q∧bS p b∧1≤r∧
    |(q:ℝ)| / (r* (p:ℝ)^ (2*m))<δ∧
    r* |(q:ℝ)*ξ- (b:ℝ)| <δ∧
    (p:ℝ)^ (2*m)* (padicNorm p q:ℝ)<δ∧
    (padicNorm p b:ℝ)<δ
private theorem eE {p:ℕ} (hp:p.Prime) {x:ℚ}
    (hx:bS p x) (h0:padicNorm p x≤1):
    ∃a:ℤ,(a:ℚ)=x:=by
  let _:Fact p.Prime:=⟨hp⟩
  obtain ⟨a,d,rfl⟩:=hx
  have hpq: (0:ℚ)<p:=by exact_mod_cast hp.pos
  have hpow:padicNorm p ((p:ℚ)^d)=(p:ℚ)^ (-(d:ℤ)):=by
    rw [padicNorm.eq_zpow_of_nonzero (pow_ne_zero _ hpq.ne'),padicValRat.pow,
      padicValRat.self hp.one_lt,mul_one]
  rw [padicNorm.div,hpow,div_le_iff₀ (zpow_pos hpq _),one_mul] at h0
  obtain ⟨b,hb⟩:=padicNorm.dvd_iff_norm_le.mpr h0
  refine ⟨b,(eq_div_iff (pow_ne_zero d hpq.ne')).2 ?_⟩
  rw [mul_comm]
  exact_mod_cast hb.symm
theorem jI {p:ℕ} (hp:p.Prime) {δ ξ:ℝ} (ht:δ≤1)
    (h:bQ p δ ξ):dy p δ ξ:=by
  obtain ⟨m,q,b,r,hz,hE,hC,hr,hl,h0,hn,hh⟩:=h
  have hpow: (1:ℝ)≤ (p:ℝ)^ (2*m):=one_le_pow₀ (by exact_mod_cast hp.one_lt.le)
  have hB: (padicNorm p q:ℝ)≤1:=by
    have hv: (0:ℝ)≤ (padicNorm p q:ℝ):=
      Rat.cast_nonneg.mpr (padicNorm.nonneg q)
    calc
      _=1* (padicNorm p q:ℝ):=(one_mul _).symm
      _≤ (p:ℝ)^ (2*m)* (padicNorm p q:ℝ):=
        mul_le_mul_of_nonneg_right hpow hv
      _≤1:=hn.le.trans ht
  obtain ⟨a,rfl⟩:=eE hp hE (by exact_mod_cast hB)
  obtain ⟨b,rfl⟩:=eE hp hC (by exact_mod_cast hh.le.trans ht)
  push_cast at hl h0
  have hF:a≠0:=by
    rintro rfl
    have hb:b≠0:=by simpa using hz
    have hM: (1:ℝ)≤ |(b:ℝ)| :=by
      exact_mod_cast Int.one_le_abs hb
    have hK:1≤r* |(b:ℝ)| :=by nlinarith
    simp only [Int.cast_zero,zero_mul,zero_sub,abs_neg] at h0
    exact (not_lt_of_ge hK) (h0.trans_le ht)
  have positive (a b:ℤ) (ha:0<a)
      (h₁: |(a:ℝ)| / (r* (p:ℝ)^ (2*m))<δ)
      (h₂:r* |(a:ℝ)*ξ- (b:ℝ)| <δ)
      (h₃: (p:ℝ)^ (2*m)* (padicNorm p a:ℝ)<δ)
      (hJ: (padicNorm p b:ℝ)<δ):dy p δ ξ:=by
    have hcast: ((a.toNat:ℕ):ℤ)=a:=Int.toNat_of_nonneg ha.le
    have hu: ((a.toNat:ℕ):ℝ)=(a:ℝ):=by exact_mod_cast hcast
    have hH: ((a.toNat:ℕ):ℚ)=(a:ℚ):=by exact_mod_cast hcast
    have hA: (0:ℝ)≤a:=by exact_mod_cast ha.le
    refine ⟨m,a.toNat,b,r,by omega,hr, ?_, ?_, ?_,hJ⟩
    · simpa only [hu,abs_of_nonneg hA] using h₁
    · simpa only [hu] using h₂
    · simpa only [hH] using h₃
  rcases lt_or_gt_of_ne hF with ha | ha
  · refine positive (-a) (-b) (by omega) ?_ ?_ ?_ ?_
    · simpa only [Int.cast_neg,abs_neg] using hl
    · have heq:-((a:ℝ)*ξ)- (-(b:ℝ))=-((a:ℝ)*ξ- (b:ℝ)):=by ring
      simpa only [Int.cast_neg,neg_mul,heq,abs_neg] using h0
    · simpa only [Int.cast_neg,padicNorm.neg] using hn
    · simpa only [Int.cast_neg,padicNorm.neg] using hh
  · exact positive a b ha hl h0 hn hh
private theorem kc (p q:ℕ) (hp:p.Prime) (hq:0<q):
    (1:ℝ)≤ (q:ℝ)* (padicNorm p q:ℝ):=by
  let _:Fact p.Prime:=⟨hp⟩
  have hl:p^padicValNat p q∣q:=(padicValNat_dvd_iff_le hq.ne').mpr le_rfl
  have hpow: ((p:ℝ)^padicValNat p q)≤ (q:ℝ):=by
    exact_mod_cast Nat.le_of_dvd hq hl
  have h0: (padicNorm p q:ℝ)=((p:ℝ)^padicValNat p q)⁻¹:=by
    have hn: (q:ℚ)≠0:=by exact_mod_cast hq.ne'
    rw [padicNorm.eq_zpow_of_nonzero hn,padicValRat.of_nat,zpow_neg,zpow_natCast]
    push_cast
    rfl
  have hh: (0:ℝ)<p:=by exact_mod_cast hp.pos
  rw [h0,←div_eq_mul_inv,le_div_iff₀ (pow_pos hh _),one_mul]
  exact hpow
theorem jW {p:ℕ} (hp:p.Prime) {δ ξ:ℝ}
    (hh:0<δ) (h:dy p δ ξ):
    ∃q:ℕ,1<δ* (q:ℝ)∧
      (q:ℝ)* (padicNorm p q:ℝ)*distToNearestInt (q*ξ)<δ^3:=by
  obtain ⟨m,q,b,r,hq,hr,hn,hl,h0,_⟩:=h
  let a:ℝ:=(p:ℝ)^ (2*m)
  let v:ℝ:=padicNorm p q
  let e:ℝ:= |(q:ℝ)*ξ- (b:ℝ)|
  have ha:1≤a:=one_le_pow₀ (by exact_mod_cast hp.one_lt.le)
  have ht:0<a:=zero_lt_one.trans_le ha
  have hv:0≤v:=Rat.cast_nonneg.mpr (padicNorm.nonneg q)
  have hz:0<r:=zero_lt_one.trans_le hr
  have he:0≤e:=abs_nonneg _
  have hu: (0:ℝ)<q:=by exact_mod_cast hq
  change (q:ℝ)/ (r*a)<δ at hn
  change r*e<δ at hl
  change a*v<δ at h0
  have hF:v<δ:=by
    calc
      v=1*v:=(one_mul v).symm
      _≤a*v:=mul_le_mul_of_nonneg_right ha hv
      _<δ:=h0
  have hE:1<δ* (q:ℝ):=by
    calc
      1≤ (q:ℝ)*v:=kc p q hp hq
      _< (q:ℝ)*δ:=mul_lt_mul_of_pos_left hF hu
      _=δ* (q:ℝ):=mul_comm _ _
  have hA: (q:ℝ)/ (r*a)* (r*e)≤δ*δ:=
    mul_le_mul hn.le hl.le (mul_nonneg hz.le he) hh.le
  have hC: (q:ℝ)/ (r*a)* (r*e)* (a*v)<δ^3:=by
    calc
      _≤ (δ*δ)* (a*v):=mul_le_mul_of_nonneg_right hA (mul_nonneg ht.le hv)
      _< (δ*δ)*δ:=mul_lt_mul_of_pos_left h0 (mul_pos hh hh)
      _=δ^3:=by ring
  have hB: (q:ℝ)/ (r*a)* (r*e)* (a*v)=(q:ℝ)*v*e:=by
    field_simp [hz.ne',ht.ne']
  refine ⟨q,hE, ?_⟩
  calc
    (q:ℝ)*v*distToNearestInt (q*ξ)≤ (q:ℝ)*v*e:=
      mul_le_mul_of_nonneg_left (round_le _ b) (mul_nonneg hu.le hv)
    _<δ^3:=hB▸hC
private def jN:Prop:=
  ∀ (p:ℕ),p.Prime→∀δ:ℝ,0<δ→δ≤1→
    dimH {ξ:ℝ | ξ∈Set.Icc 0 1∧¬bQ p δ ξ}=0
private theorem ka (x:ℝ) (z:ℤ):
    distToNearestInt (x+ (z:ℝ))=distToNearestInt x:=by
  unfold distToNearestInt
  rw [round_add_intCast,Int.cast_add,add_sub_add_right_eq_sub]
theorem jd (hB:jN):
    ∀ (p:ℕ),p.Prime→∀k:ℕ,
      dimH {ξ:ℝ | ∃N:ℕ,∀q≥N,
        (1:ℝ)/ (k+1)≤q*padicNorm p q*distToNearestInt (q*ξ)}=0:=by
  intro p hp k
  let threshold:ℝ:=1/ ((k:ℝ)+1)
  let tail (N:ℕ):Set ℝ:={ξ | ∀q:ℕ,N≤q→
    threshold≤q*padicNorm p q*distToNearestInt (q*ξ)}
  have hF (N:ℕ):dimH (tail N)=0:=by
    let δ:ℝ:=1/ ((k:ℝ)+ (N:ℝ)+2)
    have h0:0<δ:=by dsimp [δ];positivity
    have hh:δ≤1:=by
      dsimp only [δ]
      apply (div_le_iff₀ (by positivity)).2
      linarith [Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) N]
    have hn:δ≤threshold:=by
      dsimp only [δ,threshold]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) N])
    have hQ:δ* (N:ℝ)≤1:=by
      dsimp only [δ]
      rw [div_mul_eq_mul_div,one_mul]
      exact (div_le_iff₀ (by positivity)).2 (by linarith [Nat.cast_nonneg (α:=ℝ) k])
    let slice:Set ℝ:=tail N∩Set.Icc 0 1
    have hO:slice⊆ {ξ:ℝ | ξ∈Set.Icc 0 1∧¬bQ p δ ξ}:=by
      rintro ξ ⟨hS,hJ⟩
      refine ⟨hJ,fun hz=> ?_⟩
      obtain ⟨q,hv,hA⟩:=jW hp h0
        (jI hp hh hz)
      have hR:N≤q:=by
        by_contra! hq
        have hE: (q:ℝ)≤N:=by exact_mod_cast hq.le
        exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hE h0.le).trans hQ)) hv
      have hC:δ^3≤δ:=by
        calc
          δ^3=δ^2*δ:=by ring
          _≤1*δ:=mul_le_mul_of_nonneg_right
            ((pow_le_pow_left₀ h0.le hh 2).trans_eq (one_pow 2)) h0.le
          _=δ:=one_mul _
      exact (not_lt_of_ge (hS q hR)) (hA.trans_le (hC.trans hn))
    have hu:dimH slice=0:=
      le_antisymm ((dimH_mono hO).trans_eq (hB p hp δ h0 hh)) zero_le
    have hr:∀ (x:ℝ) (z:ℤ),x+ (z:ℝ)∈tail N↔x∈tail N:=by
      intro x z
      dsimp only [tail,Set.mem_ofPred_eq]
      have hH (q:ℕ):distToNearestInt ((q:ℝ)* (x+ (z:ℝ)))=
          distToNearestInt ((q:ℝ)*x):=by
        rw [mul_add]
        simpa only [Int.cast_mul,Int.cast_natCast] using
          ka ((q:ℝ)*x) ((q:ℤ)*z)
      simp only [hH]
    have ht:tail N⊆⋃z:ℤ,(fun x:ℝ=>x+ (z:ℝ)) '' slice:=by
      intro x hx
      let z:=⌊x⌋
      have hl:Int.fract x+ (z:ℝ)=x:=Int.fract_add_floor x
      have hM:Int.fract x∈tail N:=(hr (Int.fract x) z).1 (by rwa [hl])
      have hi:Int.fract x∈Set.Icc (0:ℝ) 1:=
        ⟨Int.fract_nonneg x,(Int.fract_lt_one x).le⟩
      exact Set.mem_iUnion.mpr ⟨z,Int.fract x,⟨hM,hi⟩,hl⟩
    apply le_antisymm _ zero_le
    refine (dimH_mono ht).trans ?_
    rw [dimH_iUnion]
    apply iSup_le
    intro z
    have hK:Isometry (fun x:ℝ=>x+ (z:ℝ)):=isometry_add_right _
    exact ((hK.dimH_image slice).trans hu).le
  have hN: {ξ:ℝ | ∃N:ℕ,∀q≥N,
      (1:ℝ)/ (k+1)≤q*padicNorm p q*distToNearestInt (q*ξ)}=⋃N,tail N:=by
    ext ξ
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,tail,threshold]
  rw [hN,dimH_iUnion]
  simp [hF]
open scoped MatrixGroups
open Matrix.SpecialLinearGroup
local instance (F:Type) [CommRing F] [TopologicalSpace F]:TopologicalSpace SL(2,F):=
  inferInstanceAs (TopologicalSpace {M:Matrix (Fin 2) (Fin 2) F//M.det=1})
private abbrev cQ (p:ℕ) [Fact p.Prime]:=SL(2,ℝ)×SL(2,ℚ_[p])
private noncomputable def fp (p:ℕ) [hp:Fact p.Prime]:Subgroup (cQ p):=by
  let hh:Localization.Away (p:ℤ)→+*ℝ:=
    IsLocalization.Away.lift (p:ℤ) (g:=Int.castRingHom ℝ) (by
      apply isUnit_iff_ne_zero.mpr
      simpa using (show (p:ℝ)≠0 from Nat.cast_ne_zero.mpr hp.out.ne_zero))
  let h0:Localization.Away (p:ℤ)→+*ℚ_[p]:=
    IsLocalization.Away.lift (p:ℤ) (g:=Int.castRingHom ℚ_[p]) (by
      apply isUnit_iff_ne_zero.mpr
      simpa using (show (p:ℚ_[p])≠0 from Nat.cast_ne_zero.mpr hp.out.ne_zero))
  exact ((map (n:=Fin 2) hh).prod (map (n:=Fin 2) h0)).range
private abbrev aC (p:ℕ) [Fact p.Prime]:=cQ p⧸fp p
private noncomputable def dE (p:ℕ) [hp:Fact p.Prime] (ξ:ℝ) (m:ℕ)
    (r:ℝ) (hr:1≤r):aC p:=by
  have ht:r≠0:=(zero_lt_one.trans_le hr).ne'
  have hpℝ: (p:ℝ)≠0:=Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hpℚ: (p:ℚ_[p])≠0:=Nat.cast_ne_zero.mpr hp.out.ne_zero
  let hh:ℝ:=r* (p:ℝ)^m
  have hn:hh≠0:=mul_ne_zero ht (pow_ne_zero _ hpℝ)
  let h0:ℚ_[p]:=(p:ℚ_[p])^m
  have hl:h0≠0:=pow_ne_zero _ hpℚ
  let u:SL(2,ℝ):=transvection (i:=(1:Fin 2)) (j:=0) one_ne_zero ξ
  exact QuotientGroup.mk (s:=fp p)
    (diag2 hh⁻¹ (inv_ne_zero hn)*u,diag2 h0⁻¹ (inv_ne_zero hl))
open Filter Function MeasureTheory Set
open scoped ENNReal
private noncomputable def act (p:ℕ) [hp:Fact p.Prime]
    (a:ℕ× {r:ℝ//1≤r}) (x:aC p):aC p:=
  let ht:=mul_ne_zero (zero_lt_one.trans_le a.2.property).ne'
    (pow_ne_zero a.1 (Nat.cast_ne_zero.mpr hp.out.ne_zero: (p:ℝ)≠0))
  let hs:=pow_ne_zero a.1 (Nat.cast_ne_zero.mpr hp.out.ne_zero: (p:ℚ_[p])≠0)
  ((diag2 ((a.2:ℝ)* (p:ℝ)^a.1)⁻¹ (inv_ne_zero ht),
    diag2 ((p:ℚ_[p])^a.1)⁻¹ (inv_ne_zero hs)):cQ p)•x
private noncomputable def l3 (p:ℕ) [Fact p.Prime] (x:aC p):aC p:=
  ((diag2 (Real.exp 1)⁻¹ (inv_ne_zero (Real.exp_ne_zero _)),1):cQ p)•x
private def eS (p:ℕ) [Fact p.Prime] [MeasurableSpace (aC p)]
    (ν:ProbabilityMeasure (aC p)):Prop:=
  (∀a,MeasurePreserving (act p a) (ν:Measure (aC p)) ν)∧
  (∀B:Set (aC p),MeasurableSet B→
    (∀a,act p a⁻¹' B=ᵐ[(ν:Measure (aC p))] B)→
    (ν:Measure (aC p)) B=0∨ (ν:Measure (aC p)) B=1)
private noncomputable def fy (p:ℕ) [Fact p.Prime] [MeasurableSpace (aC p)]
    (ν:ProbabilityMeasure (aC p)):ℝ≥0∞:=
  ⨆ (k:ℕ) (P:Fin k→Set (aC p)) (_:∀x:aC p, ∃! i,x∈P i)
    (_:∀i,MeasurableSet (P i)),⨅n:ℕ,ENNReal.ofReal
      ((∑w:Fin (n+1)→Fin k,Real.negMulLog
        (((ν:Measure (aC p)) (⋂t:Fin (n+1),((l3 p)^[t.val])⁻¹' P (w t))).toReal))/
        (n+1:ℝ))
def H1:Prop:=
  ∀ (p:ℕ) [Fact p.Prime] (K:Set (aC p)),IsCompact K→
    ∀ [MeasurableSpace (aC p)] [BorelSpace (aC p)],
    0<dimH {ξ:ℝ | ξ∈Set.Icc 0 1∧
      ∀ (m:ℕ) (r:ℝ) (hr:1≤r),dE p ξ m r hr∈K}→
    ∃ν:ProbabilityMeasure (aC p),
      eS p ν∧ (ν:Measure (aC p)) K=1∧0<fy p ν
def H2:Prop:=
  ∀ (p:ℕ) [Fact p.Prime] (K:Set (aC p)),IsCompact K→
    ∀ [MeasurableSpace (aC p)] [BorelSpace (aC p)]
      (ν:ProbabilityMeasure (aC p)),eS p ν→
        (ν:Measure (aC p)) K=1→fy p ν=0
def H3:Prop:=
  ∀ (p:ℕ) [Fact p.Prime] (δ:ℝ),0<δ→δ≤1→
    ∃K:Set (aC p),IsCompact K∧
      ∀ξ∈Set.Icc (0:ℝ) 1,¬bQ p δ ξ→
        ∀ (m:ℕ) (r:ℝ) (hr:1≤r),dE p ξ m r hr∈K
theorem main:H1→H2→H3→
    OMA.cf.H1:=by
  intro hh hl hn
  apply jd
  intro p hp δ hC hz
  let :Fact p.Prime:=⟨hp⟩
  let :MeasurableSpace (aC p):=borel (aC p)
  let :BorelSpace (aC p):=⟨rfl⟩
  obtain ⟨K,hK,hv⟩:=hn p δ hC hz
  have hB:dimH {ξ:ℝ | ξ∈Set.Icc 0 1∧
      ∀ (m:ℕ) (r:ℝ) (hr:1≤r),dE p ξ m r hr∈K}=0:=by
    refine le_antisymm (le_of_not_gt ?_) zero_le
    intro hPos
    obtain ⟨ν,hE,hA,ht⟩:=hh p K hK hPos
    exact ht.ne' (hl p K hK ν hE hA)
  apply le_antisymm ((dimH_mono ?_).trans_eq hB) zero_le
  rintro ξ ⟨h0,hu⟩
  exact ⟨h0,hv ξ h0 hu⟩
end OMA.cd
end
section
section
namespace a1
open Filter Finset Function MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal Topology
variable {X:Type*} [TopologicalSpace X]
  [MeasurableSpace X] [BorelSpace X]
noncomputable def aA (f:C(X,X)) (ν:ProbabilityMeasure X) (k:ℕ):
    ProbabilityMeasure X:=
  ν.map (f.continuous.iterate k).measurable.aemeasurable
noncomputable def aF (f:C(X,X)) (ν:ProbabilityMeasure X) (n:ℕ):
    ProbabilityMeasure X:=
  ⟨((n+1:ℕ):ℝ≥0∞)⁻¹•∑k∈range (n+1),(aA f ν k:Measure X),
    ⟨by
      rw [Measure.smul_apply,Measure.finsetSum_apply]
      simp only [measure_univ,sum_const,card_range,nsmul_eq_mul,smul_eq_mul,mul_one]
      exact ENNReal.inv_mul_cancel (by simp) (by simp)⟩⟩
private theorem ke (f:C(X,X)) (ν:ProbabilityMeasure X) (k:ℕ):
    (aA f ν k:Measure X).map f=(aA f ν (k+1):Measure X):=by
  change ((ν:Measure X).map (f:X→X)^[k]).map f=
    (ν:Measure X).map (f:X→X)^[k+1]
  rw [Measure.map_map f.continuous.measurable (f.continuous.iterate k).measurable]
  congr 1
  funext x
  exact (iterate_succ_apply' (f:X→X) k x).symm
private theorem fe (g f:C(X,X)) (ν:ProbabilityMeasure X) (n:ℕ):
    (aF f ν n:Measure X).map g=
      ((n+1:ℕ):ℝ≥0∞)⁻¹•∑k∈range (n+1),(aA f ν k:Measure X).map g:=by
  change ((((n+1:ℕ):ℝ≥0∞)⁻¹•∑k∈range (n+1),
    (aA f ν k:Measure X)):Measure X).map g=_
  rw [Measure.map_smul,Measure.map_finset_sum]
  exact g.continuous.measurable.aemeasurable
private theorem eG (g f:C(X,X)) (ν:ProbabilityMeasure X)
    (h0:Function.Commute (g:X→X) (f:X→X))
    (hh:ν.map g.continuous.measurable.aemeasurable=ν) (n:ℕ):
    (aF f ν n).map g.continuous.measurable.aemeasurable=aF f ν n:=by
  apply Subtype.ext
  change (aF f ν n:Measure X).map g=_
  have hl: (ν:Measure X).map g=(ν:Measure X):=congrArg Subtype.val hh
  have he (k:ℕ): (aA f ν k:Measure X).map g=(aA f ν k:Measure X):=by
    change ((ν:Measure X).map (f:X→X)^[k]).map g=
      (ν:Measure X).map (f:X→X)^[k]
    rw [Measure.map_map g.continuous.measurable (f.continuous.iterate k).measurable,
      show (g:X→X)∘ (f:X→X)^[k]=(f:X→X)^[k]∘g from
        funext (h0.iterate_right k),
      ←Measure.map_map (f.continuous.iterate k).measurable g.continuous.measurable,hl]
  simp only [fe,he]
  rfl
private theorem j7 (f:C(X,X)) (ν:ProbabilityMeasure X)
    (u:X→ᵇ ℝ) (n:ℕ):
    (∫x,u x∂((aF f ν n).map f.continuous.measurable.aemeasurable:Measure X))-
      (∫x,u x∂(aF f ν n:Measure X))=
      ((n+1:ℕ):ℝ)⁻¹*
        ((∫x,u x∂(aA f ν (n+1):Measure X))-
          (∫x,u x∂(aA f ν 0:Measure X))):=by
  have hu (k:ℕ):Integrable u (aA f ν k:Measure X):=
    Integrable.of_bound u.continuous.aestronglyMeasurable ‖u‖
      (Eventually.of_forall u.norm_coe_le_norm)
  change (∫x,u x∂(aF f ν n:Measure X).map f)-
    (∫x,u x∂(aF f ν n:Measure X))=_
  rw [fe]
  simp_rw [ke]
  change (∫x,u x∂((n+1:ℕ):ℝ≥0∞)⁻¹•
      (∑k∈range (n+1),(aA f ν (k+1):Measure X)))-
    (∫x,u x∂((n+1:ℕ):ℝ≥0∞)⁻¹•
      (∑k∈range (n+1),(aA f ν k:Measure X)))=_
  simp only [integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul]
  rw [integral_finsetSum_measure (fun k _=>hu (k+1)),
    integral_finsetSum_measure (fun k _=>hu k),←mul_sub]
  congr 1
  let A (k:ℕ):=∫x,u x∂(aA f ν k:Measure X)
  change (∑k∈range (n+1),A (k+1))- (∑k∈range (n+1),A k)=A (n+1)-A 0
  have h0:=sum_range_succ' A (n+1)
  have hlast:=sum_range_succ A (n+1)
  linarith
theorem eU [T2Space X] [HasOuterApproxClosed X]
    (f:C(X,X)) (ν:ℕ→ProbabilityMeasure X) (μ:ProbabilityMeasure X)
    {L:Filter ℕ} [NeBot L] (hL:L≤atTop)
    (h0:Tendsto (fun n=>aF f (ν n) n) L (𝓝 μ)):
    μ.map f.continuous.measurable.aemeasurable=μ:=by
  let μs (n:ℕ):=aF f (ν n) n
  have hf:=ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μs μ h0 f.continuous
  refine tendsto_nhds_unique hf (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr ?_)
  intro u
  let A (n:ℕ):=∫x,u x∂(μs n:Measure X)
  let B (n:ℕ):=∫x,u x∂((μs n).map f.continuous.measurable.aemeasurable:Measure X)
  have hbound (n k:ℕ):‖∫x,u x∂(aA f (ν n) k:Measure X)‖ ≤ ‖u‖ :=by
    simpa using norm_integral_le_of_norm_le_const (μ:=(aA f (ν n) k:Measure X))
      (Eventually.of_forall u.norm_coe_le_norm)
  have hn:Tendsto (fun n:ℕ=> (((n+1:ℕ):ℝ)⁻¹)*(2*‖u‖)) atTop (𝓝 0):=by
    have hh:Tendsto (fun n:ℕ=> ((n+1:ℕ):ℝ)) atTop atTop:=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_apply,zero_mul] using (tendsto_inv_atTop_zero.comp hh).mul_const (2*‖u‖)
  have hl:Tendsto (fun n=>B n-A n) L (𝓝 0):=by
    refine (squeeze_zero_norm (fun n=> ?_) hn).mono_left hL
    change ‖B n-A n‖ ≤_
    rw [show B n-A n=_ from j7 f (ν n) u n,
      norm_mul,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans ((add_le_add (hbound n (n+1)) (hbound n 0)).trans_eq (by ring)))
      (by positivity)
  have hA:Tendsto A L (𝓝 (∫x,u x∂(μ:Measure X))):=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h0 u
  have h:=hl.add hA
  simpa only [zero_add,A,B,sub_add_cancel] using h
theorem fB
    [T2Space X] [HasOuterApproxClosed X] [CompactSpace X]
    (g f:C(X,X)) (ν:ProbabilityMeasure X)
    (hr:Function.Commute (g:X→X) (f:X→X))
    (ht:ν.map g.continuous.measurable.aemeasurable=ν)
    (K:Set (ProbabilityMeasure X)) (hK:IsClosed K)
    (hl:∀n:ℕ,aF f ν n∈K):
    ∃μ∈K,μ.map g.continuous.measurable.aemeasurable=μ∧
      μ.map f.continuous.measurable.aemeasurable=μ:=by
  let μs:=aF f ν
  obtain ⟨μ,hn,hh⟩:=hK.isCompact.exists_mapClusterPt
    (u:=μs) (f:=atTop) (by
      rw [Filter.le_principal_iff]
      change ∀ᶠ n:ℕ in atTop,μs n∈K
      exact Filter.Eventually.of_forall hl)
  obtain ⟨U,hU,h0⟩:=mapClusterPt_iff_ultrafilter.mp hh
  refine ⟨μ,hn,?_,?_⟩
  · have hg:=ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μs μ h0 g.continuous
    have he: (fun n=> (μs n).map g.continuous.measurable.aemeasurable)=μs:=
      funext (eG g f ν hr ht)
    rw [he] at hg
    exact tendsto_nhds_unique hg h0
  · exact eU f (fun _=>ν) μ hU h0
theorem fW
    [T2Space X] [HasOuterApproxClosed X] [CompactSpace X]
    {ι:Type*} (f:ι→C(X,X))
    (hf:∀i j,Function.Commute (f i:X→X) (f j:X→X))
    (K:Set (ProbabilityMeasure X)) (hK:IsClosed K) (hr:K.Nonempty)
    (ht:∀ (i:ι) (ν:ProbabilityMeasure X),ν∈K→
      ∀n:ℕ,aF (f i) ν n∈K):
    ∃μ∈K,∀i:ι,μ.map (f i).continuous.measurable.aemeasurable=μ:=by
  classical
  let fixed (i:ι):Set (ProbabilityMeasure X):=
    {μ | μ.map (f i).continuous.measurable.aemeasurable=μ}
  let A (S:Finset ι):=K∩⋂i,⋂_:i∈S,fixed i
  have hl (S:Finset ι):IsClosed (A S):=
    hK.inter (isClosed_iInter fun i=>isClosed_iInter fun _=>
      isClosed_eq (ProbabilityMeasure.continuous_map (f i).continuous) continuous_id)
  have incl (S T:Finset ι) (hz:S⊆T):A T⊆A S:=by
    intro μ h0
    refine ⟨h0.1,mem_iInter.mpr fun i=>mem_iInter.mpr fun hi=> ?_⟩
    exact mem_iInter.mp (mem_iInter.mp h0.2 i) (hz hi)
  have hC (S:Finset ι): (A S).Nonempty:=by
    induction S using Finset.induction_on with
    | empty=>
      obtain ⟨ν,hh⟩:=hr
      exact ⟨ν,hh,mem_iInter.mpr fun i=>mem_iInter.mpr fun hi=> (Finset.notMem_empty i hi).elim⟩
    | @insert i T hi hT=>
      obtain ⟨ν,hh⟩:=hT
      have hA:ν.map (ContinuousMap.id X).continuous.measurable.aemeasurable=ν:=by
        apply Subtype.ext
        exact Measure.map_id
      have hn (n:ℕ):aF (f i) ν n∈A T:=by
        refine ⟨ht i ν hh.1 n,mem_iInter.mpr fun j=>mem_iInter.mpr fun hj=> ?_⟩
        exact eG (f j) (f i) ν (hf j i)
          (mem_iInter.mp (mem_iInter.mp hh.2 j) hj) n
      obtain ⟨μ,h0,_,hv⟩:=fB
        (ContinuousMap.id X) (f i) ν (fun _=>rfl) hA (A T) (hl T) hn
      refine ⟨μ,h0.1,mem_iInter.mpr fun j=>mem_iInter.mpr fun hj=> ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hB
      · exact hv
      · exact mem_iInter.mp (mem_iInter.mp h0.2 j) hB
  have hu:Directed (· ⊇ ·) A:=
    fun S T=> ⟨S∪T,incl S _ Finset.subset_union_left,incl T _ Finset.subset_union_right⟩
  obtain ⟨μ,h0⟩:=IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    A hu hC (fun S=> (hl S).isCompact) hl
  refine ⟨μ,(mem_iInter.mp h0 ∅).1,fun i=> ?_⟩
  exact mem_iInter.mp (mem_iInter.mp (mem_iInter.mp h0 {i}).2 i) (Finset.mem_singleton_self i)
end a1
end
section
open scoped MatrixGroups
open Matrix.SpecialLinearGroup
namespace a9
abbrev ah (p:ℕ):=Localization.Away (p:ℤ)
noncomputable def aq (p:ℕ) [hp:Fact p.Prime]:
    ah p→+*ℚ_[p]:=
  Localization.awayLift (Int.castRingHom ℚ_[p]) (p:ℤ) (by
    apply isUnit_iff_ne_zero.mpr
    simpa using (show (p:ℚ_[p])≠0 from Nat.cast_ne_zero.mpr hp.out.ne_zero))
noncomputable def ak (p:ℕ) [hp:Fact p.Prime]:
    ah p→+*ℝ:=
  Localization.awayLift (Int.castRingHom ℝ) (p:ℤ) (by
    apply isUnit_iff_ne_zero.mpr
    simpa using (show (p:ℝ)≠0 from Nat.cast_ne_zero.mpr hp.out.ne_zero))
private theorem ds (p:ℕ) [hp:Fact p.Prime] (a:ℤ) (m:ℕ):
    aq p (Localization.mk a ⟨(p:ℤ)^m,m,rfl⟩)=
      (a:ℚ_[p])* ((p:ℚ_[p])^m)⁻¹:=by
  have h0: (p:ℚ_[p])≠0:=Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hh: (Int.castRingHom ℚ_[p]) (p:ℤ)* (p:ℚ_[p])⁻¹=1:=by
    simpa only [Int.coe_castRingHom,Int.cast_natCast] using mul_inv_cancel₀ h0
  simpa only [aq,Int.coe_castRingHom,inv_pow] using
    Localization.awayLift_mk (Int.castRingHom ℚ_[p]) (p:ℤ) a ((p:ℚ_[p])⁻¹) hh m
private theorem dx (p:ℕ) [Fact p.Prime] (a:ℤ):
    aq p (algebraMap ℤ (ah p) a)=(a:ℚ_[p]):=by
  unfold aq
  rw [IsLocalization.Away.lift_eq,Int.coe_castRingHom]
private theorem fu (p:ℕ) [Fact p.Prime] (a:ℤ):
    ak p (algebraMap ℤ (ah p) a)=(a:ℝ):=by
  unfold ak
  rw [IsLocalization.Away.lift_eq,Int.coe_castRingHom]
theorem eZ (p:ℕ) [hp:Fact p.Prime] (z:ah p):
    ‖aq p z‖ ≤1↔∃a:ℤ,algebraMap ℤ (ah p) a=z:=by
  constructor
  · intro hz
    obtain ⟨a,y,rfl⟩:=
      IsLocalization.exists_mk'_eq (S:=ah p) (Submonoid.powers (p:ℤ)) z
    rcases y with ⟨y,m,hm⟩
    subst y
    have h0: (p:ℚ_[p])^m≠0:=
      pow_ne_zero m (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    rw [←Localization.mk_eq_mk'_apply,ds,norm_mul,norm_inv,
      mul_inv_le_iff₀ (norm_pos_iff.mpr h0),one_mul,norm_pow,Padic.norm_p,
      inv_pow,←zpow_natCast,←zpow_neg] at hz
    obtain ⟨b,hb⟩:=(Padic.norm_int_le_pow_iff_dvd a m).mp hz
    refine ⟨b,(IsLocalization.mk'_eq_iff_eq_mul.mpr ?_).symm⟩
    rw [hb,map_mul,mul_comm]
  · rintro ⟨a,rfl⟩
    rw [dx]
    exact Padic.norm_int_le_one a
theorem jS (p:ℕ) [Fact p.Prime]
    (γ:SL(2,ah p)):
    (∀i j, ‖(map (aq p) γ) i j‖ ≤1)↔
      ∃g:SL(2,ℤ),map (algebraMap ℤ (ah p)) g=γ:=by
  classical
  let e:=algebraMap ℤ (ah p)
  constructor
  · intro hl
    have h0 (i j:Fin 2):∃a:ℤ,e a=γ i j:=
      (eZ p (γ i j)).1 (hl i j)
    choose a ha using h0
    let A:Matrix (Fin 2) (Fin 2) ℤ:=a
    have hA:e.mapMatrix A=γ.val:=by ext i j;exact ha i j
    have he:Function.Injective e:=by
      intro a b h
      apply Int.cast_injective (α:=ℝ)
      simpa only [e,fu] using congrArg (ak p) h
    have hh:A.det=1:=by
      apply he
      rw [map_one,RingHom.map_det,hA]
      exact γ.prop
    exact ⟨⟨A,hh⟩,Subtype.ext hA⟩
  · rintro ⟨g,rfl⟩ i j
    change ‖aq p (e (g i j))‖ ≤1
    rw [dx]
    exact Padic.norm_int_le_one _
theorem kG (p:ℕ) [hp:Fact p.Prime]:DenseRange (aq p):=by
  intro x
  rw [Metric.mem_closure_range_iff]
  intro ε hε
  obtain ⟨m,hm⟩:=PadicInt.exists_pow_neg_lt p
    (show 0< (‖x‖ +1)⁻¹ by positivity)
  let power:ℚ_[p]:=(p:ℚ_[p])^m
  have ht: (p:ℚ_[p])≠0:=Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hh:power≠0:=pow_ne_zero m ht
  have h0:0< ‖power‖ :=norm_pos_iff.mpr hh
  have hl: ‖power‖ =(p:ℝ)^ (-(m:ℤ)):=by
    rw [show power=(p:ℚ_[p])^m from rfl,norm_pow,Padic.norm_p,
      inv_pow,zpow_neg,zpow_natCast]
  have hr: ‖x*power‖ ≤1:=by
    rw [norm_mul,hl]
    calc
      _≤ ‖x‖ * (‖x‖ +1)⁻¹:=mul_le_mul_of_nonneg_left hm.le (norm_nonneg _)
      _≤1:=(mul_inv_le_iff₀ (by positivity)).2 (by linarith)
  let y:ℤ_[p]:=⟨x*power,hr⟩
  obtain ⟨a,ha⟩:=Metric.mem_closure_range_iff.mp (PadicInt.denseRange_intCast y)
    (ε* ‖power‖) (mul_pos hε h0)
  have hu: ‖x*power- (a:ℚ_[p])‖ <ε* ‖power‖ :=by
    rw [dist_eq_norm_sub,PadicInt.norm_def,PadicInt.coe_sub,PadicInt.coe_intCast] at ha
    exact ha
  refine ⟨Localization.mk a ⟨(p:ℤ)^m,m,rfl⟩, ?_⟩
  rw [ds,dist_eq_norm]
  change ‖x- (a:ℚ_[p])*power⁻¹‖ <ε
  have hn:x- (a:ℚ_[p])*power⁻¹=
      (x*power- (a:ℚ_[p]))*power⁻¹:=by
    rw [sub_mul,mul_assoc x,mul_inv_cancel₀ hh,mul_one]
  rw [hn,norm_mul,norm_inv,mul_inv_lt_iff₀ h0]
  exact hu
private theorem kV {R S:Type*} [CommRing R] [CommRing S]
    (f:R→+*S) {i j:Fin 2} (h:i≠j) (c:R):
    map f (transvection h c)=transvection h (f c):=by
  apply Subtype.ext
  change f.mapMatrix (1+Matrix.single i j c)=1+Matrix.single i j (f c)
  rw [map_add,map_one]
  congr 1
  ext a b
  by_cases he:i=a∧j=b<;>simp [Matrix.single,he]
private theorem kl {F:Type*} [CommRing F] [TopologicalSpace F]
    [IsTopologicalRing F] {i j:Fin 2} (h:i≠j):
    Continuous (transvection h:F→SL(2,F)):=by
  refine Topology.IsInducing.subtypeVal.continuous_iff.mpr ?_
  refine continuous_matrix fun a b=> ?_
  change Continuous fun c:F=> (Matrix.transvection i j c) a b
  by_cases ha:i=a<;>by_cases hb:j=b<;>
    simp [Matrix.transvection,Matrix.single,ha,hb]<;>fun_prop
theorem eX (p:ℕ) [Fact p.Prime]:
    DenseRange (map (n:=Fin 2) (aq p)):=by
  intro g
  let f:=map (n:=Fin 2) (aq p)
  change g∈closure (Set.range f)
  apply Matrix.SL2.transvection_induction (fun g=>g∈closure (Set.range f)) _ _ g
  · intro i j h c
    apply map_mem_closure (kl h) (kG p c)
    rintro _ ⟨a,rfl⟩
    exact ⟨transvection h a,kV (aq p) h a⟩
  · intro A B hA hB
    apply map_mem_closure₂ continuous_mul hA hB
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    exact ⟨a*b,map_mul f a b⟩
private theorem kS (p:ℕ) [Fact p.Prime] (g:SL(2,ℚ_[p]))
    (hg:∀i j, ‖g i j‖ ≤1):
    ∃k:SL(2,ℤ_[p]),map PadicInt.Coe.ringHom k=g:=by
  let A:Matrix (Fin 2) (Fin 2) ℤ_[p]:=fun i j=> ⟨g i j,hg i j⟩
  have hA:PadicInt.Coe.ringHom.mapMatrix A=g.val:=by ext i j;rfl
  have h0:A.det=1:=by
    apply Subtype.coe_injective (p:=(PadicInt.subring p).carrier)
    change (PadicInt.Coe.ringHom) A.det=(PadicInt.Coe.ringHom) 1
    rw [map_one,RingHom.map_det,hA]
    exact g.prop
  exact ⟨⟨A,h0⟩,Subtype.ext hA⟩
theorem fm (p:ℕ) [Fact p.Prime] (g:SL(2,ℚ_[p])):
    ∃ (k:SL(2,ℤ_[p])) (γ:SL(2,ah p)),
      map PadicInt.Coe.ringHom k*map (aq p) γ=g:=by
  let U:Set (SL(2,ℚ_[p])):={h | ∀i j, ‖(g*h) i j‖ ≤1}
  have hU:IsOpen U:=by
    have hh:U=⋂ (i:Fin 2) (j:Fin 2),
        (fun h:SL(2,ℚ_[p])=> (g*h) i j)⁻¹' Metric.closedBall 0 1:=by
      ext h
      simp [U,Metric.mem_closedBall,dist_zero_right]
    rw [hh]
    refine isOpen_iInter_of_finite fun i=>isOpen_iInter_of_finite fun j=> ?_
    apply (IsUltrametricDist.isOpen_closedBall (0:ℚ_[p]) one_ne_zero).preimage
    exact (_root_.continuous_apply j).comp
      (Matrix.SpecialLinearGroup.continuous_apply _ (continuous_const.mul continuous_id) i)
  have h0:U.Nonempty:=by
    refine ⟨g⁻¹,fun i j=> ?_⟩
    rw [mul_inv_cancel]
    by_cases h:i=j<;>simp [h]
  obtain ⟨a,ha⟩:=(eX p).exists_mem_open hU h0
  obtain ⟨k,hk⟩:=kS p (g*map (aq p) a) ha
  refine ⟨k,a⁻¹, ?_⟩
  rw [hk,map_inv,mul_inv_cancel_right]
abbrev a0 (p:ℕ) [Fact p.Prime]:=SL(2,ℝ)×SL(2,ℚ_[p])
noncomputable def diagonal (p:ℕ) [Fact p.Prime]:SL(2,ah p)→*a0 p:=
  (map (ak p)).prod (map (aq p))
theorem la (p:ℕ) [Fact p.Prime]
    (g:a0 p):∃ (s:SL(2,ℝ)) (k:SL(2,ℤ_[p])),
    QuotientGroup.mk (s:=(diagonal p).range) (s,map PadicInt.Coe.ringHom k)=
      QuotientGroup.mk (s:=(diagonal p).range) g:=by
  obtain ⟨k,γ,h0⟩:=fm p g.2
  let s:=g.1* (map (ak p) γ)⁻¹
  refine ⟨s,k,QuotientGroup.eq.mpr ?_⟩
  refine ⟨γ, ?_⟩
  apply Prod.ext
  · change map (ak p) γ=s⁻¹*g.1
    simp [s,mul_assoc]
  · change map (aq p) γ=(map PadicInt.Coe.ringHom k)⁻¹*g.2
    rw [←h0,inv_mul_cancel_left]
theorem jY (p:ℕ) [Fact p.Prime]:CompactSpace SL(2,ℤ_[p]):=by
  let _:CompactSpace (Matrix (Fin 2) (Fin 2) ℤ_[p]):=
    inferInstanceAs (CompactSpace (Fin 2→Fin 2→ℤ_[p]))
  exact (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n:=Fin 2) (R:=ℤ_[p])).compactSpace
theorem k0 (p:ℕ) [Fact p.Prime] (C:Set SL(2,ℝ)) (hC:IsCompact C):
    IsCompact ((fun x:SL(2,ℝ)×SL(2,ℤ_[p])=>
      QuotientGroup.mk (s:=(diagonal p).range) (x.1,map PadicInt.Coe.ringHom x.2)) ''
      (C×ˢ (Set.univ:Set SL(2,ℤ_[p])))):=by
  let _:CompactSpace SL(2,ℤ_[p]):=jY p
  apply (hC.prod isCompact_univ).image
  apply QuotientGroup.continuous_mk.comp
  apply continuous_fst.prodMk
  have h0:Continuous (PadicInt.Coe.ringHom:ℤ_[p]→ℚ_[p]):=continuous_subtype_val
  exact h0.specialLinearGroup_map.comp continuous_snd
open scoped Matrix
noncomputable def aj (p:ℕ) [Fact p.Prime] (g:a0 p) (z:Fin 2→ah p):
    (Fin 2→ℝ)× (Fin 2→ℚ_[p]):=
  (g.1.val*ᵥ (ak p∘z),g.2.val*ᵥ (aq p∘z))
def bl (p:ℕ) [Fact p.Prime] (δ:ℝ) (g:a0 p):Prop:=
  ∀z:Fin 2→ah p,z≠0→
    ¬ ((∀i, ‖(aj p g z).1 i‖ <δ)∧
       (∀i, ‖(aj p g z).2 i‖ <δ))
private theorem eR (p:ℕ) [Fact p.Prime] (g:a0 p)
    (γ:SL(2,ah p)) (z:Fin 2→ah p):
    aj p (g*diagonal p γ) z=aj p g (γ.val*ᵥ z):=by
  have h0 {F:Type} [CommRing F] (e:ah p→+*F):
      (map e γ).val*ᵥ (e∘z)=e∘ (γ.val*ᵥ z):=by
    funext i
    exact (RingHom.map_mulVec e γ.val z i).symm
  apply Prod.ext
  · change (g.1*map (ak p) γ).val*ᵥ (ak p∘z)=_
    rw [show (g.1*map (ak p) γ).val=g.1.val* (map (ak p) γ).val from rfl,
      ←Matrix.mulVec_mulVec,h0]
    rfl
  · change (g.2*map (aq p) γ).val*ᵥ (aq p∘z)=_
    rw [show (g.2*map (aq p) γ).val=g.2.val* (map (aq p) γ).val from rfl,
      ←Matrix.mulVec_mulVec,h0]
    rfl
theorem ea (p:ℕ) [Fact p.Prime] (δ:ℝ) (g:a0 p)
    (γ:SL(2,ah p)):
    bl p δ (g*diagonal p γ)↔bl p δ g:=by
  have hinv (A:SL(2,ah p)) (z:Fin 2→ah p):
      A⁻¹.val*ᵥ (A.val*ᵥ z)=z:=by
    rw [Matrix.mulVec_mulVec,←show (A⁻¹*A).val=A⁻¹.val*A.val from rfl,
      inv_mul_cancel]
    exact Matrix.one_mulVec z
  have hh:Function.Surjective (fun z=>γ.val*ᵥ z):=by
    intro z
    exact ⟨γ⁻¹.val*ᵥ z,by simpa only [inv_inv] using hinv γ⁻¹ z⟩
  constructor
  · intro h z hz h0
    obtain ⟨w,rfl⟩:=hh z
    have hw:w≠0:=by
      rintro rfl
      exact hz (Matrix.mulVec_zero _)
    apply h w hw
    rwa [eR]
  · intro h z hz h0
    have hl:γ.val*ᵥ z≠0:=by
      intro hn
      apply hz
      simpa only [hn,Matrix.mulVec_zero] using (hinv γ z).symm
    apply h _ hl
    rwa [eR] at h0
def cL (δ:ℝ) (g:SL(2,ℝ)):Prop:=
  ∀z:Fin 2→ℤ,z≠0→¬∀i, ‖(g.val*ᵥ fun j=> (z j:ℝ)) i‖ <δ
theorem iz (p:ℕ) [hp:Fact p.Prime] (δ:ℝ) (m:ℕ)
    (hm: ‖(p:ℚ_[p])^m‖ <δ) (g:SL(2,ℝ)) (k:SL(2,ℤ_[p]))
    (h:bl p δ (g,map PadicInt.Coe.ringHom k)):
    cL (δ/ (p:ℝ)^m) g:=by
  intro z hz hn
  let w:Fin 2→ah p:=
    fun i=>algebraMap ℤ (ah p) ((p:ℤ)^m*z i)
  have hwℝ:ak p∘w=(p:ℝ)^m• (fun i=> (z i:ℝ)):=by
    funext i
    simp [w,smul_eq_mul]
  have hwℚ:aq p∘w=(p:ℚ_[p])^m• (fun i=> (z i:ℚ_[p])):=by
    funext i
    simp [w,smul_eq_mul]
  have hl: (0:ℝ)<p:=by exact_mod_cast hp.out.pos
  have h0:=pow_pos hl m
  have ht:w≠0:=by
    intro hw
    apply hz
    funext i
    have hi:=congrFun hwℝ i
    rw [hw] at hi
    simp only [Function.comp_apply,Pi.zero_apply,map_zero,Pi.smul_apply,smul_eq_mul] at hi
    have hu: (z i:ℝ)=0:=(mul_eq_zero.mp hi.symm).resolve_left h0.ne'
    exact_mod_cast hu
  apply h w ht
  constructor
  · intro i
    change ‖(g.val*ᵥ (ak p∘w)) i‖ <δ
    rw [hwℝ,Matrix.mulVec_smul,Pi.smul_apply,norm_smul,Real.norm_of_nonneg h0.le]
    rw [mul_comm]
    exact (lt_div_iff₀ h0).mp (hn i)
  · intro i
    let e:ℤ_[p]→+*ℚ_[p]:=PadicInt.Coe.ringHom
    let hh:Fin 2→ℤ_[p]:=fun j=>z j
    have hr: ((map e k).val*ᵥ (fun j=> (z j:ℚ_[p]))) i=e ((k.val*ᵥ hh) i):=
      (RingHom.map_mulVec e k.val hh i).symm
    have hbound: ‖((map e k).val*ᵥ (fun j=> (z j:ℚ_[p]))) i‖ ≤1:=
      hr▸PadicInt.norm_le_one _
    change ‖((map e k).val*ᵥ (aq p∘w)) i‖ <δ
    rw [hwℚ,Matrix.mulVec_smul,Pi.smul_apply,norm_smul]
    exact ((mul_le_mul_of_nonneg_left hbound (norm_nonneg _)).trans_eq (mul_one _)).trans_lt hm
def eO:Prop:=
  ∀δ:ℝ,0<δ→∃C:Set SL(2,ℝ),IsCompact C∧
    ∀g:SL(2,ℝ),cL δ g→
      ∃γ:SL(2,ℤ),g*map (Int.castRingHom ℝ) γ∈C
theorem iA (hz:eO)
    (p:ℕ) [hp:Fact p.Prime] (δ:ℝ) (hn:0<δ):
    ∃K:Set (a0 p⧸ (diagonal p).range),IsCompact K∧
      ∀g:a0 p,bl p δ g→QuotientGroup.mk g∈K:=by
  obtain ⟨m,hm⟩:=PadicInt.exists_pow_neg_lt p hn
  have ht: ‖(p:ℚ_[p])^m‖ <δ:=by
    rwa [norm_pow,Padic.norm_p,inv_pow,←zpow_natCast,←zpow_neg]
  have hu: (0:ℝ)<p:=by exact_mod_cast hp.out.pos
  obtain ⟨C,hC,hc⟩:=hz (δ/ (p:ℝ)^m) (div_pos hn (pow_pos hu m))
  let hr:=fun x:SL(2,ℝ)×SL(2,ℤ_[p])=>
    QuotientGroup.mk (s:=(diagonal p).range) (x.1,map PadicInt.Coe.ringHom x.2)
  refine ⟨hr '' (C×ˢ Set.univ),k0 p C hC, ?_⟩
  intro g hg
  obtain ⟨k,γ,hF⟩:=fm p g.2
  let s:=g.1* (map (ak p) γ)⁻¹
  let base:a0 p:=(s,map PadicInt.Coe.ringHom k)
  have hh:base*diagonal p γ=g:=by
    apply Prod.ext
    · change s*map (ak p) γ=g.1
      exact inv_mul_cancel_right _ _
    · exact hF
  have hA:bl p δ base:=
    (ea p δ base γ).1 (hh▸hg)
  obtain ⟨η,hη⟩:=hc s (iz p δ m ht s k hA)
  let s':=s*map (Int.castRingHom ℝ) η
  let k':=k*map (Int.castRingHom ℤ_[p]) η
  let h0:=map (algebraMap ℤ (ah p)) η
  have hB:map (ak p) h0=map (Int.castRingHom ℝ) η:=by
    ext i j
    exact fu p (η i j)
  have hv:map (aq p) h0=map PadicInt.Coe.ringHom (map (Int.castRingHom ℤ_[p]) η):=by
    ext i j
    exact dx p (η i j)
  have hE: ((s',map PadicInt.Coe.ringHom k'):a0 p)=base*diagonal p h0:=by
    apply Prod.ext
    · change s*map (Int.castRingHom ℝ) η=s*map (ak p) h0
      rw [hB]
    · change map PadicInt.Coe.ringHom k'=map PadicInt.Coe.ringHom k*map (aq p) h0
      rw [hv,←map_mul]
  have hl (ζ:SL(2,ah p)):
      QuotientGroup.mk (s:=(diagonal p).range) base=QuotientGroup.mk (base*diagonal p ζ):=by
    exact QuotientGroup.eq.mpr ⟨ζ,(inv_mul_cancel_left _ _).symm⟩
  refine ⟨(s',k'),⟨hη,Set.mem_univ _⟩, ?_⟩
  change QuotientGroup.mk ((s',map PadicInt.Coe.ringHom k'):a0 p)=QuotientGroup.mk g
  rw [hE,←hh,←hl h0,←hl γ]
private theorem k4 (δ:ℝ) (g:SL(2,ℝ)) (γ:SL(2,ℤ))
    (hg:cL δ g):cL δ (g*map (Int.castRingHom ℝ) γ):=by
  intro z hz h0
  let w:=γ.val*ᵥ z
  have hw:w≠0:=by
    intro hw
    apply hz
    have h:=congrArg (fun v=>γ⁻¹.val*ᵥ v) hw
    dsimp only [w] at h
    rw [Matrix.mulVec_mulVec,←show (γ⁻¹*γ).val=γ⁻¹.val*γ.val from rfl,inv_mul_cancel,
      coe_one,Matrix.one_mulVec,Matrix.mulVec_zero] at h
    exact h
  apply hg w hw
  intro i
  have hh: (fun j=> (w j:ℝ))=(map (Int.castRingHom ℝ) γ).val*ᵥ (fun j=> (z j:ℝ)):=by
    funext j
    exact RingHom.map_mulVec (Int.castRingHom ℝ) γ.val z j
  rw [hh,Matrix.mulVec_mulVec]
  exact h0 i
private theorem fi (g:SL(2,ℝ)):
    let a:=g 0 0
    let b:=g 0 1
    let c:=g 1 0
    let d:=g 1 1
    let u:=g⁻¹•UpperHalfPlane.I
    u.im=1/ (a^2+c^2)∧u.re=-(a*b+c*d)/ (a^2+c^2):=by
  have hg:g 0 0*g 1 1-g 0 1*g 1 0=1:=by
    simpa only [Matrix.det_fin_two] using g.prop
  have hInv:g⁻¹.val= !![g 1 1,-(g 0 1);-(g 1 0),g 0 0]:=by
    change Matrix.adjugate g.val=_
    rw [g.val.eta_fin_two,Matrix.adjugate_fin_two]
  have hu: ((g⁻¹•UpperHalfPlane.I:UpperHalfPlane):ℂ)=
      ((g 1 1:ℂ)*Complex.I- (g 0 1:ℂ))/
        (-(g 1 0:ℂ)*Complex.I+ (g 0 0:ℂ)):=by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    change ((g⁻¹.val 0 0:ℂ)*Complex.I+ (g⁻¹.val 0 1:ℂ))/
        ((g⁻¹.val 1 0:ℂ)*Complex.I+ (g⁻¹.val 1 1:ℂ))=_
    rw [hInv]
    simp [sub_eq_add_neg]
  have h0:=congrArg Complex.im hu
  have hh:=congrArg Complex.re hu
  simp only [Complex.div_im,Complex.div_re,Complex.sub_re,Complex.sub_im,Complex.add_re,
    Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,Complex.normSq_apply,
    mul_zero,mul_one,zero_add,add_zero,sub_zero,zero_sub,neg_zero] at h0 hh
  dsimp only
  constructor
  · change ((g⁻¹•UpperHalfPlane.I:UpperHalfPlane):ℂ).im=_
    rw [h0,←sub_div]
    congr 1<;>nlinarith
  · change ((g⁻¹•UpperHalfPlane.I:UpperHalfPlane):ℂ).re=_
    rw [hh]
    ring
theorem jM:eO:=by
  intro δ h0
  let B:ℝ:=3+2/δ^2
  let D:Set (Matrix (Fin 2) (Fin 2) ℝ):=(Set.Icc (-B) B).matrix
  have hD:IsCompact D:=isCompact_Icc.matrix
  let C:=(fun g:SL(2,ℝ)=>g.val)⁻¹' D
  refine ⟨C,(Matrix.SpecialLinearGroup.isClosedEmbedding_val (n:=Fin 2) (R:=ℝ)).isCompact_preimage hD, ?_⟩
  intro g hz
  obtain ⟨η,hη⟩:=ModularGroup.exists_smul_mem_fd (g⁻¹•UpperHalfPlane.I)
  let e:=map (Int.castRingHom ℝ) (n:=Fin 2)
  let s:=g*e η⁻¹
  let u:=s⁻¹•UpperHalfPlane.I
  have hu:u∈ModularGroup.fd:=by
    change (g*e η⁻¹)⁻¹•UpperHalfPlane.I∈ModularGroup.fd
    rw [mul_inv_rev,map_inv,inv_inv,mul_smul]
    have hC (z:UpperHalfPlane):e η•z=η•z:=by
      apply UpperHalfPlane.coe_injective
      rw [UpperHalfPlane.coe_specialLinearGroup_apply (e η),UpperHalfPlane.coe_specialLinearGroup_apply η]
      simp [e]
    rw [hC]
    exact hη
  let a:=s 0 0
  let b:=s 0 1
  let c:=s 1 0
  let d:=s 1 1
  let S:=a^2+c^2
  let T:=b^2+d^2
  let Q:=a*b+c*d
  have hE:a*d-b*c=1:=by
    simpa only [a,b,c,d,Matrix.det_fin_two] using s.prop
  have hJ:u.im=1/S:=(fi s).1
  have hN:u.re=-Q/S:=(fi s).2
  have hl:δ^2≤S:=by
    by_contra! hsmall
    have hF: |a| <δ:=by
      have hK: |a| ^2<δ^2:=by
        rw [sq_abs]
        exact (le_add_of_nonneg_right (sq_nonneg c)).trans_lt hsmall
      exact (pow_lt_pow_iff_left₀ (abs_nonneg _) h0.le (by norm_num : (2:ℕ)≠0)).mp hK
    have hH: |c| <δ:=by
      have hM: |c| ^2<δ^2:=by
        rw [sq_abs]
        exact (le_add_of_nonneg_left (sq_nonneg a)).trans_lt hsmall
      exact (pow_lt_pow_iff_left₀ (abs_nonneg _) h0.le (by norm_num : (2:ℕ)≠0)).mp hM
    let w:Fin 2→ℤ:=Pi.single 0 1
    have hw:w≠0:=by
      intro hw
      have h:=congrFun hw 0
      simp [w] at h
    apply k4 δ g η⁻¹ hz w hw
    intro i
    have hB: (fun j=> (w j:ℝ))=Pi.single (0:Fin 2) 1:=by
      funext j
      fin_cases j<;>simp [w]
    change ‖(s.val*ᵥ (fun j=> (w j:ℝ))) i‖ <δ
    rw [hB,Matrix.mulVec_single_one,Real.norm_eq_abs]
    fin_cases i
    · exact hF
    · exact hH
  have hh:0<S:=(pow_pos h0 2).trans_le hl
  have hA: (1/2:ℝ)≤u.im:=by
    have hS:=ModularGroup.three_le_four_mul_im_sq_of_mem_fd hu
    nlinarith [u.im_pos]
  rw [hJ,le_div_iff₀ hh] at hA
  have hr:S≤2:=by linarith
  have hQ: |Q| ≤1:=by
    have h:=hu.2
    rw [hN,abs_div,abs_neg,abs_of_pos hh,div_le_iff₀ hh] at h
    linarith
  have hO:Q^2≤1:=by
    rw [←sq_abs]
    have h:=pow_le_pow_left₀ (abs_nonneg Q) hQ 2
    simpa using h
  have heq:S*T=Q^2+1:=by
    calc
      S*T=Q^2+ (a*d-b*c)^2:=by dsimp only [S,T,Q];ring
      _=Q^2+1:=by rw [hE,one_pow]
  have ht:0≤T:=add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hT:T≤2/δ^2:=by
    apply (le_div_iff₀ (pow_pos h0 2)).mpr
    calc
      T*δ^2≤S*T:=by simpa only [mul_comm T] using mul_le_mul_of_nonneg_right hl ht
      _=Q^2+1:=heq
      _≤2:=by linarith
  have hv (x:ℝ) (hx:x^2≤2+2/δ^2):x∈Set.Icc (-B) B:=by
    apply abs_le.mp
    have hR: |x| ≤x^2+1:=by nlinarith [sq_nonneg (|x| -1),sq_abs x]
    dsimp only [B]
    linarith
  have hn: (0:ℝ)≤2/δ^2:=by positivity
  refine ⟨η⁻¹, ?_⟩
  change s.val∈D
  intro i j
  apply hv
  fin_cases i<;>fin_cases j
  · change a^2≤_
    exact ((le_add_of_nonneg_right (sq_nonneg c)).trans hr).trans (le_add_of_nonneg_right hn)
  · change b^2≤_
    exact ((le_add_of_nonneg_right (sq_nonneg d)).trans hT).trans (le_add_of_nonneg_left (by norm_num))
  · change c^2≤_
    exact ((le_add_of_nonneg_left (sq_nonneg a)).trans hr).trans (le_add_of_nonneg_right hn)
  · change d^2≤_
    exact ((le_add_of_nonneg_left (sq_nonneg b)).trans hT).trans (le_add_of_nonneg_left (by norm_num))
theorem kE (p:ℕ) [Fact p.Prime] (δ:ℝ) (h0:0<δ):
    ∃K:Set (a0 p⧸ (diagonal p).range),IsCompact K∧
      ∀g:a0 p,bl p δ g→QuotientGroup.mk g∈K:=
  iA jM p δ h0
private theorem kZ (p:ℕ) [hp:Fact p.Prime] (a:ℤ) (m:ℕ):
    ak p (Localization.mk a ⟨(p:ℤ)^m,m,rfl⟩)=
      (a:ℝ)* ((p:ℝ)^m)⁻¹:=by
  have h0: (p:ℝ)≠0:=Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hh: (Int.castRingHom ℝ) (p:ℤ)* (p:ℝ)⁻¹=1:=by
    simpa only [Int.coe_castRingHom,Int.cast_natCast] using mul_inv_cancel₀ h0
  simpa only [ak,Int.coe_castRingHom,inv_pow] using
    Localization.awayLift_mk (Int.castRingHom ℝ) (p:ℤ) a ((p:ℝ)⁻¹) hh m
def bS (p:ℕ) (x:ℚ):Prop:=
  ∃ (a:ℤ) (d:ℕ),x=(a:ℚ)/ (p:ℚ)^d
private theorem f3 (p:ℕ) [hp:Fact p.Prime] (z:ah p):
    ∃q:ℚ,bS p q∧ (q:ℝ)=ak p z∧
      (q:ℚ_[p])=aq p z∧ (q=0→z=0):=by
  obtain ⟨a,y,rfl⟩:=
    IsLocalization.exists_mk'_eq (S:=ah p) (Submonoid.powers (p:ℤ)) z
  rcases y with ⟨y,m,hm⟩
  subst y
  refine ⟨(a:ℚ)/ (p:ℚ)^m,⟨a,m,rfl⟩, ?_, ?_, ?_⟩
  · rw [←Localization.mk_eq_mk'_apply,kZ]
    push_cast
    rfl
  · rw [←Localization.mk_eq_mk'_apply,ds]
    push_cast
    rfl
  · intro h
    have h0: (p:ℚ)≠0:=Nat.cast_ne_zero.mpr hp.out.ne_zero
    have ha: (a:ℚ)=0:=(div_eq_zero_iff.mp h).resolve_right (pow_ne_zero _ h0)
    have hh:a=0:=by exact_mod_cast ha
    subst a
    simp
def bQ (p:ℕ) (δ ξ:ℝ):Prop:=
  ∃ (m:ℕ) (q b:ℚ) (r:ℝ),(q≠0∨b≠0)∧
    bS p q∧bS p b∧1≤r∧
    |(q:ℝ)| / (r* (p:ℝ)^ (2*m))<δ∧
    r* |(q:ℝ)*ξ- (b:ℝ)| <δ∧
    (p:ℝ)^ (2*m)* (padicNorm p q:ℝ)<δ∧
    (padicNorm p b:ℝ)<δ
noncomputable def aY (p:ℕ) [hp:Fact p.Prime] (ξ:ℝ) (m:ℕ)
    (r:ℝ) (hr:1≤r):a0 p:=by
  have ht:r≠0:=(zero_lt_one.trans_le hr).ne'
  have hpℝ: (p:ℝ)≠0:=Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hpℚ: (p:ℚ_[p])≠0:=Nat.cast_ne_zero.mpr hp.out.ne_zero
  let hh:ℝ:=r* (p:ℝ)^m
  have hn:hh≠0:=mul_ne_zero ht (pow_ne_zero _ hpℝ)
  let h0:ℚ_[p]:=(p:ℚ_[p])^m
  have hl:h0≠0:=pow_ne_zero _ hpℚ
  let u:SL(2,ℝ):=transvection (i:=(1:Fin 2)) (j:=0) one_ne_zero ξ
  exact (diag2 hh⁻¹ (inv_ne_zero hn)*u,diag2 h0⁻¹ (inv_ne_zero hl))
private theorem jj (p:ℕ) [hp:Fact p.Prime] (δ ξ:ℝ) (m:ℕ)
    (r:ℝ) (hr:1≤r) (z:Fin 2→ah p) (hz:z≠0)
    (hn:∀i, ‖(aj p (aY p ξ m r hr) z).1 i‖ <δ)
    (hl:∀i, ‖(aj p (aY p ξ m r hr) z).2 i‖ <δ):
    bQ p δ ξ:=by
  let w:ah p:=(p:ah p)^m
  obtain ⟨q,hM,hqℝ,hqℚp,hH⟩:=f3 p (w*z 0)
  obtain ⟨b,hJ,hbℝ,hbℚp,hF⟩:=f3 p (-(w*z 1))
  simp only [w,map_mul,map_neg,map_pow,map_natCast] at hqℝ hqℚp hbℝ hbℚp
  have ht:IsUnit w:=by
    have hN:IsUnit (p:ah p):=by
      simpa using IsLocalization.Away.algebraMap_isUnit (S:=ah p) (p:ℤ)
    exact IsUnit.pow m hN
  have hC:q≠0∨b≠0:=by
    by_contra! h
    obtain ⟨hq,hb⟩:=h
    have hO:z 0=0:=ht.mul_left_cancel (by rw [hH hq,mul_zero])
    have hQ:z 1=0:=ht.mul_left_cancel (by
      rw [mul_zero]
      exact neg_eq_zero.mp (hF hb))
    apply hz
    funext i
    fin_cases i
    · exact hO
    · exact hQ
  have hh:0<r:=zero_lt_one.trans_le hr
  have hK: (0:ℝ)<p:=by exact_mod_cast hp.out.pos
  have h0: (0:ℝ)< (p:ℝ)^m:=pow_pos hK _
  have hu: (p:ℚ_[p])^m≠0:=pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hB: (aj p (aY p ξ m r hr) z).1 0=
      (r* (p:ℝ)^m)⁻¹*ak p (z 0):=by
    dsimp only [aj,aY]
    rw [coe_mul,←Matrix.mulVec_mulVec,diag2_coe']
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,transvection_coe,Matrix.single]
  have hE: (aj p (aY p ξ m r hr) z).1 1=
      (r* (p:ℝ)^m)* (ξ*ak p (z 0)+ak p (z 1)):=by
    dsimp only [aj,aY]
    rw [coe_mul,←Matrix.mulVec_mulVec,diag2_coe']
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,transvection_coe,Matrix.single]
  have hv: (aj p (aY p ξ m r hr) z).2 0=
      ((p:ℚ_[p])^m)⁻¹*aq p (z 0):=by
    dsimp only [aj,aY]
    rw [diag2_coe']
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  have hA: (aj p (aY p ξ m r hr) z).2 1=
      (p:ℚ_[p])^m*aq p (z 1):=by
    dsimp only [aj,aY]
    rw [diag2_coe']
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  refine ⟨m,q,b,r,hC,hM,hJ,hr, ?_, ?_, ?_, ?_⟩
  · have h:=hn 0
    rw [hB,Real.norm_eq_abs,abs_mul,abs_inv,abs_of_pos (mul_pos hh h0)] at h
    rw [hqℝ,abs_mul,abs_of_pos h0,mul_comm 2 m,pow_mul]
    convert h using 1
    field_simp [hh.ne',h0.ne']
  · have h:=hn 1
    rw [hE] at h
    have heq:r* (p:ℝ)^m* (ξ*ak p (z 0)+ak p (z 1))=
        r* ((q:ℝ)*ξ- (b:ℝ)):=by rw [hqℝ,hbℝ];ring
    rwa [heq,Real.norm_eq_abs,abs_mul,abs_of_pos hh] at h
  · have h:=hl 0
    rw [hv] at h
    have heq: ((p:ℚ_[p])^m)⁻¹*aq p (z 0)=
        (q:ℚ_[p])* (((p:ℚ_[p])^m)⁻¹)^2:=by
      rw [hqℚp]
      field_simp [hu]
    rw [heq,norm_mul,norm_pow,norm_inv,norm_pow,Padic.eq_padicNorm,Padic.norm_p,
      ←inv_pow,inv_inv,←pow_mul,mul_comm m 2,mul_comm] at h
    exact h
  · have h:=hl 1
    rw [hA] at h
    have heq: (p:ℚ_[p])^m*aq p (z 1)=-(b:ℚ_[p]):=by rw [hbℚp,neg_neg]
    rwa [heq,norm_neg,Padic.eq_padicNorm] at h
theorem kL (p:ℕ) [Fact p.Prime] (δ:ℝ) (hn:0<δ):
    ∃K:Set (a0 p⧸ (diagonal p).range),IsCompact K∧
      ∀ξ∈Set.Icc (0:ℝ) 1,¬bQ p δ ξ→
        ∀ (m:ℕ) (r:ℝ) (hr:1≤r),QuotientGroup.mk (aY p ξ m r hr)∈K:=by
  obtain ⟨K,hK,h0⟩:=kE p δ hn
  refine ⟨K,hK,fun ξ _ ht m r hr=>h0 _ ?_⟩
  rintro z hz ⟨hl,hh⟩
  exact ht (jj p δ ξ m r hr z hz hl hh)
end a9
end
section
open scoped MatrixGroups Topology MeasureTheory NNReal ENNReal BigOperators
open Matrix.SpecialLinearGroup Set Filter Topology
namespace av
open a9
private theorem dt {F:Type*} [CommRing F] [TopologicalSpace F]
    (i j:Fin 2):Continuous (fun g:SL(2,F)=>g i j):=
  (_root_.continuous_apply j).comp (Matrix.SpecialLinearGroup.continuous_apply _ continuous_id i)
theorem ck (p:ℕ) [Fact p.Prime]:
    ∃V:Set (a0 p),IsOpen V∧1∈V∧
      ∀g∈V,g∈ (diagonal p).range→ g=1:=by
  let R:Set SL(2,ℝ):={g | ∀i j,g i j∈Ioo ((1:SL(2,ℝ)) i j-1) ((1:SL(2,ℝ)) i j+1)}
  let P:Set SL(2,ℚ_[p]):={g | ∀i j, ‖g i j‖ ≤1}
  have hR:IsOpen R:=by
    have h0:R=⋂ (i:Fin 2) (j:Fin 2),
        (fun g:SL(2,ℝ)=>g i j)⁻¹' Ioo ((1:SL(2,ℝ)) i j-1) ((1:SL(2,ℝ)) i j+1):=by
      ext g
      simp [R]
    rw [h0]
    exact isOpen_iInter_of_finite fun i=>isOpen_iInter_of_finite fun j=>
      isOpen_Ioo.preimage (dt i j)
  have hP:IsOpen P:=by
    have h0:P=⋂ (i:Fin 2) (j:Fin 2),
        (fun g:SL(2,ℚ_[p])=>g i j)⁻¹' Metric.closedBall 0 1:=by
      ext g
      simp [P,Metric.mem_closedBall,dist_zero_right]
    rw [h0]
    exact isOpen_iInter_of_finite fun i=>isOpen_iInter_of_finite fun j=>
      (IsUltrametricDist.isOpen_closedBall (0:ℚ_[p]) one_ne_zero).preimage (dt i j)
  refine ⟨R×ˢ P,hR.prod hP, ?_, ?_⟩
  · constructor
    · intro i j
      change (1:SL(2,ℝ)) i j∈Ioo ((1:SL(2,ℝ)) i j-1) ((1:SL(2,ℝ)) i j+1)
      constructor <;>linarith
    · intro i j
      by_cases h:i=j<;>simp [h]
  · rintro _ hg ⟨γ,rfl⟩
    obtain ⟨η,rfl⟩:=(jS p γ).1 hg.2
    have hh: (diagonal p (map (algebraMap ℤ (ah p)) η)).1=map (Int.castRingHom ℝ) η:=by
      ext i j
      change ak p (algebraMap ℤ (ah p) (η i j))=_
      unfold ak
      rw [IsLocalization.Away.lift_eq]
      rfl
    have hη:η=1:=by
      ext i j
      have h:=hg.1 i j
      change (diagonal p (map (algebraMap ℤ (ah p)) η)).1 i j∈_ at h
      rw [hh] at h
      have hi: ((1:SL(2,ℤ)) i j:ℝ)=(1:SL(2,ℝ)) i j:=by
        change (map (Int.castRingHom ℝ) (1:SL(2,ℤ))) i j=_
        rw [map_one]
      change ((η i j:ℤ):ℝ)∈Ioo ((1:SL(2,ℝ)) i j-1) ((1:SL(2,ℝ)) i j+1) at h
      have h': (((1:SL(2,ℤ)) i j:ℝ)-1< (η i j:ℝ))∧
          ((η i j:ℝ)< ((1:SL(2,ℤ)) i j:ℝ)+1):=by
        simpa only [hi,Set.mem_Ioo] using h
      have hn: (1:SL(2,ℤ)) i j-1<η i j:=by exact_mod_cast h'.1
      have hl:η i j< (1:SL(2,ℤ)) i j+1:=by exact_mod_cast h'.2
      omega
    rw [hη,map_one,map_one]
theorem cM (p:ℕ) [Fact p.Prime]:DiscreteTopology ((diagonal p).range):=by
  obtain ⟨V,hV,h0,h⟩:=ck p
  apply discreteTopology_of_isOpen_singleton_one
  have heq: (fun x: (diagonal p).range=> (x:a0 p))⁻¹' V={1}:=by
    ext a
    constructor
    · intro ha
      exact Set.mem_singleton_iff.mpr (Subtype.ext (h a ha a.property))
    · rintro ha
      rw [Set.mem_singleton_iff.mp ha]
      exact h0
  exact heq▸hV.preimage continuous_subtype_val
theorem d9 {G:Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (Γ:Subgroup G) {K:Set (G⧸Γ)} (hK:IsCompact K)
    {U:Set G} (hU:IsOpen U) (hE:1∈U) (hQ:∀a∈U,a∈Γ→a=1):
    ∃V:Set G,V∈𝓝 (1:G)∧
      ∀x∈K,∀v∈V,v•x=x→v=1:=by
  classical
  let q:G→G⧸Γ:=QuotientGroup.mk
  have hh (a:G):∃O V:Set G,IsOpen O∧a∈O∧V∈𝓝 (1:G)∧
      ∀b∈O,∀v∈V,b⁻¹* (v*b)∈U:=by
    have hc:Continuous (fun w:G×G=>w.1⁻¹* (w.2*w.1)):=
      continuous_fst.inv.mul (continuous_snd.mul continuous_fst)
    have ha: (fun w:G×G=>w.1⁻¹* (w.2*w.1)) (a,1)∈U:=by simpa using hE
    have hH:=hc.continuousAt.preimage_mem_nhds (hU.mem_nhds ha)
    obtain ⟨O,hO,V,hV,hJ⟩:=mem_nhds_prod_iff.mp hH
    obtain ⟨O',hr,hl,hF⟩:=mem_nhds_iff.mp hO
    refine ⟨O',V,hl,hF,hV, ?_⟩
    intro b hb v hv
    have hz: (b,v)∈O×ˢ V:=⟨hr hb,hv⟩
    exact hJ hz
  choose O V hu hC hV hB using hh
  let Q:G→Set (G⧸Γ):=fun a=>q '' O a
  have ht (a:G):IsOpen (Q a):=QuotientGroup.isOpenMap_coe _ (hu a)
  have hn:K⊆⋃a,Q a:=by
    intro x _
    obtain ⟨a,rfl⟩:=QuotientGroup.mk_surjective x
    exact mem_iUnion.mpr ⟨a,a,hC a,rfl⟩
  obtain ⟨s,hs⟩:=hK.elim_finite_subcover Q ht hn
  refine ⟨⋂a∈s,V a, ?_, ?_⟩
  · exact (Filter.biInter_finset_mem s).mpr (fun a _=>hV a)
  · intro x hx v hv h0
    obtain ⟨a,ha,b,hb,rfl⟩:=mem_iUnion₂.mp (hs hx)
    have hN:v∈V a:=mem_iInter₂.mp hv a ha
    change q (v*b)=q b at h0
    have hA:b⁻¹* (v*b)∈Γ:=QuotientGroup.eq.mp h0.symm
    have hM:=hQ _ (hB a b hb v hN) hA
    calc
      v=b* (b⁻¹* (v*b))*b⁻¹:=by group
      _=1:=by rw [hM,mul_one,mul_inv_cancel]
theorem ey {G:Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (Γ:Subgroup G) {V:Set G} (hV:IsOpen V):
    IsOpen {z: (G⧸Γ)× (G⧸Γ) | ∃v∈V,v•z.1=z.2}:=by
  let q:G→G⧸Γ:=QuotientGroup.mk
  let A:Set (G×G):=(fun z:G×G=>z.2*z.1⁻¹)⁻¹' V
  have hA:IsOpen A:=hV.preimage (continuous_snd.mul continuous_fst.inv)
  have h0:IsOpenMap (Prod.map q q):=
    QuotientGroup.isOpenMap_coe.prodMap QuotientGroup.isOpenMap_coe
  have heq:Prod.map q q '' A={z: (G⧸Γ)× (G⧸Γ) | ∃v∈V,v•z.1=z.2}:=by
    ext z
    constructor
    · rintro ⟨⟨a,b⟩,hab,rfl⟩
      refine ⟨b*a⁻¹,hab, ?_⟩
      change q ((b*a⁻¹)*a)=q b
      rw [inv_mul_cancel_right]
    · rintro ⟨v,hv,hh⟩
      obtain ⟨a,ha⟩:=QuotientGroup.mk_surjective z.1
      refine ⟨(a,v*a), ?_,Prod.ext ha ?_⟩
      · change (v*a)*a⁻¹∈V
        rwa [mul_inv_cancel_right]
      · change v•q a=z.2
        rw [show q a=z.1 from ha]
        exact hh
  exact heq▸h0 _ hA
noncomputable def aE (p:ℕ) [Fact p.Prime] (s:ℝ):a0 p:=
  (transvection (i:=(1:Fin 2)) (j:=0) one_ne_zero s,1)
private theorem kI (p:ℕ) [Fact p.Prime]:aE p 0=1:=by
  simp [aE]
private theorem kD (p:ℕ) [Fact p.Prime] (s:ℝ):
    (aE p s).1 1 0=s:=by
  simp [aE,transvection_coe,Matrix.single]
private theorem kN (p:ℕ) [Fact p.Prime] (a b:ℝ):
    aE p (a+b)=aE p a*aE p b:=by
  apply Prod.ext
  · exact transvection_add one_ne_zero a b
  · exact (mul_one 1).symm
private theorem jZ (p:ℕ) [Fact p.Prime]:
    Continuous (aE p):=by
  apply Continuous.prodMk _ continuous_const
  refine Topology.IsInducing.subtypeVal.continuous_iff.mpr ?_
  refine continuous_matrix fun a b=> ?_
  change Continuous fun c:ℝ=> (Matrix.transvection (1:Fin 2) 0 c) a b
  by_cases ha: (1:Fin 2)=a<;>by_cases hb: (0:Fin 2)=b<;>
    simp [Matrix.transvection,Matrix.single,ha,hb]<;>fun_prop
noncomputable def a2 (p:ℕ) [Fact p.Prime] (n:ℕ):a0 p:=
  (diag2 (Real.exp (n:ℝ))⁻¹ (inv_ne_zero (Real.exp_ne_zero _)),1)
private theorem kz (p:ℕ) [Fact p.Prime] (n:ℕ) (s:ℝ):
    a2 p n*aE p s=
      aE p (Real.exp (2* (n:ℝ))*s)*a2 p n:=by
  apply Prod.ext
  · have hh:Real.exp (2* (n:ℝ))=(Real.exp n)^2:=by
      rw [two_mul,Real.exp_add,pow_two]
    have h0: (Real.exp (n:ℝ))⁻¹≠0:=inv_ne_zero (Real.exp_ne_zero _)
    apply Subtype.ext
    change (diag2 (Real.exp (n:ℝ))⁻¹ h0*transvection one_ne_zero s).val=
      (transvection one_ne_zero (Real.exp (2* (n:ℝ))*s)*diag2 (Real.exp (n:ℝ))⁻¹ h0).val
    rw [hh,coe_mul,coe_mul,diag2_coe']
    ext i j
    fin_cases i<;>fin_cases j<;>
      simp [transvection_coe,Matrix.single,Matrix.mul_apply,Fin.sum_univ_two]
    all_goals field_simp [Real.exp_ne_zero]
  · rfl
noncomputable def aL (p:ℕ) [Fact p.Prime] (ξ:ℝ) (n:ℕ):
    a0 p⧸ (diagonal p).range:=
  QuotientGroup.mk (a2 p n*aE p ξ)
theorem ky (p:ℕ) [Fact p.Prime] (ξ:ℝ) (n:ℕ):
    aL p ξ n=QuotientGroup.mk (aY p ξ 0 (Real.exp n)
      (Real.one_le_exp_iff.mpr (Nat.cast_nonneg n))):=by
  have h0:diag2 (1:ℚ_[p]) one_ne_zero=1:=by
    apply Subtype.ext
    rw [diag2_coe',coe_one,inv_one,Matrix.one_fin_two]
  unfold aL
  congr 1
  apply Prod.ext
  · simp [a2,aE,aY]
  · simpa only [a2,aE,aY,Prod.snd_mul,pow_zero,inv_one,mul_one]
      using h0.symm
private theorem kJ (p:ℕ) [Fact p.Prime] (n:ℕ) (ξ η:ℝ):
    aE p (Real.exp (2* (n:ℝ))* (η-ξ))•aL p ξ n=
      aL p η n:=by
  change QuotientGroup.mk (s:=(diagonal p).range)
      (aE p (Real.exp (2* (n:ℝ))* (η-ξ))* (a2 p n*aE p ξ))=
    QuotientGroup.mk (a2 p n*aE p η)
  rw [←mul_assoc,←kz,mul_assoc,←kN,sub_add_cancel]
theorem iR (p:ℕ) [Fact p.Prime]
    {K:Set (a0 p⧸ (diagonal p).range)} (hK:IsCompact K):
    ∃ (ε:ℝ) (V:Set (a0 p)),0<ε∧V∈𝓝 (1:a0 p)∧
      ∀ (ξ η:ℝ) (n:ℕ), |η-ξ| <ε→
        (∀j≤n,aL p ξ j∈K)→
        (∀j≤n,∃v∈V,v•aL p ξ j=aL p η j)→
        |η-ξ| <ε/Real.exp (2* (n:ℝ)):=by
  obtain ⟨U,hU,hN,ll⟩:=ck p
  obtain ⟨W,hW,hX⟩:=d9 (diagonal p).range hK hU hN ll
  have hT:Continuous fun z:a0 p×a0 p=>z.1⁻¹*z.2:=
    continuous_fst.inv.mul continuous_snd
  have lj:W∈𝓝 ((1:a0 p)⁻¹*1):=by simpa using hW
  have hZ: (fun z:a0 p×a0 p=>z.1⁻¹*z.2)⁻¹' W∈
      𝓝 ((1:a0 p),(1:a0 p)):=hT.continuousAt.preimage_mem_nhds lj
  obtain ⟨hl,hR,hn,hS,hWsub⟩:=mem_nhds_prod_iff.mp hZ
  have hO (a b:a0 p) (ha:a∈hl) (hb:b∈hn):a⁻¹*b∈W:=by
    have h:=@hWsub (a,b) ⟨ha,hb⟩
    exact h
  let h0:=hl∩hn
  have hQ:h0∈𝓝 (1:a0 p):=inter_mem hR hS
  have hV: (aE p)⁻¹' h0∈𝓝 (0:ℝ):=by
    apply (jZ p).continuousAt.preimage_mem_nhds
    rwa [kI]
  obtain ⟨a,ha,hB⟩:=Metric.mem_nhds_iff.mp hV
  have hu {t:ℝ} (ht: |t| <a):aE p t∈h0:=
    hB (by simpa [Metric.mem_ball,Real.dist_eq] using ht)
  let E:=Real.exp 2
  have hE:0<E:=Real.exp_pos _
  let ε:=a/ (2*E)
  have hε:0<ε:=div_pos ha (by positivity)
  let J:Set (a0 p):=(fun g:a0 p=>g.1 1 0)⁻¹' Ioo (-ε) ε
  have hJ:J∈𝓝 (1:a0 p):=by
    have hF:Continuous fun g:a0 p=>g.1 1 0:=(dt 1 0).comp continuous_fst
    apply (isOpen_Ioo.preimage hF).mem_nhds
    change (1:SL(2,ℝ)) 1 0∈Ioo (-ε) ε
    simpa using (show (0:ℝ)∈Ioo (-ε) ε from ⟨neg_lt_zero.mpr hε,hε⟩)
  let V:=h0∩J
  refine ⟨ε,V,hε,inter_mem hQ hJ, ?_⟩
  intro ξ η n hM hz hC
  have hH (j:ℕ) (hj:j≤n):
      |Real.exp (2* (j:ℝ))* (η-ξ)| <ε:=by
    induction j with
    | zero=>simpa using hM
    | succ j ih=>
      let t:=Real.exp (2* ((j+1:ℕ):ℝ))* (η-ξ)
      have ht: |t| <a:=by
        have hA:Real.exp (2* ((j+1:ℕ):ℝ))=E*Real.exp (2* (j:ℝ)):=by
          rw [Nat.cast_succ,show 2* ((j:ℝ)+1)=2+2* (j:ℝ) by ring,Real.exp_add]
        have lh:E*ε=a/2:=by dsimp only [ε];field_simp [hE.ne']
        have hh:=mul_lt_mul_of_pos_left (ih (Nat.le_of_succ_le hj)) hE
        rw [lh] at hh
        have heq: |t| =E* |Real.exp (2* (j:ℝ))* (η-ξ)| :=by
          dsimp only [t]
          rw [hA,mul_assoc,abs_mul,abs_of_pos hE]
        rw [heq]
        exact hh.trans (by linarith)
      obtain ⟨v,hv,lk⟩:=hC (j+1) hj
      have lf:=kJ p (j+1) ξ η
      have hY: (v⁻¹*aE p t)•aL p ξ (j+1)=aL p ξ (j+1):=by
        rw [mul_smul,lf,←lk,inv_smul_smul]
      have hw:v⁻¹*aE p t∈W:=hO v (aE p t) hv.1.1 (hu ht).2
      have heq:=hX _ (hz (j+1) hj) _ hw hY
      have lg:aE p t=v:=by
        calc
          aE p t=v* (v⁻¹*aE p t):=(mul_inv_cancel_left v _).symm
          _=v:=by rw [heq,mul_one]
      have hr:v.1 1 0∈Ioo (-ε) ε:=hv.2
      rw [←lg,kD] at hr
      exact abs_lt.mpr hr
  have hlast:=hH n le_rfl
  rw [abs_mul,abs_of_pos (Real.exp_pos _),mul_comm] at hlast
  exact (lt_div_iff₀ (Real.exp_pos _)).mpr hlast
private theorem ig (S:Set ℝ) (ε:ℝ) (hε:0<ε)
    (hF:∀d:ℝ,0<d→∃M:ℝ≥0,∀n:ℕ,∃B:Finset ℝ,
      (B.card:ℝ)≤ (M:ℝ)*Real.exp (d* (n:ℝ))∧
      S⊆⋃b∈B,Metric.ball b (ε/Real.exp (2* (n:ℝ)))):dimH S=0:=by
  classical
  apply le_antisymm (dimH_le ?_) zero_le
  intro d hK
  by_contra! hNonzero
  have hd: (0:ℝ)<d:=by exact_mod_cast hNonzero
  obtain ⟨M,hM⟩:=hF d hd
  choose B hB hA using hM
  let radius (n:ℕ):=ε/Real.exp (2* (n:ℝ))
  have hv (n:ℕ):0<radius n:=div_pos hε (Real.exp_pos _)
  have hh (n:ℕ):2*radius n=(2*ε)*Real.exp (-(2* (n:ℝ))):=by
    dsimp only [radius]
    rw [Real.exp_neg,div_eq_mul_inv,mul_assoc]
  have hN:Tendsto (fun n:ℕ=>2* (n:ℝ)) atTop atTop:=
    Tendsto.const_mul_atTop zero_lt_two tendsto_natCast_atTop_atTop
  have hH:Tendsto (fun n:ℕ=>Real.exp (-(2* (n:ℝ)))) atTop (𝓝 0):=by
    simpa only [Function.comp_def] using Real.tendsto_exp_neg_atTop_nhds_zero.comp hN
  have hz:Tendsto (fun n:ℕ=>2*ε*Real.exp (-(2* (n:ℝ)))) atTop (𝓝 (2*ε*0)):=
    tendsto_const_nhds.mul hH
  have hn:Tendsto (fun n=>2*radius n) atTop (𝓝 0):=by
    simpa only [hh,mul_zero] using hz
  have hr:Tendsto (fun n=>ENNReal.ofReal (2*radius n)) atTop (𝓝 0):=by
    simpa only [ENNReal.ofReal_zero,Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hn
  let t (n:ℕ) (b:B n):=Metric.ball (b:ℝ) (radius n)
  have hl (n:ℕ) (b:B n):Metric.ediam (t n b)≤ENNReal.ofReal (2*radius n):=by
    apply Metric.ediam_le_of_forall_dist_le
    intro x hx y hy
    exact (dist_triangle_right x y (b:ℝ)).trans (by
      exact (add_lt_add (Metric.mem_ball.mp hx) (Metric.mem_ball.mp hy)).le.trans_eq (two_mul _).symm)
  have hu:∀n,S⊆⋃i,t n i:=by
    intro n x hx
    obtain ⟨b,hb,hO⟩:=mem_iUnion₂.mp (hA n hx)
    exact mem_iUnion.mpr ⟨⟨b,hb⟩,hO⟩
  let total (n:ℕ):ℝ≥0∞:=∑b:B n,(Metric.ediam (t n b))^ (d:ℝ)
  have ht:μH[(d:ℝ)] S≤liminf total atTop:=
    MeasureTheory.Measure.hausdorffMeasure_le_liminf_sum _ _ _ hr t
      (Eventually.of_forall hl) (Eventually.of_forall hu)
  let bound:=ENNReal.ofReal ((M:ℝ)* (2*ε)^ (d:ℝ))
  have hE (n:ℕ):total n≤bound:=by
    calc
      total n≤∑_b:B n,(ENNReal.ofReal (2*radius n))^ (d:ℝ):=
        Finset.sum_le_sum fun b _=>ENNReal.rpow_le_rpow (hl n b) hd.le
      _=(B n).card* (ENNReal.ofReal (2*radius n))^ (d:ℝ):=by
        simp [nsmul_eq_mul]
      _=ENNReal.ofReal ((B n).card* (2*radius n)^ (d:ℝ)):=by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,
          ENNReal.ofReal_rpow_of_pos (mul_pos zero_lt_two (hv n))]
      _≤bound:=by
        apply ENNReal.ofReal_le_ofReal
        calc
          (B n).card* (2*radius n)^ (d:ℝ)≤
              ((M:ℝ)*Real.exp (d* (n:ℝ)))* (2*radius n)^ (d:ℝ):=
            mul_le_mul_of_nonneg_right (hB n) (by positivity)
          _=(M:ℝ)* (2*ε)^ (d:ℝ)*Real.exp (-((d:ℝ)* (n:ℝ))):=by
            rw [hh,Real.mul_rpow (by positivity) (Real.exp_nonneg _),←Real.exp_mul]
            rw [mul_mul_mul_comm,←Real.exp_add]
            have heq: (d:ℝ)* (n:ℝ)+-(2* (n:ℝ))* (d:ℝ)=-((d:ℝ)* (n:ℝ)):=by ring
            rw [heq]
          _≤ (M:ℝ)* (2*ε)^ (d:ℝ):=by
            have hC:Real.exp (-((d:ℝ)* (n:ℝ)))≤1:=
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
            exact (mul_le_mul_of_nonneg_left hC (by positivity)).trans_eq (mul_one _)
  have hJ:liminf total atTop≤bound:=liminf_le_of_frequently_le'
    (Eventually.of_forall hE).frequently
  have h0:=ht.trans hJ
  rw [hK] at h0
  exact ENNReal.ofReal_ne_top (top_le_iff.mp h0)
def d4 (p:ℕ) [Fact p.Prime] (S:Set ℝ):Prop:=
  ∀ε:ℝ,0<ε→∀V:Set (a0 p),V∈𝓝 (1:a0 p)→
    ∀d:ℝ,0<d→∃M:ℝ≥0,∀n:ℕ,∃B:Finset ℝ,
      (B.card:ℝ)≤ (M:ℝ)*Real.exp (d* (n:ℝ))∧
      ∀ξ∈S,∃η∈B, |η-ξ| <ε∧
        ∀j≤n,∃v∈V,v•aL p ξ j=aL p η j
theorem gN (p:ℕ) [Fact p.Prime]
    (K:Set (a0 p⧸ (diagonal p).range)) (hK:IsCompact K)
    (S:Set ℝ) (hn:∀ξ∈S,∀n,aL p ξ n∈K)
    (ht:d4 p S):dimH S=0:=by
  obtain ⟨ε,V,hε,hV,hr⟩:=iR p hK
  apply ig S ε hε
  intro d hd
  obtain ⟨M,hM⟩:=ht ε hε V hV d hd
  refine ⟨M,fun n=> ?_⟩
  obtain ⟨B,hB,hv⟩:=hM n
  refine ⟨B,hB, ?_⟩
  intro ξ h0
  obtain ⟨η,hη,hh,hl⟩:=hv ξ h0
  have hu:=hr ξ η n hh (fun j _=>hn ξ h0 j) hl
  apply mem_iUnion₂.mpr
  refine ⟨η,hη, ?_⟩
  simpa only [Metric.mem_ball,Real.dist_eq,abs_sub_comm] using hu
def bJ (p:ℕ) [Fact p.Prime]
    (K:Set (a0 p⧸ (diagonal p).range)):Set ℝ:=
  {ξ | ξ∈Set.Icc 0 1∧∀ (m:ℕ) (r:ℝ) (hr:1≤r),
    QuotientGroup.mk (aY p ξ m r hr)∈K}
theorem gM (p:ℕ) [Fact p.Prime]
    (K:Set (a0 p⧸ (diagonal p).range)) (hK:IsCompact K)
    (h0:d4 p (bJ p K)):
    dimH (bJ p K)=0:=by
  apply gN p K hK _ _ h0
  intro ξ hh n
  rw [ky]
  exact hh.2 _ _ _
end av
end
section
namespace af
open Set Filter Topology UniformSpace Dynamics
open scoped MatrixGroups NNReal ENNReal SetRel Uniformity
theorem gC {X:Type*} [UniformSpace X]
    (T:X→X) (F:Set X) (hF:IsCompact F) (hInv:MapsTo T F F)
    (hh:coverEntropy T F≤0) {U:SetRel X X} (hU:U∈𝓤 X)
    {d:ℝ} (hd:0<d):
    ∃M:ℝ≥0,∀n:ℕ,∃C:Finset X,IsDynCoverOf T F U n C∧
      (C.card:ℝ)≤ (M:ℝ)*Real.exp (d* (n:ℝ)):=by
  classical
  have hex (n:ℕ):=(coverMincard_finite_iff T F U n).mp
    (coverMincard_finite_of_isCompact_invariant hF hInv hU n)
  choose C hC h0 using hex
  have hg:coverEntropyEntourage T F U< (d:EReal):=
    ((coverEntropyEntourage_le_coverEntropy T F hU).trans hh).trans_lt
      (by exact_mod_cast hd)
  have he:=ExpGrowth.eventually_le_exp hg
  obtain ⟨N,hN⟩:=eventually_atTop.mp he
  let M:ℝ≥0:=max ((C N).card:ℝ≥0) 1
  refine ⟨M,fun n=> ⟨C n,hC n, ?_⟩⟩
  have hM: (1:ℝ)≤M:=NNReal.one_le_coe.mpr (le_max_right ((C N).card:ℝ≥0) 1)
  have ht: ((C N).card:ℝ)≤M:=by
    simpa only [NNReal.coe_natCast] using
      (NNReal.coe_le_coe.mpr (le_max_left ((C N).card:ℝ≥0) 1))
  have hr:1≤Real.exp (d* (n:ℝ)):=Real.one_le_exp_iff.mpr (by positivity)
  by_cases hn:N≤n
  · have hb:=hN n hn
    change (coverMincard T F U n:ℝ≥0∞)≤EReal.exp ((d:EReal)* (n:EReal)) at hb
    rw [←h0 n,ENat.toENNReal_coe,←ENNReal.ofReal_natCast,
      ←EReal.coe_natCast,←EReal.coe_mul,EReal.exp_coe] at hb
    exact ((ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)).mp hb).trans
      (le_mul_of_one_le_left (Real.exp_nonneg _) hM)
  · have hl: (C n).card≤ (C N).card:=by
      have h:coverMincard T F U n≤coverMincard T F U N:=
        coverMincard_monotone_time T F U (Nat.le_of_not_ge hn)
      rw [←h0 n,←h0 N] at h
      exact_mod_cast h
    exact ((show ((C n).card:ℝ)≤ (C N).card by exact_mod_cast hl).trans ht).trans
      (le_mul_of_one_le_right (by positivity) hr)
theorem fZ {X:Type*} [UniformSpace X]
    (T:X→X) (F:Set X) (hF:IsCompact F) (hInv:MapsTo T F F)
    (ht:coverEntropy T F≤0) {S D:Set ℝ} (hD:IsCompact D) (hE:S⊆D)
    (φ:S→X) (hK:∀x,φ x∈F) {U:SetRel X X} (hU:U∈𝓤 X)
    {ε d:ℝ} (hε:0<ε) (hd:0<d):
    ∃M:ℝ≥0,∀n:ℕ,∃B:Finset ℝ,
      (B.card:ℝ)≤ (M:ℝ)*Real.exp (d* (n:ℝ))∧ (↑B:Set ℝ)⊆S∧
      ∀ξ:S,∃η:S,(η:ℝ)∈B∧ |(η:ℝ)-ξ| <ε∧
        ∀j≤n,(T^[j] (φ ξ),T^[j] (φ η))∈U:=by
  classical
  obtain ⟨W,hW,hJ,hH⟩:=comp_symm_of_uniformity hU
  obtain ⟨L,hL⟩:=gC T F hF hInv ht hW hd
  obtain ⟨A,-,hh,hA⟩:=hD.finite_cover_balls (half_pos hε)
  let h0:=hh.toFinset
  let e:ℝ≥0:=⟨Real.exp d,Real.exp_nonneg d⟩
  refine ⟨(h0.card:ℝ≥0)*L*e,fun n=> ?_⟩
  obtain ⟨C,hC,hz⟩:=hL (n+1)
  let hl (b:X×ℝ) (x:S):Prop:=
    dist (x:ℝ) b.2<ε/2∧ (φ x,b.1)∈dynEntourage T W (n+1)
  let I:=(C×ˢ h0).filter fun b=>∃x:S,hl b x
  have hex (b:I):∃x:S,hl b.val x:=(Finset.mem_filter.mp b.property).2
  choose select hu using hex
  let B:=I.attach.image fun b=> ((select b:S):ℝ)
  have hv:B.card≤C.card*h0.card:=by
    calc
      _≤I.attach.card:=Finset.card_image_le
      _=I.card:=Finset.card_attach
      _≤ (C×ˢ h0).card:=Finset.card_filter_le _ _
      _=_:=Finset.card_product _ _
  refine ⟨B, ?_, ?_, ?_⟩
  · calc
      (B.card:ℝ)≤ (C.card:ℝ)*h0.card:=by exact_mod_cast hv
      _≤ ((L:ℝ)*Real.exp (d* ((n+1:ℕ):ℝ)))*h0.card:=
        mul_le_mul_of_nonneg_right hz (by positivity)
      _=_:=by
        push_cast
        rw [mul_add,mul_one,Real.exp_add]
        change (L:ℝ)* (Real.exp (d* (n:ℝ))*Real.exp d)*h0.card=
          (h0.card:ℝ)*L*Real.exp d*Real.exp (d* (n:ℝ))
        ring
  · intro y hy
    obtain ⟨b,-,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact (select b).property
  · intro ξ
    obtain ⟨c,hc,hr⟩:=hC (hK ξ)
    obtain ⟨a,ha,hn⟩:=mem_iUnion₂.mp (hA (hE ξ.property))
    have hB:a∈h0:=hh.mem_toFinset.mpr ha
    let i:I:=⟨(c,a),Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_coe.mp hc,hB⟩,ξ,hn,hr⟩⟩
    let η:=select i
    have hη:=hu i
    refine ⟨η,Finset.mem_image_of_mem _ (Finset.mem_attach _ i), ?_, ?_⟩
    · have hN:dist (η:ℝ) a<ε/2:=hη.1
      have hM:dist (ξ:ℝ) a<ε/2:=hn
      rw [←Real.dist_eq]
      exact (dist_triangle_right (η:ℝ) (ξ:ℝ) a).trans_lt (by linarith)
    · intro j hj
      have hx:=mem_dynEntourage.mp hr j (Nat.lt_succ_of_le hj)
      have hy:=mem_dynEntourage.mp hη.2 j (Nat.lt_succ_of_le hj)
      exact hH (SetRel.prodMk_mem_comp hx (hJ hy))
open a9 av
theorem dV {G:Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (Γ:Subgroup G) [T2Space (G⧸Γ)]
    {K:Set (G⧸Γ)} (hK:IsCompact K) {V:Set G} (hV:V∈𝓝 (1:G)):
    letI:CompactSpace K:=isCompact_iff_compactSpace.mp hK
    letI:UniformSpace K:=uniformSpaceOfCompactR1
    {z:K×K | ∃v∈V,v• (z.1:G⧸Γ)=z.2}∈𝓤 K:=by
  let :CompactSpace K:=isCompact_iff_compactSpace.mp hK
  let :UniformSpace K:=uniformSpaceOfCompactR1
  obtain ⟨U,hl,hh,h0⟩:=mem_nhds_iff.mp hV
  let R:SetRel K K:={z | ∃u∈U,u• (z.1:G⧸Γ)=z.2}
  have hO:IsOpen R:=
    (ey Γ hh).preimage
      (continuous_subtype_val.prodMap continuous_subtype_val)
  have hR:R∈𝓤 K:=by
    rw [←nhdsSet_diagonal_eq_uniformity,mem_nhdsSet_iff_forall]
    rintro ⟨x,y⟩ (hn:x=y)
    subst y
    exact hO.mem_nhds ⟨1,h0,one_smul G _⟩
  exact mem_of_superset hR fun _ ⟨u,hu,he⟩=> ⟨u,hl hu,he⟩
open Matrix.SpecialLinearGroup
private theorem dB {F:Type*} [Field F] {a b:F} (ha:a≠0) (hb:b≠0):
    diag2 a ha*diag2 b hb=diag2 (a*b) (mul_ne_zero ha hb):=by
  apply Subtype.ext
  rw [coe_mul,diag2_coe,diag2_coe,diag2_coe,Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i<;>simp [mul_comm]
private theorem dz {F:Type*} [Field F]:
    diag2 (1:F) one_ne_zero=1:=by
  apply Subtype.ext
  rw [diag2_coe',coe_one,inv_one,Matrix.one_fin_two]
theorem cb (p:ℕ) [Fact p.Prime]:a2 p 0=1:=by
  apply Prod.ext
  · simp [a2,dz]
  · rfl
theorem cO (p:ℕ) [Fact p.Prime] (n:ℕ):
    a2 p (n+1)=a2 p 1*a2 p n:=by
  apply Prod.ext
  · have h (t:ℝ): (Real.exp t)⁻¹≠0:=inv_ne_zero (Real.exp_ne_zero t)
    change diag2 (Real.exp ((n+1:ℕ):ℝ))⁻¹ (h _)=
      diag2 (Real.exp (1:ℕ))⁻¹ (h _)*diag2 (Real.exp (n:ℝ))⁻¹ (h _)
    rw [dB]
    congr 1
    push_cast
    rw [Real.exp_add,mul_inv_rev]
  · simp [a2]
abbrev o (p:ℕ) [Fact p.Prime]:=a0 p⧸ (diagonal p).range
local instance sliceQuotient_t2Space (p:ℕ) [Fact p.Prime]:T2Space (o p):=by
  let :DiscreteTopology ((diagonal p).range):=cM p
  exact QuotientGroup.instT2Space
noncomputable def b7 (p:ℕ) [Fact p.Prime] (K:Set (o p))
    (hInv:MapsTo (fun x=>a2 p 1•x) K K) (x:K):K:=
  ⟨a2 p 1• (x:o p),hInv x.property⟩
theorem lb (p:ℕ) [Fact p.Prime] (K:Set (o p))
    (hInv:MapsTo (fun x=>a2 p 1•x) K K):
    Continuous (b7 p K hInv):=
  ((continuous_const_smul (a2 p 1)).comp continuous_subtype_val).subtype_mk
    (fun x=>hInv x.property)
private theorem ks (p:ℕ) [Fact p.Prime] (K:Set (o p))
    (hInv:MapsTo (fun x=>a2 p 1•x) K K) (ξ:ℝ)
    (h0:aL p ξ 0∈K) (n:ℕ):
    (((b7 p K hInv)^[n]) ⟨aL p ξ 0,h0⟩:o p)=
      aL p ξ n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [Function.iterate_succ_apply']
    change a2 p 1• ((b7 p K hInv)^[n]
      ⟨aL p ξ 0,h0⟩:o p)=aL p ξ (n+1)
    rw [ih]
    change QuotientGroup.mk (s:=(diagonal p).range)
        (a2 p 1* (a2 p n*aE p ξ))=
      QuotientGroup.mk (a2 p (n+1)*aE p ξ)
    rw [cO p n,mul_assoc]
noncomputable def c6 (p:ℕ) [Fact p.Prime] (K:Set (o p))
    (hK:IsCompact K) (hInv:MapsTo (fun x=>a2 p 1•x) K K):EReal:=
  let :CompactSpace K:=isCompact_iff_compactSpace.mp hK
  letI:UniformSpace K:=uniformSpaceOfCompactR1
  coverEntropy (b7 p K hInv) univ
theorem fP (p:ℕ) [Fact p.Prime]
    (K:Set (o p)) (hK:IsCompact K)
    (hInv:MapsTo (fun x=>a2 p 1•x) K K)
    (hl:c6 p K hK hInv≤0)
    (S:Set ℝ) (hS:S⊆Icc 0 1)
    (hr:∀ξ∈S,aL p ξ 0∈K):
    d4 p S:=by
  let :CompactSpace K:=isCompact_iff_compactSpace.mp hK
  let :UniformSpace K:=uniformSpaceOfCompactR1
  intro ε hε V hV d hd
  let φ:S→K:=fun ξ=> ⟨aL p ξ 0,hr ξ ξ.property⟩
  let U:SetRel K K:={z | ∃v∈V,v• (z.1:o p)=z.2}
  have hU:U∈𝓤 K:=dV (diagonal p).range hK hV
  obtain ⟨M,hM⟩:=fZ
    (b7 p K hInv) univ isCompact_univ (fun _ _=>mem_univ _) hl
    isCompact_Icc hS φ (fun _=>mem_univ _) hU hε hd
  refine ⟨M,fun n=> ?_⟩
  obtain ⟨B,hB,-,ht⟩:=hM n
  refine ⟨B,hB,fun ξ hh=> ?_⟩
  obtain ⟨η,hz,hu,hn⟩:=ht ⟨ξ,hh⟩
  refine ⟨η,hz,hu,fun j hj=> ?_⟩
  obtain ⟨v,hv,h0⟩:=hn j hj
  refine ⟨v,hv, ?_⟩
  change v• (((b7 p K hInv)^[j]) (φ ⟨ξ,hh⟩):o p)=
    (((b7 p K hInv)^[j]) (φ η):o p) at h0
  simpa only [φ,ks] using h0
noncomputable def ar (p:ℕ) [hp:Fact p.Prime] (m:ℕ) (r:ℝ) (hr:1≤r):a0 p:=
  (diag2 (r* (p:ℝ)^m)⁻¹ (inv_ne_zero (mul_ne_zero
      (zero_lt_one.trans_le hr).ne' (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)))),
    diag2 ((p:ℚ_[p])^m)⁻¹
      (inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero))))
theorem kk (p:ℕ) [Fact p.Prime] (ξ:ℝ) (m:ℕ) (r:ℝ) (hr:1≤r):
    aY p ξ m r hr=ar p m r hr*aE p ξ:=by
  apply Prod.ext
  · rfl
  · simp [aY,ar,aE]
theorem fx (p:ℕ) [hp:Fact p.Prime] (m k:ℕ) (r s:ℝ)
    (hr:1≤r) (hs:1≤ s):
    ar p m r hr*ar p k s hs=
      ar p (m+k) (r*s) (one_le_mul_of_one_le_of_one_le hr hs):=by
  apply Prod.ext
  · simp only [ar,Prod.fst_mul,dB]
    congr 1
    rw [←mul_inv_rev,pow_add]
    congr 1
    ring
  · simp only [ar,Prod.snd_mul,dB]
    congr 1
    rw [pow_add,mul_inv_rev,mul_comm]
theorem dm (p:ℕ) [Fact p.Prime] (n:ℕ):
    ar p 0 (Real.exp n) (Real.one_le_exp_iff.mpr (Nat.cast_nonneg n))=a2 p n:=by
  apply Prod.ext <;>simp [ar,a2,dz]
private theorem kQ (p:ℕ) [Fact p.Prime]:
    ar p 0 1 le_rfl=1:=by
  apply Prod.ext <;>simp [ar,dz]
def aa (p:ℕ) [Fact p.Prime] (K:Set (o p)):Set (o p):=
  {x | ∀ (m:ℕ) (r:ℝ) (hr:1≤r),ar p m r hr•x∈K}
theorem b9 (p:ℕ) [Fact p.Prime] (K:Set (o p))
    (hK:IsCompact K):IsCompact (aa p K):=by
  have h0:IsClosed (aa p K):=by
    have heq:aa p K=
        ⋂ (m:ℕ) (r:ℝ) (hr:1≤r),(fun x=>ar p m r hr•x)⁻¹' K:=by
      ext x
      simp [aa]
    rw [heq]
    exact isClosed_iInter fun m=>isClosed_iInter fun r=>isClosed_iInter fun hr=>
      hK.isClosed.preimage (continuous_const_smul _)
  apply hK.of_isClosed_subset h0
  intro x hx
  have h:=hx 0 1 le_rfl
  simpa only [kQ p,one_smul] using h
theorem eL (p:ℕ) [Fact p.Prime] (K:Set (o p))
    (k:ℕ) (s:ℝ) (hs:1≤ s):
    MapsTo (fun x=>ar p k s hs•x) (aa p K) (aa p K):=by
  intro x hx m r hr
  rw [←mul_smul,fx]
  exact hx _ _ _
theorem bC (p:ℕ) [Fact p.Prime] (K:Set (o p)):
    MapsTo (fun x=>a2 p 1•x) (aa p K) (aa p K):=by
  rw [←dm p 1]
  exact eL p K 0 (Real.exp ((1:ℕ):ℝ)) _
theorem jF (p:ℕ) [Fact p.Prime] (K:Set (o p))
    {ξ:ℝ} (h0:ξ∈bJ p K):
    aL p ξ 0∈aa p K:=by
  intro m r hr
  rw [aL,cb,one_mul]
  change QuotientGroup.mk (s:=(diagonal p).range)
    (ar p m r hr*aE p ξ)∈K
  rw [←kk]
  exact h0.2 m r hr
theorem dN (p:ℕ) [Fact p.Prime]
    (K:Set (o p)) (hK:IsCompact K)
    (h0:c6 p (aa p K)
      (b9 p K hK) (bC p K)≤0):
    dimH (bJ p K)=0:=by
  apply gM p K hK
  exact fP p (aa p K)
    (b9 p K hK) (bC p K) h0
    _ (fun _ hx=>hx.1) (fun _ hx=>jF p K hx)
end af
end
section
namespace a1
open Set MeasureTheory Topology TopologicalSpace
open a9 av af
local instance (p:ℕ) [Fact p.Prime]:T2Space (o p):=
  sliceQuotient_t2Space p
abbrev aQ:=ℕ× {r:ℝ//1≤r}
noncomputable def aN (p:ℕ) [Fact p.Prime] (K:Set (o p))
    (a:aQ):C(aa p K,aa p K) where
  toFun x:=⟨ar p a.1 a.2 a.2.property•x.val,
    eL p K a.1 a.2 a.2.property x.property⟩
  continuous_toFun:=((continuous_const_smul _).comp continuous_subtype_val).subtype_mk _
theorem eQ (p:ℕ) [Fact p.Prime] (K:Set (o p))
    (a b:aQ):
    Function.Commute (aN p K a) (aN p K b):=by
  intro x
  apply Subtype.ext
  change ar p a.1 a.2 a.2.property• (ar p b.1 b.2 b.2.property•x.val)=
    ar p b.1 b.2 b.2.property• (ar p a.1 a.2 a.2.property•x.val)
  simp only [←mul_smul,fx]
  congr 1
  simp only [Nat.add_comm a.1 b.1,mul_comm (a.2:ℝ) (b.2:ℝ)]
theorem cK (p:ℕ) [Fact p.Prime] (K:Set (o p))
    (hK:IsCompact K):MetrizableSpace (aa p K):=by
  let :SeparableSpace ℚ_[p]:=SeparableSpace.of_denseRange (fun q:ℚ=> (q:ℚ_[p]))
    (Padic.denseRange_ratCast p)
  let :SecondCountableTopology ℚ_[p]:=inferInstance
  let :SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℝ):=
    inferInstanceAs (SecondCountableTopology (Fin 2→Fin 2→ℝ))
  let :SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℚ_[p]):=
    inferInstanceAs (SecondCountableTopology (Fin 2→Fin 2→ℚ_[p]))
  let :SecondCountableTopology (Matrix.SpecialLinearGroup (Fin 2) ℝ):=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n:=Fin 2) (R:=ℝ)).isEmbedding.secondCountableTopology
  let :SecondCountableTopology (Matrix.SpecialLinearGroup (Fin 2) ℚ_[p]):=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n:=Fin 2) (R:=ℚ_[p])).isEmbedding.secondCountableTopology
  let :SecondCountableTopology (o p):=
    (QuotientGroup.isQuotientMap_mk (diagonal p).range).secondCountableTopology
      QuotientGroup.isOpenMap_coe
  let :CompactSpace (aa p K):=
    isCompact_iff_compactSpace.mp (b9 p K hK)
  infer_instance
theorem dK (p:ℕ) [Fact p.Prime]
    (K:Set (o p)) (hK:IsCompact K)
    [MeasurableSpace (aa p K)] [BorelSpace (aa p K)]
    (P:Set (ProbabilityMeasure (aa p K))) (hP:IsClosed P) (h0:P.Nonempty)
    (hh:∀ (a:aQ) (ν:ProbabilityMeasure (aa p K)),ν∈P→
      ∀n:ℕ,aF (aN p K a) ν n∈P):
    ∃μ∈P,∀a:aQ,
      μ.map (aN p K a).continuous.measurable.aemeasurable=μ:=by
  let :CompactSpace (aa p K):=
    isCompact_iff_compactSpace.mp (b9 p K hK)
  let :MetrizableSpace (aa p K):=cK p K hK
  exact fW (aN p K)
    (eQ p K) P hP h0 hh
theorem l6 (p:ℕ) [Fact p.Prime]
    (K:Set (o p)) (hK:IsCompact K)
    [MeasurableSpace (aa p K)] [BorelSpace (aa p K)]
    (P:Set (ProbabilityMeasure (aa p K))) (hP:IsClosed P)
    (hl:0<c6 p (aa p K)
      (b9 p K hK) (bC p K)→P.Nonempty)
    (h0:∀ (a:aQ) (ν:ProbabilityMeasure (aa p K)),ν∈P→
      ∀n:ℕ,aF (aN p K a) ν n∈P)
    (hn:∀μ∈P,∃a:aQ,
      μ.map (aN p K a).continuous.measurable.aemeasurable≠μ):
    dimH (bJ p K)=0:=by
  apply dN p K hK
  by_contra! hpos
  obtain ⟨μ,hr,hh⟩:=dK
    p K hK P hP (hl hpos) h0
  obtain ⟨a,ha⟩:=hn μ hr
  exact ha (hh a)
theorem l8 (p:ℕ) [Fact p.Prime]
    (K:Set (o p)) (hK:IsCompact K)
    [MeasurableSpace (o p)] [BorelSpace (o p)]
    [MeasurableSpace (aa p K)] [BorelSpace (aa p K)]
    (μ:ProbabilityMeasure (aa p K))
    (hh:∀a:aQ,
      μ.map (aN p K a).continuous.measurable.aemeasurable=μ):
    ∃ν:ProbabilityMeasure (o p),
      (ν:Measure (o p)) (aa p K)=1∧
      ∀a:aQ,MeasurePreserving
        (fun x:o p=>ar p a.1 a.2 a.2.property•x)
        (ν:Measure (o p)) (ν:Measure (o p)):=by
  let j:aa p K→ o p:=Subtype.val
  have hj:Measurable j:=continuous_subtype_val.measurable
  let ν:=μ.map hj.aemeasurable
  refine ⟨ν,?_,?_⟩
  · have h0:j⁻¹' aa p K=univ:=
      eq_univ_of_forall fun x=>x.property
    rw [ProbabilityMeasure.map_apply' _ _ (b9 p K hK).isClosed.measurableSet,
      h0,measure_univ]
  · intro a
    let f:o p→ o p:=fun x=>ar p a.1 a.2 a.2.property•x
    have hf:Measurable f:=(continuous_const_smul _).measurable
    refine ⟨hf,?_⟩
    change ((μ:Measure (aa p K)).map j).map f=
      (μ:Measure (aa p K)).map j
    rw [Measure.map_map hf hj,
      show f∘j=j∘ (aN p K a:aa p K→aa p K) from rfl,
      ←Measure.map_map hj (aN p K a).continuous.measurable]
    exact congrArg (Measure.map j) (congrArg Subtype.val (hh a))
private def k5 (p:ℕ) [Fact p.Prime]
    [MeasurableSpace (o p)] [BorelSpace (o p)]
    (ν:Measure (o p)):Subgroup (a0 p) where
  carrier:={g | MeasurePreserving (fun x:o p=>g•x) ν ν}
  one_mem':=by
    change MeasurePreserving (fun x:o p=> (1:a0 p)•x) ν ν
    simp only [one_smul]
    exact MeasurePreserving.id ν
  mul_mem':=by
    intro g h hg hh
    change MeasurePreserving (fun x:o p=> (g*h)•x) ν ν
    rw [show (fun x:o p=> (g*h)•x)=
      (fun x:o p=>g•x)∘ (fun x:o p=>h•x) from
        funext fun x=>mul_smul g h x]
    exact hg.comp hh
  inv_mem':=by
    intro g hg
    let a:o p→ o p:=fun x=>g•x
    let b:o p→ o p:=fun x=>g⁻¹•x
    have hn:Measurable a:=(continuous_const_smul g).measurable
    have h0:Measurable b:=(continuous_const_smul g⁻¹).measurable
    have hl:b∘a=id:=funext fun x=>by
      change g⁻¹• (g•x)=x
      rw [←mul_smul,inv_mul_cancel,one_smul]
    change MeasurePreserving b ν ν
    refine ⟨h0,?_⟩
    calc
      ν.map b=(ν.map a).map b:=by rw [hg.map_eq]
      _=ν:=by rw [Measure.map_map h0 hn,hl,Measure.map_id]
theorem dS (p:ℕ) [Fact p.Prime]
    [MeasurableSpace (o p)] [BorelSpace (o p)]
    (ν:Measure (o p))
    (hl:∀a:aQ,MeasurePreserving
      (fun x:o p=>ar p a.1 a.2 a.2.property•x) ν ν)
    (r:ℝ) (hr:0<r) (m:ℤ):
    MeasurePreserving
      (fun x:o p=>
        (((Matrix.SpecialLinearGroup.diag2 r⁻¹ (inv_ne_zero hr.ne'),1):a0 p)*
          ar p 1 1 le_rfl^m)•x) ν ν:=by
  let G:=k5 p ν
  have up:∀a:aQ,ar p a.1 a.2 a.2.property∈G:=hl
  have hg:ar p 1 1 le_rfl∈G:=up (1,⟨1,le_rfl⟩)
  have hc:∀s:ℝ,(hs:1≤ s)→
      ((Matrix.SpecialLinearGroup.diag2 s⁻¹ (inv_ne_zero (zero_lt_one.trans_le hs).ne'),1):
        a0 p)∈G:=by
    intro s hs
    have H:=up (0,⟨s,hs⟩)
    have he:ar p 0 s hs=
        ((Matrix.SpecialLinearGroup.diag2 s⁻¹ (inv_ne_zero (zero_lt_one.trans_le hs).ne'),1):
          a0 p):=by
      apply Prod.ext
      · simp [ar]
      · apply Subtype.ext
        simp [ar,Matrix.SpecialLinearGroup.diag2_coe']
        ext i j
        fin_cases i<;>fin_cases j<;>simp
    rwa [he] at H
  have h0: (((Matrix.SpecialLinearGroup.diag2 r⁻¹ (inv_ne_zero hr.ne'),1):a0 p))∈G:=by
    by_cases h:1≤r
    · exact hc r h
    · have hInv:1≤r⁻¹:=(one_le_inv₀ hr).mpr (le_of_not_ge h)
      have hh:=G.inv_mem (hc r⁻¹ hInv)
      simpa only [Prod.inv_mk,Matrix.SpecialLinearGroup.diag2_inv,inv_one,inv_inv] using hh
  exact G.mul_mem h0 (G.zpow_mem hg m)
end a1
end
section
namespace a1
open Finset
theorem jH (H:ℕ→ℕ→ℝ) (C:ℝ) (hC:0≤C)
    (h₀:∀s n,0≤H s n)
    (hl:∀s m n,H s (m+n)≤H s m+H (s+m) n)
    (h0:∀s n,H s n≤C*(n:ℝ))
    {n q:ℕ} (hq:0<q) (hM:q≤n):
    (q:ℝ)*H 0 n≤ (∑t∈range n,H t q)+2*C*(q:ℝ)^2:=by
  classical
  have full (s k:ℕ):
      H s (k*q)≤∑j∈range k,H (s+j*q) q:=by
    induction k with
    | zero=>
      simpa using h0 s 0
    | succ k ih=>
      rw [Nat.succ_mul,Finset.sum_range_succ]
      exact (hl s (k*q) q).trans (add_le_add ih le_rfl)
  let K (s:ℕ):=(n-s)/q
  have hF (s:ℕ) (hs:s<q):
      H 0 n≤ (∑j∈range (K s),H (s+j*q) q)+2*C*(q:ℝ):=by
    let r:=(n-s)%q
    have hr:r<q:=Nat.mod_lt _ hq
    have hv:s+ (K s*q+r)=n:=by
      have hh:=Nat.div_add_mod (n-s) q
      dsimp [K,r]
      rw [Nat.mul_comm ((n-s)/q) q,hh,Nat.add_sub_of_le (hs.le.trans hM)]
    have hn:=hl 0 s (K s*q+r)
    rw [hv,zero_add] at hn
    have hA:=hl s (K s*q) r
    have hR: (s:ℝ)≤q:=by exact_mod_cast hs.le
    have hN: (r:ℝ)≤q:=by exact_mod_cast hr.le
    have hz:C*(s:ℝ)+C*(r:ℝ)≤2*C*(q:ℝ):=by
      have h:=mul_le_mul_of_nonneg_left (add_le_add hR hN) hC
      linarith only [h]
    linarith only [hn,hA,h0 0 s,h0 (s+K s*q) r,full s (K s),hz]
  let T:Finset (Σ _:ℕ,ℕ):=(range q).sigma fun s=>range (K s)
  let F (a:Σ _:ℕ,ℕ):=a.1+a.2*q
  have hm (a:Σ _:ℕ,ℕ) (ha:a∈T):F a∈range n:=by
    obtain ⟨hs,hj⟩:=Finset.mem_sigma.mp ha
    have hT:=Finset.mem_range.mp hs
    have hK:=Finset.mem_range.mp hj
    have hS:=Nat.mul_lt_mul_of_pos_right hK hq
    have hdiv:K a.1*q≤n-a.1:=Nat.div_mul_le_self _ _
    dsimp [F]
    exact Finset.mem_range.mpr (by omega)
  have hinj:Set.InjOn F ↑T:=by
    intro a ha b hb he
    have hO:a.1<q:=Finset.mem_range.mp (Finset.mem_sigma.mp ha).1
    have hQ:b.1<q:=Finset.mem_range.mp (Finset.mem_sigma.mp hb).1
    have hu (u:Σ _:ℕ,ℕ) (h:u.1<q):F u%q=u.1:=by
      dsimp [F]
      rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h]
    have hE:a.1=b.1:=by
      simpa only [hu a hO,hu b hQ] using congrArg (· %q) he
    have hH:a.2=b.2:=by
      have hh:a.2*q=b.2*q:=by dsimp [F] at he;omega
      exact Nat.eq_of_mul_eq_mul_right hq hh
    exact Sigma.ext hE (heq_of_eq hH)
  have hB:
      (∑s∈range q,∑j∈range (K s),H (s+j*q) q)≤∑t∈range n,H t q:=by
    have hJ: (∑s∈range q,∑j∈range (K s),H (s+j*q) q)=
        ∑a∈T,H (F a) q:=by
      rw [Finset.sum_sigma']
    rw [hJ,←Finset.sum_image (f:=fun t=>H t q) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun t ht=>by obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp ht;exact hm a ha)
      (fun t _ _=>h₀ t q)
  calc
    _=∑_s∈range q,H 0 n:=by simp
    _≤∑s∈range q,((∑j∈range (K s),H (s+j*q) q)+2*C*(q:ℝ)):=
      sum_le_sum fun s hs=>hF s (mem_range.mp hs)
    _=(∑s∈range q,∑j∈range (K s),H (s+j*q) q)+2*C*(q:ℝ)^2:=by
      rw [sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      ring
    _≤_:=add_le_add hB le_rfl
end a1
end
section
namespace a1
open Filter Finset Function MeasureTheory Set
open scoped ENNReal Topology
variable {X ι:Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
noncomputable def a3 [Fintype ι] (cells:ι→Set X) (ν:ProbabilityMeasure X):ℝ:=
  ∑i:ι,Real.negMulLog (((ν:Measure X) (cells i)).toReal)
theorem dL [Fintype ι]
    [HasOuterApproxClosed X] (cells:ι→Set X) (ν:ProbabilityMeasure X)
    (hl:∀i,(ν:Measure X) (frontier (cells i))=0):
    ContinuousAt (a3 cells) ν:=by
  change Tendsto (fun μ:ProbabilityMeasure X=>∑i:ι,
      Real.negMulLog (((μ:Measure X) (cells i)).toReal)) (𝓝 ν) (𝓝 (a3 cells ν))
  unfold a3
  apply tendsto_finsetSum
  intro i _
  have h0:=ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (L:=𝓝 ν) tendsto_id (hl i)
  have hh:=(ENNReal.continuousAt_toReal (measure_ne_top (ν:Measure X) (cells i))).tendsto.comp h0
  exact Real.continuous_negMulLog.continuousAt.tendsto.comp hh
def a6 (f:X→X) (cells:ι→Set X) {n:ℕ} (word:Fin n→ι):Set X:=
  ⋂t:Fin n,(f^[t.val])⁻¹' cells (word t)
theorem eK (f:X→X) (hf:Continuous f) (cells:ι→Set X)
    (ν:ProbabilityMeasure X) (hl:MeasurePreserving f (ν:Measure X) (ν:Measure X))
    (h0:∀i,(ν:Measure X) (frontier (cells i))=0) {n:ℕ} (word:Fin n→ι):
    (ν:Measure X) (frontier (a6 f cells word))=0:=by
  let C (t:Fin n):Set X:=(f^[t.val])⁻¹' cells (word t)
  have hC (t:Fin n): (ν:Measure X) (frontier (C t))=0:=by
    refine measure_mono_null ((hf.iterate t.val).frontier_preimage_subset _) ?_
    have h:=hl.iterate t.val
    rw [←Measure.map_apply h.measurable isClosed_frontier.measurableSet,h.map_eq]
    exact h0 (word t)
  have hh (S:Finset (Fin n)):
      (ν:Measure X) (frontier (⋂t∈S,C t))=0:=by
    induction S using Finset.induction_on with
    | empty=>simp
    | @insert a S ha ih=>
      rw [←Finset.set_biInter_coe,Finset.coe_insert,Set.biInter_insert]
      exact null_frontier_inter (hC a) (by simpa only [Finset.set_biInter_coe] using ih)
  simpa only [a6,C,Finset.mem_univ,Set.iInter_true] using hh Finset.univ
noncomputable def an [Fintype ι] (f:X→X) (cells:ι→Set X)
    (ν:ProbabilityMeasure X):ℝ≥0∞:=
  ⨅n:ℕ,ENNReal.ofReal (a3
    (a6 f cells (n:=n+1)) ν/ (n+1:ℝ))
theorem gF [Fintype ι]
    [HasOuterApproxClosed X] (f:X→X) (hf:Continuous f) (cells:ι→Set X)
    (ν:ProbabilityMeasure X) (hh:MeasurePreserving f (ν:Measure X) (ν:Measure X))
    (h0:∀i,(ν:Measure X) (frontier (cells i))=0):
    UpperSemicontinuousAt (an f cells) ν:=by
  unfold an
  apply upperSemicontinuousAt_iInf
  intro n
  exact (ENNReal.continuous_ofReal.continuousAt.comp
    ((dL (a6 f cells) ν
      (eK f hf cells ν hh h0)).div_const _)).upperSemicontinuousAt
private theorem k3 (p q:ℝ) (hp:0≤p) (hq:0≤q)
    (hs:0<p→0<q):
    Real.negMulLog p≤-p*Real.log q+ (q-p):=by
  by_cases h:p=0
  · subst p
    simpa [Real.negMulLog] using hq
  · have h0:0<p:=lt_of_le_of_ne hp (Ne.symm h)
    have hn:=hs h0
    have hl:=Real.log_le_sub_one_of_pos (div_pos hn h0)
    rw [Real.log_div hn.ne' h0.ne'] at hl
    have hh:=mul_le_mul_of_nonneg_left hl hp
    have hr:p*(q/p-1)=q-p:=by field_simp [h0.ne']
    rw [hr] at hh
    unfold Real.negMulLog
    linarith
theorem es {α β:Type*} [Fintype α] [Fintype β]
    (p:α→β→ℝ) (hp:∀i j,0≤p i j) (h0:∑i,∑j,p i j=1):
    (∑i,∑j,Real.negMulLog (p i j))≤
      (∑i,Real.negMulLog (∑j,p i j))+∑j,Real.negMulLog (∑i,p i j):=by
  let R (i:α):=∑j,p i j
  let C (j:β):=∑i,p i j
  have hR:∑i,R i=1:=h0
  have hC:∑j,C j=1:=by rw [←h0,Finset.sum_comm]
  have ht (i:α):0≤R i:=sum_nonneg fun j _=>hp i j
  have hn (j:β):0≤C j:=sum_nonneg fun i _=>hp i j
  have hh (i:α) (j:β) (h:0<p i j):0<R i∧0<C j:=by
    refine ⟨h.trans_le ?_,h.trans_le ?_⟩
    · exact Finset.single_le_sum (fun j _=>hp i j) (Finset.mem_univ j)
    · exact Finset.single_le_sum (fun i _=>hp i j) (Finset.mem_univ i)
  have he (i:α) (j:β):
      -p i j*Real.log (R i*C j)=-(p i j)*Real.log (R i)+-(p i j)*Real.log (C j):=by
    by_cases h:p i j=0
    · simp [h]
    · obtain ⟨hr,hc⟩:=hh i j (lt_of_le_of_ne (hp i j) (Ne.symm h))
      rw [Real.log_mul hr.ne' hc.ne']
      ring
  have hl:∑i,∑j,(R i*C j)=1:=by
    simp only [←mul_sum,hC,mul_one,hR]
  have hv:
      (∑i,∑j,-(p i j)*Real.log (R i))=∑i,Real.negMulLog (R i):=by
    apply sum_congr rfl
    intro i _
    rw [←sum_mul,Finset.sum_neg_distrib]
    rfl
  have hu:
      (∑i,∑j,-(p i j)*Real.log (C j))=∑j,Real.negMulLog (C j):=by
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro j _
    rw [←sum_mul,Finset.sum_neg_distrib]
    rfl
  calc
    _≤∑i,∑j,(-p i j*Real.log (R i*C j)+(R i*C j-p i j)):=
      sum_le_sum fun i _=>sum_le_sum fun j _=>
        k3 _ _ (hp i j) (mul_nonneg (ht i) (hn j))
          (fun h=>let H:=hh i j h;mul_pos H.1 H.2)
    _=_:=by
      simp only [he,sum_add_distrib,sum_sub_distrib,hv,hu,hl,h0,sub_self,add_zero]
      rfl
theorem ki {α β:Type*} [Fintype β] (T:Finset α)
    (w:α→ℝ) (p:α→β→ℝ) (hw:∀i∈T,0≤w i)
    (h0:∑i∈T,w i=1) (hp:∀i∈T,∀j,0≤p i j):
    (∑i∈T,w i*∑j,Real.negMulLog (p i j))≤
      ∑j,Real.negMulLog (∑i∈T,w i*p i j):=by
  simp_rw [mul_sum]
  rw [Finset.sum_comm]
  apply sum_le_sum
  intro j _
  exact Real.concaveOn_negMulLog.le_map_sum hw h0 (fun i hi=>hp i hi j)
theorem e5 {Y:Type*} [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (ν:ProbabilityMeasure Y) (ε:ℝ) (hε:0<ε):
    ∃ (n:ℕ) (P:Fin n→Set Y),
      (∀x:Y, ∃! i:Fin n,x∈P i)∧
      (∀i,MeasurableSet (P i))∧
      (∀i,(ν:Measure Y) (frontier (P i))=0)∧
      ∀i x y,x∈P i→y∈P i→dist x y<ε:=by
  classical
  have H (x:Y):∃r:ℝ,0<r∧r<ε/3∧
      (ν:Measure Y) (frontier (Metric.ball x r))=0:=by
    obtain ⟨r,hr,ht⟩:=exists_null_frontier_thickening (ν:Measure Y) {x}
      (a:=0) (b:=ε/3) (by positivity)
    rw [Metric.thickening_singleton] at ht
    exact ⟨r,hr.1,hr.2,ht⟩
  choose r hA hz hn using H
  obtain ⟨S,hS⟩:=isCompact_univ.elim_finite_subcover (fun x=>Metric.ball x (r x))
    (fun _=>Metric.isOpen_ball) (by
      intro x _
      exact mem_iUnion.mpr ⟨x,Metric.mem_ball_self (hA x)⟩)
  let n:=Fintype.card ↥S
  let e:↥S≃Fin n:=Fintype.equivFin _
  let center (i:Fin n):Y:=(e.symm i).val
  let B (i:Fin n):Set Y:=Metric.ball (center i) (r (center i))
  have hB (x:Y):∃i:Fin n,x∈B i:=by
    obtain ⟨y,hy⟩:=mem_iUnion.mp (hS (Set.mem_univ x))
    obtain ⟨hJ,hK⟩:=mem_iUnion.mp hy
    refine ⟨e ⟨y,hJ⟩,?_⟩
    simpa [B,center] using hK
  let h0 (i:Fin n):Set Y:=⋃j:Fin n,⋃_:j< i,B j
  let P (i:Fin n):Set Y:=B i\h0 i
  have hl (i:Fin n) (x:Y):x∈h0 i↔∃j:Fin n,j< i∧x∈B j:=by
    simp [h0]
  have hv (T:Finset (Fin n)):
      (ν:Measure Y) (frontier (⋃j∈T,B j))=0:=by
    induction T using Finset.induction_on with
    | empty=>simp
    | @insert j T hj ih=>
      rw [←Finset.set_biUnion_coe,Finset.coe_insert,Set.biUnion_insert]
      apply measure_mono_null ((frontier_union_subset _ _).trans
        (Set.union_subset_union Set.inter_subset_left Set.inter_subset_right))
      have hh:=measure_union_le (μ:=(ν:Measure Y)) (frontier (B j))
        (frontier (⋃t∈ (T:Set (Fin n)),B t))
      rw [show (ν:Measure Y) (frontier (B j))=0 from hn _,
        show (ν:Measure Y) (frontier (⋃t∈ (T:Set (Fin n)),B t))=0 by
          simpa only [Finset.set_biUnion_coe] using ih,add_zero] at hh
      exact le_antisymm hh zero_le
  refine ⟨n,P,?_,?_,?_,?_⟩
  · intro x
    let T:=Finset.univ.filter (fun j:Fin n=>x∈B j)
    obtain ⟨j,hj⟩:=hB x
    have hT:T.Nonempty:=⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    let i:=T.min' hT
    have hi:x∈B i:=(Finset.mem_filter.mp (Finset.min'_mem T hT)).2
    have hu (j:Fin n) (hj:x∈B j):i≤j:=
      Finset.min'_le T j (mem_filter.mpr ⟨mem_univ _,hj⟩)
    refine ⟨i,⟨hi,?_⟩,?_⟩
    · intro h
      obtain ⟨k,hF,hH⟩:=(hl i x).mp h
      exact hF.not_ge (hu k hH)
    · intro j hj
      have h:=hu j hj.1
      by_contra hE
      have hij:i<j:=lt_of_le_of_ne h (Ne.symm hE)
      exact hj.2 ((hl j x).mpr ⟨i,hij,hi⟩)
  · intro i
    exact Metric.isOpen_ball.measurableSet.diff
      (MeasurableSet.iUnion fun _=>MeasurableSet.iUnion fun _=>Metric.isOpen_ball.measurableSet)
  · intro i
    have hC:h0 i=⋃j∈Finset.univ.filter (fun j:Fin n=>j< i),B j:=by
      ext x
      simp only [hl,Set.mem_iUnion,Finset.mem_filter,Finset.mem_univ,true_and]
      tauto
    change (ν:Measure Y) (frontier (B i\h0 i))=0
    rw [Set.sdiff_eq]
    exact null_frontier_inter (hn _) (by rw [frontier_compl,hC];exact hv _)
  · intro i x y hx hy
    have hM:dist x (center i)<r (center i):=hx.1
    have hN:dist y (center i)<r (center i):=hy.1
    have hd:=dist_triangle x (center i) y
    rw [dist_comm (center i) y] at hd
    linarith [hz (center i)]
noncomputable def cI (E:Finset X) (hE:E.Nonempty):
    ProbabilityMeasure X:=
  ⟨(PMF.uniformOfFinset E hE).toMeasure,inferInstance⟩
omit [TopologicalSpace X] [BorelSpace X] in
theorem g1 [Fintype ι]
    (E:Finset X) (hE:E.Nonempty) (cells:ι→Set X) (label:X→ι)
    (hh:∀i,cells i=label⁻¹' {i}) (hm:∀i,MeasurableSet (cells i))
    (hinj:Set.InjOn label ↑E):
    a3 cells (cI E hE)=Real.log (E.card:ℝ):=by
  classical
  have hc: (0:ℝ)<E.card:=by exact_mod_cast hE.card_pos
  have mass (i:ι):
      (((cI E hE:ProbabilityMeasure X):Measure X) (cells i)).toReal=
        if i∈E.image label then (E.card:ℝ)⁻¹ else 0:=by
    change ((PMF.uniformOfFinset E hE).toMeasure (cells i)).toReal=_
    rw [PMF.toMeasure_uniformOfFinset_apply hE (cells i) (hm i),ENNReal.toReal_div,ENNReal.toReal_natCast,
      ENNReal.toReal_natCast]
    by_cases hi:i∈E.image label
    · obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hi
      have h0:E.filter (fun y=>y∈cells (label x))={x}:=by
        ext y
        simp only [Finset.mem_filter,Finset.mem_singleton,hh,Set.mem_preimage,
          Set.mem_singleton_iff]
        constructor
        · intro hy
          exact hinj hy.1 hx hy.2
        · intro hy
          subst y
          exact ⟨hx,rfl⟩
      simp [hi,h0,one_div]
    · have h0:E.filter (fun y=>y∈cells i)= ∅ :=by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro y hy
        obtain ⟨hn,hl⟩:=Finset.mem_filter.mp hy
        rw [hh] at hl
        exact hi (Finset.mem_image.mpr ⟨y,hn,hl⟩)
      simp [hi,h0]
  simp only [a3,mass,apply_ite Real.negMulLog,Real.negMulLog_zero]
  rw [←Finset.sum_filter,show Finset.univ.filter (fun i:ι=>i∈E.image label)=
    E.image label by ext i;simp,Finset.sum_const,Finset.card_image_of_injOn hinj,nsmul_eq_mul]
  rw [Real.negMulLog,Real.log_inv]
  field_simp [hc.ne']
theorem h6 [Fintype ι]
    {Y:Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (f:Y→Y) (hf:Measurable f) (cells:ι→Set Y)
    (h0:∀x:Y, ∃! i:ι,x∈cells i) (hm:∀i,MeasurableSet (cells i))
    {ε:ℝ} (hd:∀i x y,x∈cells i→y∈cells i→dist x y<ε)
    (n:ℕ) (E:Finset Y) (hE:E.Nonempty)
    (hn:∀x∈E,∀y∈E,x≠y→
      ∃t:Fin n,ε≤dist ((f^[t.val]) x) ((f^[t.val]) y)):
    a3 (a6 f cells (n:=n)) (cI E hE)=
      Real.log (E.card:ℝ):=by
  classical
  let label (x:Y):ι:=Classical.choose (h0 x)
  have hl (x:Y):x∈cells (label x):=(Classical.choose_spec (h0 x)).1
  let name (x:Y) (t:Fin n):ι:=label ((f^[t.val]) x)
  apply g1 E hE (a6 f cells) name
  · intro w
    ext x
    simp only [a6,Set.mem_iInter,Set.mem_preimage,Set.mem_singleton_iff]
    constructor
    · intro hx
      funext t
      exact ((Classical.choose_spec (h0 ((f^[t.val]) x))).2 _ (hx t)).symm
    · rintro rfl
      exact fun t=>hl _
  · intro w
    exact MeasurableSet.iInter fun t=> (hf.iterate t.val) (hm (w t))
  · intro x hx y hy he
    by_contra hr
    obtain ⟨t,ht⟩:=hn x hx y hy hr
    have hh: (f^[t.val]) y∈cells (name y t):=hl ((f^[t.val]) y)
    rw [←congrFun he t] at hh
    have H:=hd (name x t) _ _ (hl ((f^[t.val]) x)) hh
    exact H.not_ge ht
omit [TopologicalSpace X] [BorelSpace X] in
private theorem bR {β:Type*} [Fintype β]
    (μ:Measure X) (Q:β→Set X) (hQ:∀x:X, ∃! j:β,x∈Q j)
    (hh:∀j,MeasurableSet (Q j)) (A:Set X) (hA:MeasurableSet A):
    ∑j:β,μ (A∩Q j)=μ A:=by
  have h0:Pairwise (Disjoint on (fun j=>A∩Q j)):=by
    intro i j hl
    refine Set.disjoint_left.mpr fun x hi hj=> ?_
    exact hl ((hQ x).unique hi.2 hj.2)
  have he: (⋃j:β,A∩Q j)=A:=by
    ext x
    simp only [Set.mem_iUnion,Set.mem_inter_iff]
    constructor
    · rintro ⟨_,hx,_⟩
      exact hx
    · intro hx
      obtain ⟨j,hj,_⟩:=hQ x
      exact ⟨j,hx,hj⟩
  calc
    ∑j:β,μ (A∩Q j)=∑' j:β,μ (A∩Q j):=(tsum_fintype _).symm
    _=μ (⋃j:β,A∩Q j):=(measure_iUnion h0 fun j=>hA.inter (hh j)).symm
    _=μ A:=congrArg μ he
omit [TopologicalSpace X] [BorelSpace X] in
theorem eM {α β:Type*} [Fintype α] [Fintype β]
    (ν:ProbabilityMeasure X) (P:α→Set X) (Q:β→Set X)
    (hP:∀x:X, ∃! i:α,x∈P i) (hQ:∀x:X, ∃! j:β,x∈Q j)
    (h0:∀i,MeasurableSet (P i)) (hh:∀j,MeasurableSet (Q j)):
    a3 (fun a:α×β=>P a.1∩Q a.2) ν≤
      a3 P ν+a3 Q ν:=by
  let μ:Measure X:=ν
  let p (i:α) (j:β):=(μ (P i∩Q j)).toReal
  have hr (i:α):∑j,p i j=(μ (P i)).toReal:=by
    dsimp [p]
    rw [←ENNReal.toReal_sum (fun j _=>measure_ne_top μ (P i∩Q j))]
    rw [bR μ Q hQ hh (P i) (h0 i)]
  have hc (j:β):∑i,p i j=(μ (Q j)).toReal:=by
    simp only [p,Set.inter_comm (P _) (Q j)]
    rw [←ENNReal.toReal_sum (fun i _=>measure_ne_top μ (Q j∩P i))]
    rw [bR μ P hP h0 (Q j) (hh j)]
  have hl:∑i,∑j,p i j=1:=by
    simp_rw [hr]
    rw [←ENNReal.toReal_sum (fun i _=>measure_ne_top μ (P i))]
    have h:=bR μ P hP h0 univ MeasurableSet.univ
    simp only [Set.univ_inter,measure_univ] at h
    rw [h,ENNReal.toReal_one]
  simpa only [a3,Fintype.sum_prod_type,hr,hc,p,μ] using
    es p (fun _ _=>ENNReal.toReal_nonneg) hl
omit [TopologicalSpace X] [BorelSpace X] in
theorem cn [Fintype ι] (ν:ProbabilityMeasure X)
    (P:ι→Set X):0≤a3 P ν:=by
  apply Finset.sum_nonneg
  intro i _
  apply Real.negMulLog_nonneg ENNReal.toReal_nonneg
  have h: (ν:Measure X) (P i)≤1:=
    (measure_mono (subset_univ _)).trans_eq (measure_univ (μ:=(ν:Measure X)))
  simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top h
omit [TopologicalSpace X] [BorelSpace X] in
theorem cx [Fintype ι] [Nonempty ι]
    (ν:ProbabilityMeasure X) (P:ι→Set X)
    (hP:∀x:X, ∃! i:ι,x∈P i) (hm:∀i,MeasurableSet (P i)):
    a3 P ν≤Real.log (Fintype.card ι:ℝ):=by
  let k:=(Fintype.card ι:ℝ)
  have hk:0<k:=Nat.cast_pos.mpr Fintype.card_pos
  let μ:Measure X:=ν
  let p (i:ι):=(μ (P i)).toReal
  have h0:∑i,p i=1:=by
    have h:=bR μ P hP hm univ MeasurableSet.univ
    simp only [Set.univ_inter,measure_univ] at h
    dsimp [p]
    rw [←ENNReal.toReal_sum (fun i _=>measure_ne_top μ (P i)),h,ENNReal.toReal_one]
  have h:=Real.concaveOn_negMulLog.le_map_sum
    (t:=(Finset.univ:Finset ι)) (w:=fun _=>k⁻¹) (p:=p)
    (fun _ _=>inv_nonneg.mpr hk.le)
    (by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul];exact mul_inv_cancel₀ hk.ne')
    (fun i _=>ENNReal.toReal_nonneg (a:=μ (P i)))
  simp only [smul_eq_mul,←Finset.mul_sum,h0,mul_one] at h
  have hh:Real.negMulLog (k⁻¹)=k⁻¹*Real.log k:=by
    rw [Real.negMulLog,Real.log_inv,neg_mul_neg]
  rw [hh] at h
  exact le_of_mul_le_mul_left h (inv_pos.mpr hk)
omit [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem bh (f:X→X) (P:ι→Set X)
    (hP:∀x:X, ∃! i:ι,x∈P i) (n:ℕ) (x:X):
    ∃! w:Fin n→ι,x∈a6 f P w:=by
  classical
  let label (t:Fin n):=Classical.choose (hP ((f^[t.val]) x))
  exact ⟨label,Set.mem_iInter.mpr fun t=> (Classical.choose_spec (hP _)).1,
    fun w hw=>funext fun t=> (Classical.choose_spec (hP _)).2 (w t) (Set.mem_iInter.mp hw t)⟩
omit [TopologicalSpace X] [BorelSpace X] in
theorem aT (f:X→X) (hf:Measurable f) (P:ι→Set X)
    (hm:∀i,MeasurableSet (P i)) {n:ℕ} (w:Fin n→ι):
    MeasurableSet (a6 f P w):=
  MeasurableSet.iInter fun t=> (hf.iterate t.val) (hm (w t))
omit [TopologicalSpace X] [BorelSpace X] in
theorem db [Fintype ι]
    (ν:ProbabilityMeasure X) (f:X→X) (hf:Measurable f) (P:ι→Set X)
    (hP:∀x:X, ∃! i:ι,x∈P i) (hm:∀i,MeasurableSet (P i)) (m n:ℕ):
    a3 (a6 f P (n:=m+n)) ν≤
      a3 (a6 f P (n:=m)) ν+
        a3 (a6 f P (n:=n)) (ν.map (hf.iterate m).aemeasurable):=by
  classical
  let A:=a6 f P (n:=m)
  let B (w:Fin n→ι):=f^[m]⁻¹' a6 f P w
  have hA:=bh f P hP m
  have hB (x:X): ∃! w,x∈B w:=bh f P hP n ((f^[m]) x)
  have ht:=aT f hf P hm (n:=m)
  have hu (w:Fin n→ι):MeasurableSet (B w):=
    (hf.iterate m) (aT f hf P hm w)
  have h0:=eM ν A B hA hB ht hu
  have hh (a: (Fin m→ι)× (Fin n→ι)):
      a6 f P (Fin.appendEquiv m n a)=A a.1∩B a.2:=by
    ext x
    simp only [A,B,Set.mem_inter_iff,a6,Set.mem_iInter,Set.mem_preimage]
    constructor
    · intro h
      refine ⟨fun i=> ?_,fun j=> ?_⟩
      · simpa only [Fin.appendEquiv,Equiv.coe_fn_mk,Fin.append_left,Fin.val_castAdd] using
          h (Fin.castAdd n i)
      · simpa only [Fin.appendEquiv,Equiv.coe_fn_mk,Fin.append_right,Fin.val_natAdd,
          Nat.add_comm m,Function.iterate_add_apply] using h (Fin.natAdd m j)
    · rintro ⟨hl,hr⟩
      refine Fin.addCases (fun i=> ?_) (fun j=> ?_)
      · simpa only [Fin.appendEquiv,Equiv.coe_fn_mk,Fin.append_left,Fin.val_castAdd] using hl i
      · simpa only [Fin.appendEquiv,Equiv.coe_fn_mk,Fin.append_right,Fin.val_natAdd,
          Nat.add_comm m,Function.iterate_add_apply] using hr j
  have hsum:a3 (fun a: (Fin m→ι)× (Fin n→ι)=>A a.1∩B a.2) ν=
      a3 (a6 f P (n:=m+n)) ν:=by
    unfold a3
    simp_rw [←hh]
    exact Equiv.sum_comp (Fin.appendEquiv m n)
      (fun w=>Real.negMulLog (((ν:Measure X) (a6 f P w)).toReal))
  have hn:a3 B ν=
      a3 (a6 f P (n:=n)) (ν.map (hf.iterate m).aemeasurable):=by
    unfold a3
    congr with w
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply (hf.iterate m)
      (aT f hf P hm w)]
  rwa [hsum,hn] at h0
end a1
end
section
namespace a1
open Filter Finset Function MeasureTheory Set
open scoped ENNReal SetRel Topology Uniformity
variable {X ι:Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
private theorem kt [Fintype ι] (f:C(X,X))
    (ν:ProbabilityMeasure X) (n:ℕ) (Q:ι→Set X):
    ((n+1:ℕ):ℝ)⁻¹*∑t∈range (n+1),a3 Q (aA f ν t)≤
      a3 Q (aF f ν n):=by
  let k:=((n+1:ℕ):ℝ)
  have hk:0<k:=Nat.cast_pos.mpr (Nat.succ_pos n)
  let p (t:ℕ) (i:ι):=((aA f ν t:Measure X) (Q i)).toReal
  have h0 (i:ι): ((aF f ν n:Measure X) (Q i)).toReal=
      ∑t∈range (n+1),k⁻¹*p t i:=by
    change ((((n+1:ℕ):ℝ≥0∞)⁻¹•∑t∈range (n+1),
      (aA f ν t:Measure X)) (Q i)).toReal=_
    rw [Measure.smul_apply,Measure.finsetSum_apply]
    simp only [smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast]
    rw [ENNReal.toReal_sum (fun t _=>measure_ne_top (aA f ν t:Measure X) (Q i)),
      Finset.mul_sum]
  have h:=ki (range (n+1)) (fun _=>k⁻¹) p
    (fun _ _=>inv_nonneg.mpr hk.le)
    (by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul];exact mul_inv_cancel₀ hk.ne')
    (fun _ _ _=>ENNReal.toReal_nonneg)
  simpa only [←h0,←Finset.mul_sum,a3,k,p] using h
private theorem kY (f:C(X,X)) (ν:ProbabilityMeasure X) (s m:ℕ):
    (aA f ν s).map (f.continuous.iterate m).measurable.aemeasurable=
      aA f ν (s+m):=by
  apply Subtype.ext
  change (((ν:Measure X).map (f:X→X)^[s]).map (f:X→X)^[m])=
    (ν:Measure X).map (f:X→X)^[s+m]
  rw [Measure.map_map (f.continuous.iterate m).measurable (f.continuous.iterate s).measurable,
    Nat.add_comm s m,Function.iterate_add]
private theorem iV [Fintype ι] [Nonempty ι]
    (f:C(X,X)) (ν:ProbabilityMeasure X) (P:ι→Set X)
    (hP:∀x:X, ∃! i:ι,x∈P i) (hm:∀i,MeasurableSet (P i))
    (n q:ℕ) (hq:0<q) (hn:q≤n+1):
    (q:ℝ)*a3 (a6 f P (n:=n+1)) ν≤
      ((n+1:ℕ):ℝ)*a3 (a6 f P (n:=q)) (aF f ν n)+
        2*Real.log (Fintype.card ι:ℝ)* (q:ℝ)^2:=by
  classical
  let H (s j:ℕ):=a3 (a6 f P (n:=j)) (aA f ν s)
  let C:=Real.log (Fintype.card ι:ℝ)
  have hC:0≤C:=Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  have h₀ (s j:ℕ):0≤H s j:=cn _ _
  have hl (s m j:ℕ):H s (m+j)≤H s m+H (s+m) j:=by
    simpa only [H,kY] using
      db (aA f ν s) f f.continuous.measurable P hP hm m j
  have hbound (s j:ℕ):H s j≤C* (j:ℝ):=by
    have h:=cx (aA f ν s) (a6 f P (n:=j))
      (bh f P hP j) (aT f f.continuous.measurable P hm)
    rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow,mul_comm] at h
    exact h
  have hc:=kt f ν n (a6 f P (n:=q))
  have h0: (0:ℝ)< ((n+1:ℕ):ℝ):=Nat.cast_pos.mpr (Nat.succ_pos n)
  have hs: (∑t∈range (n+1),H t q)≤
      ((n+1:ℕ):ℝ)*a3 (a6 f P (n:=q)) (aF f ν n):=by
    have h:=mul_le_mul_of_nonneg_left hc h0.le
    rw [←mul_assoc,mul_inv_cancel₀ h0.ne',one_mul] at h
    exact h
  have hh:aA f ν 0=ν:=by
    apply Subtype.ext
    simp [aA]
  have h:=(jH H C hC h₀ hl hbound hq hn).trans
    (add_le_add hs le_rfl)
  simpa only [H,hh,C] using h
theorem gf
    {Y:Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (f:C(Y,Y)) (ε c:ℝ) (hε:0<ε) (E:ℕ→Finset Y)
    (hh:∀n:ℕ,(E n).Nonempty)
    (hA:∃ᶠ n in atTop,
      c* ((n+1:ℕ):ℝ)≤Real.log ((E n).card:ℝ)∧
        ∀x∈E n,∀y∈E n,x≠y→
          ∃t:Fin (n+1),ε≤dist (((f:Y→Y)^[t.val]) x) (((f:Y→Y)^[t.val]) y)):
    ∃ (μ:ProbabilityMeasure Y) (k:ℕ) (P:Fin k→Set Y),
      MeasurePreserving f (μ:Measure Y) (μ:Measure Y)∧
      (∀x:Y, ∃! i:Fin k,x∈P i)∧ (∀i,MeasurableSet (P i))∧
      (∀i,(μ:Measure Y) (frontier (P i))=0)∧
      ENNReal.ofReal c≤an f P μ:=by
  classical
  let ν (n:ℕ):=cI (E n) (hh n)
  let μs (n:ℕ):=aF f (ν n) n
  let G:={n:ℕ | c* ((n+1:ℕ):ℝ)≤Real.log ((E n).card:ℝ)∧
    ∀x∈E n,∀y∈E n,x≠y→
      ∃t:Fin (n+1),ε≤dist (((f:Y→Y)^[t.val]) x) (((f:Y→Y)^[t.val]) y)}
  let L:Filter ℕ:=atTop⊓𝓟 G
  let _:NeBot L:=frequently_mem_iff_neBot.mp hA
  obtain ⟨μ,_,hz⟩:=(isCompact_univ (X:=ProbabilityMeasure Y)).exists_mapClusterPt
    (u:=μs) (f:=L) (by simp)
  obtain ⟨U,hU,hr⟩:=mapClusterPt_iff_ultrafilter.mp hz
  have h0: (U:Filter ℕ)≤atTop:=hU.trans inf_le_left
  have hB:∀ᶠ n in U,n∈G:=
    (Filter.le_principal_iff.mp (hU.trans inf_le_right))
  have hinv:=eU f ν μ h0 hr
  have ht:MeasurePreserving f (μ:Measure Y) (μ:Measure Y):=
    ⟨f.continuous.measurable,congrArg Subtype.val hinv⟩
  obtain ⟨k,P,hP,hm,hl,hH⟩:=e5 μ ε hε
  have :Nonempty (Fin k):=by
    obtain ⟨x,hx⟩:=hh 0
    obtain ⟨i,hi,hu⟩:=hP x
    exact ⟨i⟩
  refine ⟨μ,k,P,ht,hP,hm,hl,?_⟩
  unfold an
  apply le_iInf
  intro j
  let q:=j+1
  have hq: (0:ℝ)< (q:ℝ):=Nat.cast_pos.mpr (Nat.succ_pos j)
  have hE: (q:ℝ)=(j:ℝ)+1:=by simp [q]
  apply ENNReal.ofReal_le_ofReal
  rw [←hE]
  apply (le_div_iff₀ hq).2
  let C:=2*Real.log (Fintype.card (Fin k):ℝ)* (q:ℝ)^2
  let H:=a3 (a6 f P (n:=q))
  have hF:Tendsto (H∘μs) U (𝓝 (H μ)):=
    (dL (a6 f P) μ
      (eK f f.continuous P μ ht hl)).tendsto.comp hr
  have hJ:Tendsto (fun n:ℕ=>C* (((n+1:ℕ):ℝ)⁻¹)) U (𝓝 0):=by
    have hK:Tendsto (fun n:ℕ=> ((n+1:ℕ):ℝ)) atTop atTop:=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_apply,mul_zero] using
      ((tendsto_inv_atTop_zero.comp hK).const_mul C).mono_left h0
  have hv:Tendsto (fun n=>H (μs n)+C* (((n+1:ℕ):ℝ)⁻¹)) U (𝓝 (H μ)):=by
    simpa only [add_zero,Function.comp_apply] using hF.add hJ
  apply ge_of_tendsto hv
  have hC:∀ᶠ n:ℕ in U,q≤n+1:=
    (eventually_ge_atTop q).mono (by intro n hn;omega) |>.filter_mono h0
  filter_upwards [hB,hC] with n hn hM
  change c* ((n+1:ℕ):ℝ)≤Real.log ((E n).card:ℝ)∧_ at hn
  have he:=h6 f f.continuous.measurable P
    hP hm hH (n+1) (E n) (hh n) hn.2
  have h:=iV f (ν n) P hP hm n q (Nat.succ_pos j) hM
  change a3 (a6 f P (n:=n+1)) (ν n)=_ at he
  rw [he] at h
  have hk: (0:ℝ)< ((n+1:ℕ):ℝ):=Nat.cast_pos.mpr (Nat.succ_pos n)
  apply le_of_mul_le_mul_right _ hk
  calc
    (c* (q:ℝ))* ((n+1:ℕ):ℝ)=(q:ℝ)* (c* ((n+1:ℕ):ℝ)):=by ring
    _≤ (q:ℝ)*Real.log ((E n).card:ℝ):=mul_le_mul_of_nonneg_left hn.1 hq.le
    _≤ ((n+1:ℕ):ℝ)*H (μs n)+C:=h
    _=(H (μs n)+C* (((n+1:ℕ):ℝ)⁻¹))* ((n+1:ℕ):ℝ):=by
      field_simp [hk.ne']
theorem gP
    {Y:Type*} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    [MeasurableSpace Y] [BorelSpace Y] (f:C(Y,Y)) (c:ℝ)
    (hh: (c:EReal)<Dynamics.coverEntropy f (univ:Set Y)):
    ∃ (μ:ProbabilityMeasure Y) (k:ℕ) (P:Fin k→Set Y),
      MeasurePreserving f (μ:Measure Y) (μ:Measure Y)∧
      (∀x:Y, ∃! i:Fin k,x∈P i)∧ (∀i,MeasurableSet (P i))∧
      (∀i,(μ:Measure Y) (frontier (P i))=0)∧
      ENNReal.ofReal c≤an f P μ:=by
  classical
  open Dynamics in
  rw [coverEntropy_eq_iSup_basis_netEntropyEntourage Metric.uniformity_basis_dist] at hh
  obtain ⟨ε,hε⟩:=lt_iSup_iff.mp hh
  obtain ⟨h0,ht⟩:=lt_iSup_iff.mp hε
  let W:SetRel Y Y:={z | dist z.1 z.2<ε}
  have hW:W∈𝓤 Y:=Metric.dist_mem_uniformity h0
  have hv (n:ℕ):=(Dynamics.netMaxcard_finite_iff f univ W n).mp
    ((Dynamics.netMaxcard_le_coverMincard (U:=W) f univ n).trans_lt
      (Dynamics.coverMincard_finite_of_isCompact_invariant isCompact_univ
        (fun _ _=>mem_univ _) hW n))
  choose E hE hl using hv
  have hr (n:ℕ): (E n).Nonempty:=by
    rw [←Finset.card_pos]
    have h:=(Dynamics.one_le_netMaxcard_iff f univ W n).mpr univ_nonempty
    rw [←hl n] at h
    exact_mod_cast h
  have hz (n:ℕ):∀x∈E n,∀y∈E n,x≠y→
      ∃t:Fin n,ε≤dist (((f:Y→Y)^[t.val]) x) (((f:Y→Y)^[t.val]) y):=by
    intro x hx y hy hA
    by_contra! hclose
    refine (Set.disjoint_left.mp ((hE n).2 hx hy hA)) (a:=y) ?_ ?_
    · exact Dynamics.mem_dynEntourage.mpr fun j hj=>hclose ⟨j,hj⟩
    · exact Dynamics.mem_dynEntourage.mpr fun _ _=>by simpa [W] using h0
  have hu:∃ᶠ n:ℕ in atTop,Real.exp (c* (n:ℝ))≤ ((E n).card:ℝ):=by
    have h:=ExpGrowth.frequently_exp_le (show (c:EReal)<Dynamics.netEntropyEntourage f univ W
      from ht)
    refine h.mono fun n hn=> ?_
    change EReal.exp ((c:EReal)* (n:EReal))≤
      (Dynamics.netMaxcard f univ W n:ℝ≥0∞) at hn
    rw [←hl n,ENat.toENNReal_coe,←ENNReal.ofReal_natCast,←EReal.coe_natCast,
      ←EReal.coe_mul,EReal.exp_coe] at hn
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hn
  apply gf f ε c h0 (fun n=>E (n+1)) (fun n=>hr (n+1))
  apply frequently_atTop.mpr
  intro N
  obtain ⟨n,hN,hn⟩:=frequently_atTop.mp hu (N+1)
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (show 1≤n by omega)
  have heq:1+j=j+1:=Nat.add_comm _ _
  rw [heq] at hN hn
  refine ⟨j,by omega, ?_,hz (j+1)⟩
  have h:=(Real.log_le_log_iff (Real.exp_pos _) (Nat.cast_pos.mpr (Finset.card_pos.mpr (hr _)))).mpr hn
  rwa [Real.log_exp] at h
end a1
end
section
namespace a1
open Set MeasureTheory TopologicalSpace
open a9 av af
open scoped ENNReal
local instance (p:ℕ) [Fact p.Prime]:T2Space (o p):=sliceQuotient_t2Space p
noncomputable def bb:aQ:=
  ⟨0,Real.exp 1,Real.one_le_exp_iff.mpr zero_le_one⟩
theorem dd (p:ℕ) [Fact p.Prime] (K:Set (o p)):
    (aN p K bb:aa p K→aa p K)=
      b7 p (aa p K) (bC p K):=by
  funext x
  apply Subtype.ext
  change ar p 0 (Real.exp 1) _•x.val=a2 p 1•x.val
  have h:=dm p 1
  push_cast at h
  rw [h]
theorem fN (p:ℕ) [Fact p.Prime]
    (K:Set (o p)) (hK:IsCompact K)
    [MeasurableSpace (aa p K)] [BorelSpace (aa p K)]
    (h0:0<c6 p (aa p K)
      (b9 p K hK) (bC p K)):
    ∃ (μ:ProbabilityMeasure (aa p K)) (k:ℕ) (P:Fin k→Set (aa p K)),
      MeasurePreserving (aN p K bb) (μ:Measure _) (μ:Measure _)∧
      (∀x:aa p K, ∃! i:Fin k,x∈P i)∧ (∀i,MeasurableSet (P i))∧
      (∀i,(μ:Measure _) (frontier (P i))=0)∧
      0<an (aN p K bb) P μ:=by
  let Y:=aa p K
  let hC:IsCompact (aa p K):=b9 p K hK
  let :CompactSpace Y:=isCompact_iff_compactSpace.mp hC
  let :MetrizableSpace Y:=cK p K hK
  let D:MetricSpace Y:=TopologicalSpace.metrizableSpaceMetric Y
  let :MetricSpace Y:=D
  let f:=aN p K bb
  have hl:c6 p (aa p K) hC (bC p K)=
      Dynamics.coverEntropy f (univ:Set Y):=by
    unfold c6
    rw [←dd p K]
    have hU: (uniformSpaceOfCompactR1:UniformSpace Y)=D.toUniformSpace:=
      unique_uniformity_of_compact rfl rfl
    exact congrArg (fun U:UniformSpace Y=>@Dynamics.coverEntropy Y U f univ) hU
  rw [hl] at h0
  have :Nonempty Y:=by
    by_contra! h
    have hu: (univ:Set Y)= ∅ :=by
      ext y
      exact (h.false y).elim
    rw [hu,Dynamics.coverEntropy_empty] at h0
    exact not_lt_bot h0
  obtain ⟨c,hc,hh⟩:=EReal.exists_between_coe_real h0
  obtain ⟨μ,k,P,ht,hP,hm,hn,hr⟩:=gP f c hh
  refine ⟨μ,k,P,ht,hP,hm,hn,?_⟩
  exact (ENNReal.ofReal_pos.mpr (EReal.coe_pos.mp hc)).trans_le hr
end a1
end
section
namespace a1
open Filter Function MeasureTheory Set
open scoped ENNReal Topology
theorem fo {x y:ℝ} (hx:0≤x) (hy:0≤y):
    Real.negMulLog (x+y)≤Real.negMulLog x+Real.negMulLog y:=by
  obtain rfl | h0:=hx.eq_or_lt
  · simp
  obtain rfl | hh:=hy.eq_or_lt
  · simp
  unfold Real.negMulLog
  rw [neg_add,add_mul]
  exact add_le_add
    (mul_le_mul_of_nonpos_left (Real.log_le_log h0 (le_add_of_nonneg_right hy)) (by linarith))
    (mul_le_mul_of_nonpos_left (Real.log_le_log hh (le_add_of_nonneg_left hx)) (by linarith))
private theorem js {ι:Type*} [Fintype ι]
    (a b:ℝ) (ha:0≤a) (hb:0≤b) (hab:a+b=1)
    (p q:ι→ℝ) (hp:∀i,0≤p i) (hq:∀i,0≤q i)
    (h0:∑i,p i=1) (hh:∑i,q i=1):
    a*(∑i,Real.negMulLog (p i))+b*(∑i,Real.negMulLog (q i))≤
      (∑i,Real.negMulLog (a*p i+b*q i))∧
    (∑i,Real.negMulLog (a*p i+b*q i))≤
      a*(∑i,Real.negMulLog (p i))+b*(∑i,Real.negMulLog (q i))+
        (Real.negMulLog a+Real.negMulLog b):=by
  constructor
  · rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _=>
      Real.concaveOn_negMulLog.2 (hp i) (hq i) ha hb hab
  · calc
      (∑i,Real.negMulLog (a*p i+b*q i))≤
          ∑i,(Real.negMulLog (a*p i)+Real.negMulLog (b*q i)):=
        Finset.sum_le_sum fun i _=>fo (mul_nonneg ha (hp i)) (mul_nonneg hb (hq i))
      _=_:=by
        simp only [Real.negMulLog_mul,Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,
          h0,hh,one_mul]
        ring
variable {X ι:Type*} [MeasurableSpace X]
noncomputable def aX (a b:ℝ) (ha:0≤a) (hb:0≤b) (hab:a+b=1)
    (μ ν:ProbabilityMeasure X):ProbabilityMeasure X:=
  ⟨ENNReal.ofReal a• (μ:Measure X)+ENNReal.ofReal b• (ν:Measure X),⟨by
    simp only [Measure.add_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
    rw [←ENNReal.ofReal_add ha hb,hab,ENNReal.ofReal_one]⟩⟩
theorem e9
    (a b:ℝ) (ha:0≤a) (hb:0≤b) (hab:a+b=1)
    {μ ν:ProbabilityMeasure X} {f:X→X}
    (h0:MeasurePreserving f (μ:Measure X) μ) (hh:MeasurePreserving f (ν:Measure X) ν):
    MeasurePreserving f (aX a b ha hb hab μ ν:Measure X)
      (aX a b ha hb hab μ ν:Measure X):=
  (h0.smul_measure _).add_measure (hh.smul_measure _)
private theorem ff [Fintype ι] (ν:ProbabilityMeasure X) (P:ι→Set X)
    (hP:∀x:X, ∃! i:ι,x∈P i) (hm:∀i,MeasurableSet (P i)):
    ∑i,(((ν:Measure X) (P i)).toReal)=1:=by
  have hh:Pairwise (Disjoint on P):=by
    intro i j hij
    exact Set.disjoint_left.mpr fun x hi hj=>hij ((hP x).unique hi hj)
  have h0: (⋃i,P i)=univ:=
    eq_univ_of_forall fun x=>mem_iUnion.mpr ⟨(hP x).choose,(hP x).choose_spec.1⟩
  rw [←ENNReal.toReal_sum (fun i _=>measure_ne_top (ν:Measure X) (P i))]
  have h:=measure_iUnion (μ:=(ν:Measure X)) hh hm
  rw [h0,measure_univ,tsum_fintype] at h
  rw [←h,ENNReal.toReal_one]
theorem gw [Fintype ι]
    (a b:ℝ) (ha:0≤a) (hb:0≤b) (hab:a+b=1)
    (μ ν:ProbabilityMeasure X) (P:ι→Set X)
    (hP:∀x:X, ∃! i:ι,x∈P i) (hm:∀i,MeasurableSet (P i)):
    a*a3 P μ+b*a3 P ν≤
      a3 P (aX a b ha hb hab μ ν)∧
    a3 P (aX a b ha hb hab μ ν)≤
      a*a3 P μ+b*a3 P ν+ (Real.negMulLog a+Real.negMulLog b):=by
  let p (i:ι):=((μ:Measure X) (P i)).toReal
  let q (i:ι):=((ν:Measure X) (P i)).toReal
  have h0 (i:ι): (((aX a b ha hb hab μ ν:ProbabilityMeasure X):
        Measure X) (P i)).toReal=a*p i+b*q i:=by
    change ( (ENNReal.ofReal a• (μ:Measure X)+ENNReal.ofReal b• (ν:Measure X)) (P i)).toReal=_
    rw [Measure.add_apply,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
    simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb,p,q]
  simpa only [a3,h0,p,q] using js a b ha hb hab p q
    (fun _=>ENNReal.toReal_nonneg) (fun _=>ENNReal.toReal_nonneg)
    (ff μ P hP hm) (ff ν P hP hm)
theorem bL [Fintype ι]
    (f:X→X) (P:ι→Set X) (ν:ProbabilityMeasure X)
    (hl:MeasurePreserving f (ν:Measure X) ν)
    (hP:∀x:X, ∃! i:ι,x∈P i) (hm:∀i,MeasurableSet (P i)):
    ∃ℓ:ℝ,0≤ℓ∧an f P ν=ENNReal.ofReal ℓ∧
      Tendsto (fun n:ℕ=>a3 (a6 f P (n:=n+1)) ν/
        ((n+1:ℕ):ℝ)) atTop (𝓝 ℓ):=by
  let u (n:ℕ):=a3 (a6 f P (n:=n)) ν
  have h0:Subadditive u:=by
    intro m n
    have h:=db ν f hl.measurable P hP hm m n
    have he:ν.map (hl.measurable.iterate m).aemeasurable=ν:=by
      apply Subtype.ext
      exact (hl.iterate m).map_eq
    rwa [he] at h
  have hn:BddBelow (range fun n:ℕ=>u n/n):=by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact div_nonneg (cn ν _) (Nat.cast_nonneg n)
  have hh:Tendsto (fun n:ℕ=>u (n+1)/ ((n+1:ℕ):ℝ)) atTop (𝓝 h0.lim):=
    (h0.tendsto_lim hn).comp (tendsto_add_atTop_nat 1)
  have hr:0≤h0.lim:=
    ge_of_tendsto' hh (fun n=>div_nonneg (cn ν _) (Nat.cast_nonneg (n+1)))
  refine ⟨h0.lim,hr,?_,hh⟩
  have ht:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp hh
  unfold an
  apply le_antisymm
  · apply ge_of_tendsto' ht
    intro n
    simpa only [u,Function.comp_apply,Nat.cast_add,Nat.cast_one] using
      (iInf_le (fun n:ℕ=>ENNReal.ofReal (u (n+1)/ (n+1:ℝ))) n)
  · apply le_iInf
    intro n
    have h:=h0.lim_le_div hn (n:=n+1) (Nat.succ_ne_zero n)
    exact ENNReal.ofReal_le_ofReal (by simpa only [u,Nat.cast_add,Nat.cast_one] using h)
theorem d8 [Fintype ι]
    (f:X→X) (P:ι→Set X) (ν:ProbabilityMeasure X)
    (h0:MeasurePreserving f (ν:Measure X) ν)
    (hP:∀x:X, ∃! i:ι,x∈P i) (hm:∀i,MeasurableSet (P i)):
    an f P ν≠∞:=by
  obtain ⟨_,_,h,_⟩:=bL f P ν h0 hP hm
  rw [h]
  exact ENNReal.ofReal_ne_top
theorem dU [Fintype ι] (f:X→X)
    (a b:ℝ) (ha:0≤a) (hb:0≤b) (hab:a+b=1)
    (μ ν:ProbabilityMeasure X)
    (h0:MeasurePreserving f (μ:Measure X) μ) (hz:MeasurePreserving f (ν:Measure X) ν)
    (P:ι→Set X) (hP:∀x:X, ∃! i:ι,x∈P i) (hm:∀i,MeasurableSet (P i)):
    an f P (aX a b ha hb hab μ ν)=
      ENNReal.ofReal (a*(an f P μ).toReal+b*(an f P ν).toReal):=by
  let M:=aX a b ha hb hab μ ν
  have hM:MeasurePreserving f (M:Measure X) M:=
    e9 a b ha hb hab h0 hz
  obtain ⟨u,hF,hu,hE⟩:=bL f P μ h0 hP hm
  obtain ⟨v,hJ,hv,hH⟩:=bL f P ν hz hP hm
  obtain ⟨w,_,hw,hr⟩:=bL f P M hM hP hm
  let W:=(Real.negMulLog a+Real.negMulLog b)
  let R (ρ:ProbabilityMeasure X) (n:ℕ):=
    a3 (a6 f P (n:=n+1)) ρ/ ((n+1:ℕ):ℝ)
  have hn (n:ℕ):
      a*R μ n+b*R ν n≤R M n∧
      R M n≤a*R μ n+b*R ν n+W/((n+1:ℕ):ℝ):=by
    have hp: (0:ℝ)< ((n+1:ℕ):ℝ):=Nat.cast_pos.mpr (Nat.succ_pos n)
    obtain ⟨hl,hh⟩:=gw a b ha hb hab μ ν
      (a6 f P) (bh f P hP (n+1))
      (aT f h0.measurable P hm)
    constructor
    · simpa only [add_div,mul_div_assoc,M,R] using div_le_div_of_nonneg_right hl hp.le
    · simpa only [add_div,mul_div_assoc,M,R,W] using div_le_div_of_nonneg_right hh hp.le
  have ht:=(hE.const_mul a).add (hH.const_mul b)
  have hA:Tendsto (fun n:ℕ=> ((n+1:ℕ):ℝ)) atTop atTop:=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hC:Tendsto (fun n:ℕ=>W/((n+1:ℕ):ℝ)) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop hA
  have hB:Tendsto (fun n:ℕ=>a*R μ n+b*R ν n+W/((n+1:ℕ):ℝ))
      atTop (𝓝 (a*u+b*v)):=by
    simpa only [add_zero] using ht.add hC
  have he:w=a*u+b*v:=le_antisymm
    (le_of_tendsto_of_tendsto' hr hB (fun n=> (hn n).2))
    (le_of_tendsto_of_tendsto' ht hr (fun n=> (hn n).1))
  change an f P M=_
  rw [hw,hu,hv,ENNReal.toReal_ofReal hF,ENNReal.toReal_ofReal hJ,he]
noncomputable def a8 (f:X→X) (ν:ProbabilityMeasure X):ℝ≥0∞:=
  ⨆ (k:ℕ) (P:Fin k→Set X) (_:∀x:X, ∃! i,x∈P i)
    (_:∀i,MeasurableSet (P i)),an f P ν
theorem bB (f:X→X) (ν:ProbabilityMeasure X)
    (k:ℕ) (P:Fin k→Set X) (hP:∀x:X, ∃! i,x∈P i)
    (hm:∀i,MeasurableSet (P i)):an f P ν≤a8 f ν:=by
  unfold a8
  exact le_iSup_of_le k (le_iSup_of_le P (by rw [iSup_pos hP,iSup_pos hm]))
theorem ld (f:X→X) (ν:ProbabilityMeasure X):
    0<a8 f ν↔∃ (k:ℕ) (P:Fin k→Set X),
      (∀x:X, ∃! i,x∈P i)∧ (∀i,MeasurableSet (P i))∧
      0<an f P ν:=by
  simp only [a8,lt_iSup_iff,exists_prop]
theorem e8 (f:X→X)
    (a b:ℝ) (ha:0≤a) (hb:0≤b) (hab:a+b=1)
    (μ ν:ProbabilityMeasure X)
    (h0:MeasurePreserving f (μ:Measure X) μ) (hh:MeasurePreserving f (ν:Measure X) ν):
    a8 f (aX a b ha hb hab μ ν)≤
      ENNReal.ofReal a*a8 f μ+ENNReal.ofReal b*a8 f ν:=by
  unfold a8 at *
  refine iSup_le fun k=>iSup_le fun P=>iSup_le fun hP=>iSup_le fun hm=> ?_
  rw [dU f a b ha hb hab μ ν h0 hh P hP hm,
    ENNReal.ofReal_add (mul_nonneg ha ENNReal.toReal_nonneg)
      (mul_nonneg hb ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul ha,ENNReal.ofReal_mul hb]
  gcongr
  · exact ENNReal.ofReal_toReal_le.trans (bB f μ k P hP hm)
  · exact ENNReal.ofReal_toReal_le.trans (bB f ν k P hP hm)
theorem gy (f:X→X)
    (a b:ℝ) (ha:0≤a) (hb:0≤b) (hab:a+b=1)
    (μ ν:ProbabilityMeasure X) (h0:a8 f μ≠∞)
    (hh:a8 f ν≠∞)
    (hl:MeasurePreserving f (μ:Measure X) μ) (hn:MeasurePreserving f (ν:Measure X) ν):
    (a8 f (aX a b ha hb hab μ ν)).toReal≤
      a*(a8 f μ).toReal+b*(a8 f ν).toReal:=by
  have hA:=ENNReal.mul_ne_top (a:=ENNReal.ofReal a) (b:=a8 f μ)
    ENNReal.ofReal_ne_top h0
  have hB:=ENNReal.mul_ne_top (a:=ENNReal.ofReal b) (b:=a8 f ν)
    ENNReal.ofReal_ne_top hh
  have h:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hA,hB⟩)
    (e8 f a b ha hb hab μ ν hl hn)
  simpa only [ENNReal.toReal_add hA hB,ENNReal.toReal_mul,ENNReal.toReal_ofReal ha,
    ENNReal.toReal_ofReal hb] using h
end a1
end
section
namespace a1
open Filter Function MeasureTheory Set
open scoped ENNReal
variable {X Y ι:Type*} [MeasurableSpace X] [MeasurableSpace Y]
omit [MeasurableSpace X] [MeasurableSpace Y] in
private theorem iH (j:X→Y) (f:X→X) (g:Y→Y)
    (h:Semiconj j f g) (P:ι→Set Y) {n:ℕ} (w:Fin n→ι):
    j⁻¹' a6 g P w=a6 f (fun i=>j⁻¹' P i) w:=by
  ext x
  simp only [a6,mem_preimage,mem_iInter]
  exact forall_congr' fun t=>by rw [(h.iterate_right t.val) x]
private theorem j1 [Fintype ι] (ν:ProbabilityMeasure X)
    (j:X→Y) (hj:Measurable j) (f:X→X) (g:Y→Y) (hg:Measurable g)
    (h:Semiconj j f g) (P:ι→Set Y) (hm:∀i,MeasurableSet (P i)) (n:ℕ):
    a3 (a6 g P (n:=n)) (ν.map hj.aemeasurable)=
      a3 (a6 f (fun i=>j⁻¹' P i) (n:=n)) ν:=by
  unfold a3
  apply Finset.sum_congr rfl
  intro w _
  rw [ProbabilityMeasure.map_apply' _ _ (aT g hg P hm w),
    iH j f g h]
private theorem eT [Fintype ι] (ν:ProbabilityMeasure X)
    (j:X→Y) (hj:Measurable j) (f:X→X) (g:Y→Y) (hg:Measurable g)
    (h:Semiconj j f g) (P:ι→Set Y) (hm:∀i,MeasurableSet (P i)):
    an g P (ν.map hj.aemeasurable)=
      an f (fun i=>j⁻¹' P i) ν:=by
  unfold an
  simp only [j1 ν j hj f g hg h P hm]
theorem kA (ν:ProbabilityMeasure X)
    (j:X→Y) (hj:Measurable j) (f:X→X) (g:Y→Y) (hg:Measurable g)
    (h:Semiconj j f g):a8 g (ν.map hj.aemeasurable)≤a8 f ν:=by
  unfold a8 at ⊢
  refine iSup_le fun k=>iSup_le fun P=>iSup_le fun hP=>iSup_le fun hm=> ?_
  rw [eT ν j hj f g hg h P hm]
  exact bB f ν k (fun i=>j⁻¹' P i)
    (fun x=>hP (j x)) (fun i=>hj (hm i))
private theorem gS (j:X→Y) (hj:MeasurableEmbedding j)
    (P:ι→Set X) (hP:∀x:X, ∃! i:ι,x∈P i)
    (hm:∀i,MeasurableSet (P i)) (i₀:ι):
    ∃Q:ι→Set Y,(∀y:Y, ∃! i:ι,y∈Q i)∧ (∀i,MeasurableSet (Q i))∧
      ∀i,j⁻¹' Q i=P i:=by
  classical
  let Q (i:ι):=j '' P i∪ (if i=i₀ then (range j)ᶜ else ∅)
  have hh (i:ι):j⁻¹' Q i=P i:=by
    simp only [Q,preimage_union,hj.injective.preimage_image]
    split_ifs with h
    · rw [preimage_compl,preimage_range,compl_univ,union_empty]
    · rw [preimage_empty,union_empty]
  refine ⟨Q,?_,?_,hh⟩
  · intro y
    by_cases hy:y∈range j
    · rcases hy with ⟨x,rfl⟩
      change ∃! i,x∈j⁻¹' Q i
      simpa only [hh] using hP x
    · have h0 (i:ι):y∈Q i↔i=i₀:=by
        have hl:y∉j '' P i:=fun ⟨x,_,hx⟩=>hy ⟨x,hx⟩
        by_cases hi:i=i₀<;>simp [Q,hi,hy,hl]
      exact ⟨i₀,(h0 _).mpr rfl,fun i hi=> (h0 i).mp hi⟩
  · intro i
    apply (hj.measurableSet_image' (hm i)).union
    by_cases hi:i=i₀<;>simp [hi,hj.measurableSet_range.compl]
theorem cY (ν:ProbabilityMeasure X)
    (j:X→Y) (hj:MeasurableEmbedding j) (f:X→X) (g:Y→Y) (hg:Measurable g)
    (h:Semiconj j f g):a8 g (ν.map hj.measurable.aemeasurable)=a8 f ν:=by
  apply le_antisymm (kA ν j hj.measurable f g hg h)
  unfold a8
  refine iSup_le fun k=>iSup_le fun P=>iSup_le fun hP=>iSup_le fun hm=> ?_
  have hx: (univ:Set X).Nonempty:=
    nonempty_of_measure_ne_zero (show (ν:Measure X) univ≠0 by simp)
  obtain ⟨x,_⟩:=hx
  obtain ⟨i₀,_,_⟩:=hP x
  obtain ⟨Q,hQ,hh,hl⟩:=gS j hj P hP hm i₀
  have h0:=eT ν j hj.measurable f g hg h Q hh
  rw [show (fun i=>j⁻¹' Q i)=P from funext hl] at h0
  rw [←h0]
  exact bB g (ν.map hj.measurable.aemeasurable) k Q hQ hh
end a1
end
section
namespace a1
open Finset Function MeasureTheory Set
open scoped ENNReal
private theorem kX {ι:Type*} (s:Finset ι) (p:ι→ℝ)
    (hp:∀i∈s,0≤p i):
    Real.negMulLog (∑i∈s,p i)≤∑i∈s,Real.negMulLog (p i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i t hi ih=>
    have ht:∀j∈t,0≤p j:=fun j hj=>hp j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (fo (hp i (Finset.mem_insert_self _ _))
      (Finset.sum_nonneg ht)).trans (add_le_add_right (ih ht) _)
variable {X α β:Type*} [MeasurableSpace X]
theorem ej [Fintype α] [Fintype β]
    (ν:ProbabilityMeasure X) (P:α→Set X) (Q:β→Set X) (label:β→α)
    (hP:∀x:X, ∃! i:α,x∈P i) (hQ:∀x:X, ∃! j:β,x∈Q j)
    (hn:∀j,MeasurableSet (Q j)) (h0:∀j,Q j⊆P (label j)):
    a3 P ν≤a3 Q ν:=by
  classical
  let F (i:α):=Finset.univ.filter fun j:β=>label j=i
  let μ:Measure X:=ν
  have hh (i:α): (μ (P i)).toReal=∑j∈F i,(μ (Q j)).toReal:=by
    have hl:Set.PairwiseDisjoint (↑(F i):Set β) Q:=by
      intro a _ b _ hab
      exact Set.disjoint_left.mpr fun x ha hb=>hab ((hQ x).unique ha hb)
    have he: (⋃j∈F i,Q j)=P i:=by
      ext x
      simp only [Set.mem_iUnion,Finset.mem_filter,Finset.mem_univ,true_and,F]
      constructor
      · rintro ⟨j,rfl,hj⟩
        exact h0 j hj
      · intro hx
        obtain ⟨j,hj,_⟩:=hQ x
        exact ⟨j,(hP x).unique (h0 j hj) hx,hj⟩
    rw [←ENNReal.toReal_sum (fun j _=>measure_ne_top μ (Q j)),
      ←measure_biUnion_finset (μ:=μ) hl (fun j _=>hn j),he]
  unfold a3
  change (∑i,Real.negMulLog ((μ (P i)).toReal))≤∑j,Real.negMulLog ((μ (Q j)).toReal)
  calc
    (∑i,Real.negMulLog ((μ (P i)).toReal))≤
        ∑i,∑j∈F i,Real.negMulLog ((μ (Q j)).toReal):=by
      apply Finset.sum_le_sum
      intro i _
      rw [hh i]
      exact kX _ _ fun _ _=>ENNReal.toReal_nonneg
    _=_:=Finset.sum_fiberwise Finset.univ label _
theorem e3 [Fintype α] [Fintype β]
    (f:X→X) (hf:Measurable f) (ν:ProbabilityMeasure X)
    (P:α→Set X) (Q:β→Set X) (label:β→α)
    (hP:∀x:X, ∃! i:α,x∈P i) (hQ:∀x:X, ∃! j:β,x∈Q j)
    (hh:∀j,MeasurableSet (Q j)) (h0:∀j,Q j⊆P (label j)):
    an f P ν≤an f Q ν:=by
  unfold an
  refine iInf_mono fun n=>ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity))
  apply ej ν (a6 f P) (a6 f Q)
    (fun w:Fin (n+1)→β=>label∘w) (bh f P hP (n+1))
    (bh f Q hQ (n+1)) (aT f hf Q hh)
  intro w x hx
  exact mem_iInter.mpr fun t=>h0 (w t) (mem_iInter.mp hx t)
private def c4 (X:Type*) [MeasurableSpace X]:=
  Σ k:ℕ,{P:Fin k→Set X// (∀x:X, ∃! i:Fin k,x∈P i)∧ (∀i,MeasurableSet (P i))}
private instance :Nonempty (c4 X):=
  ⟨⟨1,fun _=>univ,fun x=> ⟨0,mem_univ x,fun _ _=>Subsingleton.elim _ _⟩,
    fun _=>MeasurableSet.univ⟩⟩
private theorem eF (f:X→X) (ν:ProbabilityMeasure X):
    a8 f ν=⨆P:c4 X,an f P.2.val ν:=by
  apply le_antisymm
  · unfold a8
    refine iSup_le fun k=>iSup_le fun P=>iSup_le fun hP=>iSup_le fun hm=> ?_
    exact le_iSup (fun Q:c4 X=>an f Q.2.val ν)
      ⟨k,P,hP,hm⟩
  · exact iSup_le fun P=>bB f ν
      P.1 P.2.val P.2.property.1 P.2.property.2
private noncomputable def kU (P Q:c4 X):
    c4 X:=by
  let e:=(Fintype.equivFin (Fin P.1×Fin Q.1)).symm
  let R (i:Fin (Fintype.card (Fin P.1×Fin Q.1))):=P.2.val (e i).1∩Q.2.val (e i).2
  refine ⟨_,R,?_,fun i=> (P.2.property.2 (e i).1).inter (Q.2.property.2 (e i).2)⟩
  intro x
  obtain ⟨a,ha,h0⟩:=P.2.property.1 x
  obtain ⟨b,hb,hh⟩:=Q.2.property.1 x
  have he:e (e.symm (a,b))=(a,b):=e.apply_symm_apply _
  refine ⟨e.symm (a,b),by simpa only [R,he,Set.mem_inter_iff] using And.intro ha hb,?_⟩
  intro i hi
  apply e.injective
  rw [he]
  exact Prod.ext (h0 _ hi.1) (hh _ hi.2)
private theorem gU (f:X→X)
    (a b:ℝ) (ha:0≤a) (hb:0≤b) (hab:a+b=1)
    (μ ν:ProbabilityMeasure X)
    (h0:MeasurePreserving f (μ:Measure X) μ) (hh:MeasurePreserving f (ν:Measure X) ν)
    (P:c4 X):
    an f P.2.val (aX a b ha hb hab μ ν)=
      ENNReal.ofReal a*an f P.2.val μ+
        ENNReal.ofReal b*an f P.2.val ν:=by
  have hl:=d8 f P.2.val μ h0 P.2.property.1 P.2.property.2
  have hn:=d8 f P.2.val ν hh P.2.property.1 P.2.property.2
  rw [dU f a b ha hb hab μ ν h0 hh
      P.2.val P.2.property.1 P.2.property.2,
    ENNReal.ofReal_add (mul_nonneg ha ENNReal.toReal_nonneg) (mul_nonneg hb ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul ha,ENNReal.ofReal_mul hb,ENNReal.ofReal_toReal hl,ENNReal.ofReal_toReal hn]
theorem iM (f:X→X)
    (a b:ℝ) (ha:0≤a) (hb:0≤b) (hab:a+b=1)
    (μ ν:ProbabilityMeasure X)
    (h0:MeasurePreserving f (μ:Measure X) μ) (hh:MeasurePreserving f (ν:Measure X) ν):
    a8 f (aX a b ha hb hab μ ν)=
      ENNReal.ofReal a*a8 f μ+ENNReal.ofReal b*a8 f ν:=by
  apply le_antisymm (e8 f a b ha hb hab μ ν h0 hh)
  rw [eF f μ,eF f ν,
    ENNReal.mul_iSup,ENNReal.mul_iSup]
  refine ENNReal.iSup_add_iSup_le ?_
  intro P Q
  let R:=kU P Q
  let e:=(Fintype.equivFin (Fin P.1×Fin Q.1)).symm
  have hP:an f P.2.val μ≤an f R.2.val μ:=
    e3 f h0.measurable μ P.2.val R.2.val (fun i=> (e i).1)
      P.2.property.1 R.2.property.1 R.2.property.2 (fun _ _ hx=>hx.1)
  have hQ:an f Q.2.val ν≤an f R.2.val ν:=
    e3 f hh.measurable ν Q.2.val R.2.val (fun i=> (e i).2)
      Q.2.property.1 R.2.property.1 R.2.property.2 (fun _ _ hx=>hx.2)
  calc
    _≤ENNReal.ofReal a*an f R.2.val μ+
        ENNReal.ofReal b*an f R.2.val ν:=by gcongr
    _=an f R.2.val (aX a b ha hb hab μ ν):=
      (gU f a b ha hb hab μ ν h0 hh R).symm
    _≤_:=bB f _ R.1 R.2.val R.2.property.1 R.2.property.2
end a1
end
section
namespace a1
open Filter Finset Function MeasureTheory Set
open scoped ENNReal Topology
variable {X:Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
private theorem kd (g:C(X,X)) (ν:ProbabilityMeasure X) (n:ℕ):
    ∃ (a b:ℝ) (ha:0≤a) (hb:0≤b) (hab:a+b=1),
      aF g ν (n+1)=
        aX a b ha hb hab (aF g ν n) (aA g ν (n+1)):=by
  let a:=((n+1:ℕ):ℝ)/ ((n+2:ℕ):ℝ)
  let b:=(1:ℝ)/ ((n+2:ℕ):ℝ)
  have h0: (0:ℝ)< ((n+2:ℕ):ℝ):=Nat.cast_pos.mpr (by omega)
  have ha:0≤a:=div_nonneg (Nat.cast_nonneg _) h0.le
  have hb:0≤b:=div_nonneg zero_le_one h0.le
  have hab:a+b=1:=by
    change ((n+1:ℕ):ℝ)/ ((n+2:ℕ):ℝ)+1/ ((n+2:ℕ):ℝ)=1
    have hh: ((n+1:ℕ):ℝ)+1=((n+2:ℕ):ℝ):=by push_cast;ring
    rw [←add_div,hh,div_self h0.ne']
  refine ⟨a,b,ha,hb,hab,?_⟩
  apply Subtype.ext
  let A (k:ℕ):Measure X:=aA g ν k
  let t:ℝ≥0∞:=(n+1:ℕ)
  let s:ℝ≥0∞:=(n+2:ℕ)
  have hl:ENNReal.ofReal a=t/s:=by
    rw [show a=((n+1:ℕ):ℝ)/ ((n+2:ℕ):ℝ) from rfl,ENNReal.ofReal_div_of_pos h0]
    simp only [ENNReal.ofReal_natCast,t,s]
  have hn:ENNReal.ofReal b=s⁻¹:=by
    rw [show b=1/ ((n+2:ℕ):ℝ) from rfl,ENNReal.ofReal_div_of_pos h0]
    simp only [ENNReal.ofReal_one,ENNReal.ofReal_natCast,one_div,s]
  have ht:t≠0:=by simp [t]
  have hr:t≠∞:=by simp [t]
  have hs:t/s*t⁻¹=s⁻¹:=by
    rw [div_eq_mul_inv,mul_right_comm,ENNReal.mul_inv_cancel ht hr,one_mul]
  change s⁻¹• (∑k∈range ((n+1)+1),A k)=
    ENNReal.ofReal a• (t⁻¹• (∑k∈range (n+1),A k))+ENNReal.ofReal b•A (n+1)
  rw [sum_range_succ,smul_add,smul_smul,hl,hn,hs]
private theorem kx (f g:C(X,X))
    (hh:Function.Commute (f:X→X) (g:X→X))
    (ν:ProbabilityMeasure X) (h0:MeasurePreserving f (ν:Measure X) ν) (k:ℕ):
    MeasurePreserving f (aA g ν k:Measure X) (aA g ν k:Measure X):=by
  have hg:=(g.continuous.iterate k).measurable
  refine ⟨h0.measurable,?_⟩
  change (((ν:Measure X).map (g:X→X)^[k]).map f)=
    (ν:Measure X).map (g:X→X)^[k]
  rw [Measure.map_map h0.measurable hg,(hh.iterate_right k).comp_eq,
    ←Measure.map_map hg h0.measurable,h0.map_eq]
omit [TopologicalSpace X] [BorelSpace X] in
private theorem jC (g:X→X) (hg:MeasurableEmbedding g) (k:ℕ):
    MeasurableEmbedding (g^[k]):=by
  induction k with
  | zero=>exact MeasurableEmbedding.id
  | succ k ih=>
    rw [iterate_succ]
    exact ih.comp hg
theorem jq (f g:C(X,X))
    (hh:Function.Commute (f:X→X) (g:X→X)) (hg:MeasurableEmbedding (g:X→X))
    (ν:ProbabilityMeasure X) (h0:MeasurePreserving f (ν:Measure X) ν) (n:ℕ):
    MeasurePreserving f (aF g ν n:Measure X) (aF g ν n:Measure X)∧
      a8 f (aF g ν n)=a8 f ν:=by
  induction n with
  | zero=>
    have he:aF g ν 0=ν:=by
      apply Subtype.ext
      simp [aF,aA]
    rw [he]
    exact ⟨h0,rfl⟩
  | succ n ih=>
    obtain ⟨a,b,ha,hb,hab,hn⟩:=kd g ν n
    have hl:=kx f g hh ν h0 (n+1)
    have he:a8 f (aA g ν (n+1))=a8 f ν:=
      cY ν _ (jC g hg (n+1))
        f f h0.measurable (hh.iterate_right (n+1)).symm
    rw [hn]
    refine ⟨e9 a b ha hb hab ih.1 hl,?_⟩
    rw [iM f a b ha hb hab _ _ ih.1 hl,ih.2,he,
      ←add_mul,←ENNReal.ofReal_add ha hb,hab,ENNReal.ofReal_one,one_mul]
end a1
end
section
namespace a1
open af a9 Filter Function MeasureTheory Set
open Matrix.SpecialLinearGroup
open scoped ENNReal Matrix MatrixGroups Topology
noncomputable def aw (p:ℕ) [hp:Fact p.Prime]:SL(2,ℚ_[p]):=
  diag2 (p:ℚ_[p])⁻¹ (inv_ne_zero (Nat.cast_ne_zero.mpr hp.out.ne_zero))
private theorem kr (p:ℕ) [Fact p.Prime] (n:ℕ):
    (aw p^n) 0 0=((p:ℚ_[p])⁻¹)^n:=by
  have h0: (↑(aw p):Matrix (Fin 2) (Fin 2) ℚ_[p])=
      Matrix.diagonal ![(p:ℚ_[p])⁻¹,(p:ℚ_[p])]:=by
    rw [aw,diag2_coe',inv_inv]
    ext i j
    fin_cases i<;>fin_cases j<;>simp
  change (((aw p^n:SL(2,ℚ_[p])):
    Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 0)=_
  rw [coe_pow,h0,Matrix.diagonal_pow]
  simp
theorem ei (p:ℕ) [hp:Fact p.Prime]
    (C:Set SL(2,ℚ_[p])) (hC:IsCompact C):
    ∀ᶠ n:ℕ in atTop,aw p^n∉C:=by
  have h0:Continuous fun g:SL(2,ℚ_[p])=> ‖g 0 0‖ :=
    ((_root_.continuous_apply 0).comp (Matrix.SpecialLinearGroup.continuous_apply _ continuous_id 0)).norm
  obtain ⟨M,hM⟩:=(hC.image h0).bddAbove
  have hh: (1:ℝ)<p:=by exact_mod_cast hp.out.one_lt
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hh).eventually_gt_atTop M] with n hn
  intro h
  have hle:=hM (mem_image_of_mem (fun g:SL(2,ℚ_[p])=> ‖g 0 0‖) h)
  rw [kr,norm_pow,norm_inv,Padic.norm_p,inv_inv] at hle
  exact hn.not_ge hle
theorem cR (p:ℕ) [hp:Fact p.Prime]
    [MeasurableSpace (o p)] [BorelSpace (o p)]
    (ν:Measure (o p))
    (hl:∀a:aQ,MeasurePreserving
      (fun x:o p=>ar p a.1 a.2 a.2.property•x) ν ν):
    MeasurePreserving (fun x:o p=> ((1,aw p):a0 p)•x) ν ν:=by
  have h0: (0:ℝ)<p:=by exact_mod_cast hp.out.pos
  have h:=dS p ν hl (p:ℝ)⁻¹ (inv_pos.mpr h0) 1
  have hh: (diag2 ((p:ℝ)⁻¹)⁻¹ (inv_ne_zero (inv_pos.mpr h0).ne'):SL(2,ℝ))*
      (ar p 1 1 le_rfl).1=1:=by
    simp only [ar,one_mul,pow_one]
    have h:=(diag2_mul_inv (p:ℝ) h0.ne')
    simpa only [inv_inv] using h
  have he: (((diag2 ((p:ℝ)⁻¹)⁻¹ (inv_ne_zero (inv_pos.mpr h0).ne'),1):a0 p)*
      ar p 1 1 le_rfl^ (1:ℤ))=(1,aw p):=by
    rw [zpow_one]
    exact Prod.ext hh (by simp [ar,aw])
  rwa [he] at h
private theorem kK {G X:Type*} [Monoid G] [MulAction G X] (g:G) (n:ℕ)
    (x:X): (fun y:X=>g•y)^[n] x=g^n•x:=by
  induction n with
  | zero=>simp
  | succ n ih=>rw [Function.iterate_succ_apply',ih,pow_succ',mul_smul]
theorem iK (p:ℕ) [Fact p.Prime]
    [MeasurableSpace (o p)] [BorelSpace (o p)]
    (ν:ProbabilityMeasure (o p))
    (hn:∀a:aQ,MeasurePreserving
      (fun x:o p=>ar p a.1 a.2 a.2.property•x)
      (ν:Measure (o p)) ν)
    (B:Set (o p)) (hB:MeasurableSet B):
    ∀ᵐ x∂(ν:Measure (o p)),x∈B→∀C:Set SL(2,ℚ_[p]),IsCompact C→
      ∃g∉C,((1,g):a0 p)•x∈B:=by
  have hf:=cR p ν hn
  filter_upwards [hf.conservative.ae_mem_imp_frequently_image_mem hB.nullMeasurableSet]
    with x hx hl C hC
  obtain ⟨n,h0,hh⟩:=((hx hl).and_eventually
    (ei p C hC)).exists
  exact ⟨aw p^n,hh,by
    simpa only [kK,Prod.pow_mk,one_pow] using h0⟩
theorem km (p:ℕ) [Fact p.Prime] (x:o p):
    DenseRange fun h:SL(2,ℝ)=> ((h,1):a0 p)•x:=by
  obtain ⟨g,rfl⟩:=QuotientGroup.mk_surjective x
  have hp:DenseRange (fun γ:SL(2,ah p)=>g.2*map (aq p) γ):=
    ((Equiv.mulLeft g.2).surjective.denseRange).comp (eX p)
      (continuous_const.mul continuous_id)
  apply (QuotientGroup.dense_preimage_mk (N:=(diagonal p).range)).mp
  refine (dense_univ.prod hp).mono ?_
  rintro ⟨a,b⟩ ⟨_,γ,rfl⟩
  let h:=a* (g.1*map (ak p) γ)⁻¹
  refine ⟨h, ?_⟩
  change QuotientGroup.mk (((h,1):a0 p)*g)=
    QuotientGroup.mk ((a,g.2*map (aq p) γ):a0 p)
  apply QuotientGroup.eq.mpr
  refine ⟨γ, ?_⟩
  apply eq_inv_mul_iff_mul_eq.mpr
  apply Prod.ext
  · change h*g.1*map (ak p) γ=a
    rw [mul_assoc,show h=a* (g.1*map (ak p) γ)⁻¹ by rfl,inv_mul_cancel_right]
  · change 1*g.2*map (aq p) γ=g.2*map (aq p) γ
    rw [one_mul]
theorem gn (p:ℕ) [Fact p.Prime]
    [MeasurableSpace (o p)] [BorelSpace (o p)]
    (ν:ProbabilityMeasure (o p))
    (hv:∀h:SL(2,ℝ),MeasurePreserving
      (fun x:o p=> ((h,1):a0 p)•x) (ν:Measure (o p)) ν)
    {K:Set (o p)} (hK:IsCompact K) (ht: (ν:Measure (o p)) K=1)
    {U:Set (o p)} (hU:IsOpen U) (hu:U.Nonempty):
    0< (ν:Measure (o p)) U:=by
  by_contra! hzero
  have hn: (ν:Measure (o p)) U=0:=le_antisymm hzero bot_le
  let V (h:SL(2,ℝ)):=(fun x:o p=> ((h,1):a0 p)•x)⁻¹' U
  have h0 (h:SL(2,ℝ)):IsOpen (V h):=hU.preimage (continuous_const_smul _)
  have hl:K⊆⋃h,V h:=by
    intro x _
    obtain ⟨h,hh⟩:=(km p x).exists_mem_open hU hu
    exact mem_iUnion.mpr ⟨h,hh⟩
  obtain ⟨S,hS⟩:=hK.elim_finite_subcover V h0 hl
  have hr: (ν:Measure (o p)) (⋃h∈S,V h)=0:=
    (measure_biUnion_null_iff S.finite_toSet.countable).2
      fun h _=> ((hv h).measure_preimage hU.measurableSet.nullMeasurableSet).trans hn
  have hle:=measure_mono (μ:=(ν:Measure (o p))) hS
  rw [ht,hr] at hle
  exact one_ne_zero (le_antisymm hle bot_le)
private abbrev bW (p:ℕ) [Fact p.Prime]:=
  (Fin 2→ℝ)× (Fin 2→ℚ_[p])
private theorem f6 (p:ℕ) [Fact p.Prime] (a:ℤ):
    ak p (algebraMap ℤ (ah p) a)=(a:ℝ):=by
  rw [ak,IsLocalization.Away.lift_eq,Int.coe_castRingHom]
private theorem ku (p:ℕ) [Fact p.Prime]:
    Function.Injective (ak p):=by
  apply (injective_iff_map_eq_zero (ak p)).2
  intro z hz
  obtain ⟨a,y,rfl⟩:=
    IsLocalization.exists_mk'_eq (S:=ah p) (Submonoid.powers (p:ℤ)) z
  have h:=congrArg (ak p) (IsLocalization.mk'_spec (ah p) a y)
  rw [map_mul,hz,zero_mul,f6] at h
  have ha:a=0:=by exact_mod_cast h.symm
  simp [ha]
theorem jr (p:ℕ) [Fact p.Prime] (g:SL(2,ℚ_[p])):
    ((1,g):a0 p)∈ (a9.diagonal p).range↔g=1:=by
  constructor
  · rintro ⟨γ,hh⟩
    have hn:map (ak p) γ=1:=congrArg Prod.fst hh
    have hl:γ=1:=by
      ext i j
      apply ku p
      exact congrArg (fun A:SL(2,ℝ)=>A i j)
        (hn.trans (map_one (Matrix.SpecialLinearGroup.map (ak p))).symm)
    have h0:map (aq p) γ=g:=congrArg Prod.snd hh
    rw [hl,map_one] at h0
    exact h0.symm
  · rintro rfl
    exact (a9.diagonal p).range.one_mem
private theorem jV (p:ℕ) [Fact p.Prime]
    (z:Fin 2→ah p)
    (hh:∀i, ‖ak p (z i)‖ <1)
    (h0:∀i, ‖aq p (z i)‖ <1):
    z=0:=by
  funext i
  obtain ⟨a,ha⟩:=(eZ p (z i)).mp (h0 i).le
  obtain ⟨hr,ht⟩:=abs_lt.mp
    (by simpa only [←ha,f6,Real.norm_eq_abs] using hh i)
  have hl: (-1:ℤ)<a:=by exact_mod_cast (show (-1:ℝ)< (a:ℝ) from hr)
  have hu:a< (1:ℤ):=by exact_mod_cast (show (a:ℝ)<1 from ht)
  have hn:a=0:=by omega
  rw [←ha,hn,map_zero]
  rfl
private theorem jL (p:ℕ) [Fact p.Prime] (g:a0 p):
    ∃ (U:Set (a0 p)) (δ:ℝ),IsOpen U∧g∈U∧0<δ∧
      ∀u∈U,bl p δ u:=by
  let h0 (x:a0 p×bW p):bW p:=
    ((x.1.1⁻¹).val*ᵥ x.2.1,(x.1.2⁻¹).val*ᵥ x.2.2)
  have hn:Continuous (fun h:SL(2,ℝ)=>h.val):=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n:=Fin 2) (R:=ℝ)).continuous
  have hl:Continuous (fun h:SL(2,ℚ_[p])=>h.val):=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n:=Fin 2) (R:=ℚ_[p])).continuous
  have hB:Continuous h0:=
    ((hn.comp (continuous_fst.comp continuous_fst).inv).matrix_mulVec
      (continuous_fst.comp continuous_snd)).prodMk
    ((hl.comp (continuous_snd.comp continuous_fst).inv).matrix_mulVec
      (continuous_snd.comp continuous_snd))
  let W:=h0⁻¹' Metric.ball 0 1
  have hW:IsOpen W:=Metric.isOpen_ball.preimage hB
  have hF: {g}×ˢ ({0}:Set (bW p))⊆W:=by
    rintro ⟨u,v⟩ ⟨hu,hv⟩
    change u∈ ({g}:Set (a0 p)) at hu
    change v∈ ({0}:Set (bW p)) at hv
    obtain rfl:u=g:=hu
    obtain rfl:v=0:=hv
    change h0 (u,(0:bW p))∈Metric.ball 0 1
    have ht:h0 (u,(0:bW p))=0:=by
      apply Prod.ext
      · change (u.1⁻¹).val*ᵥ (0:Fin 2→ℝ)=0
        exact Matrix.mulVec_zero _
      · change (u.2⁻¹).val*ᵥ (0:Fin 2→ℚ_[p])=0
        exact Matrix.mulVec_zero _
    rw [ht]
    exact Metric.mem_ball_self zero_lt_one
  obtain ⟨U,V,hU,hV,hJ,hK,hH⟩:=generalized_tube_lemma isCompact_singleton
    isCompact_singleton hW hF
  obtain ⟨δ,hh,hA⟩:=Metric.mem_nhds_iff.mp
    (hV.mem_nhds (hK (Set.mem_singleton (0:bW p))))
  refine ⟨U,δ,hU,hJ (Set.mem_singleton g),hh,fun u hu z hz ⟨hr,hp⟩=>hz ?_⟩
  have hC:aj p u z∈Metric.ball 0 δ:=by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff,
      pi_norm_lt_iff hh,pi_norm_lt_iff hh]
    exact ⟨hr,hp⟩
  have hE:h0 (u,aj p u z)=(ak p∘z,aq p∘z):=by
    apply Prod.ext
    · change (u.1⁻¹).val*ᵥ (u.1.val*ᵥ (ak p∘z))=ak p∘z
      rw [Matrix.mulVec_mulVec,←coe_mul,inv_mul_cancel,coe_one,Matrix.one_mulVec]
    · change (u.2⁻¹).val*ᵥ (u.2.val*ᵥ (aq p∘z))=aq p∘z
      rw [Matrix.mulVec_mulVec,←coe_mul,inv_mul_cancel,coe_one,Matrix.one_mulVec]
  have hw:h0 (u,aj p u z)∈Metric.ball 0 1:=hH ⟨hu,hA hC⟩
  rw [hE,Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff,
    pi_norm_lt_iff zero_lt_one,pi_norm_lt_iff zero_lt_one] at hw
  exact jV p z hw.1 hw.2
theorem d7 (p:ℕ) [Fact p.Prime]
    {K:Set (o p)} (hK:IsCompact K):
    ∃δ>0,∀g:a0 p,QuotientGroup.mk g∈K→bl p δ g:=by
  classical
  choose U d hU hv hd hl using jL p
  let π:a0 p→ o p:=QuotientGroup.mk
  obtain ⟨S,hS⟩:=hK.elim_finite_subcover (fun a=>π '' U a)
    (fun a=>QuotientGroup.isOpenMap_coe _ (hU a)) (by
      intro x _
      obtain ⟨g,rfl⟩:=QuotientGroup.mk_surjective x
      exact mem_iUnion.mpr ⟨g,mem_image_of_mem π (hv g)⟩)
  have hn (T:Finset (a0 p)):∃δ>0,∀a∈T,δ≤d a:=by
    induction T using Finset.induction_on with
    | empty=>exact ⟨1,zero_lt_one,by simp⟩
    | @insert a T _ ih=>
      obtain ⟨δ,h0,ht⟩:=ih
      refine ⟨min (d a) δ,lt_min (hd a) h0,fun b hb=> ?_⟩
      obtain rfl | hb:=Finset.mem_insert.mp hb
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ht b hb)
  obtain ⟨δ,h0,hbound⟩:=hn S
  refine ⟨δ,h0,fun g hg=> ?_⟩
  obtain ⟨a,ha⟩:=mem_iUnion.mp (hS hg)
  obtain ⟨hh,u,hu,hA⟩:=mem_iUnion.mp ha
  obtain ⟨γ,hB⟩:=QuotientGroup.eq.mp hA
  have he:u*a9.diagonal p γ=g:=eq_inv_mul_iff_mul_eq.mp hB
  rw [←he,ea]
  rintro z hz ⟨hr,hp⟩
  exact hl a u hu z hz ⟨fun i=> (hr i).trans_le (hbound a hh),
    fun i=> (hp i).trans_le (hbound a hh)⟩
private theorem kb (p:ℕ) [hp:Fact p.Prime] (δ:ℝ) (hh:0<δ):
    ∃g:a0 p,¬bl p δ g:=by
  obtain ⟨m,hm⟩:=PadicInt.exists_pow_neg_lt p hh
  have hw:0< (p:ℝ)^m:=pow_pos (by exact_mod_cast hp.out.pos) m
  let r:=((p:ℝ)^m)⁻¹
  have hr:r≠0:=inv_ne_zero hw.ne'
  let g:a0 p:=(diag2 (r*r) (mul_ne_zero hr hr),1)
  let z:Fin 2→ah p:= ![(p:ah p)^m,0]
  have hz:z≠0:=by
    intro hz
    have h:=congrArg (fun y:Fin 2→ah p=>ak p (y 0)) hz
    exact hw.ne' (by simpa [z] using h)
  refine ⟨g,fun h=>h z hz ⟨?_,?_⟩⟩
  · have hn: (aj p g z).1= ![r,0]:=by
      funext i
      fin_cases i<;>
        simp [aj,g,z,diag2_coe',dotProduct,Fin.sum_univ_two]
      dsimp [r]
      field_simp [hw.ne']
    rw [hn]
    intro i
    fin_cases i
    · have h0:r<δ:=by
        simpa only [r,zpow_neg,zpow_natCast] using hm
      have hl:0≤r:=inv_nonneg.mpr hw.le
      change ‖r‖ <δ
      simpa only [Real.norm_eq_abs,abs_of_nonneg hl] using h0
    · change ‖(0:ℝ)‖ <δ
      simpa only [norm_zero] using hh
  · have h0: ‖(p:ℚ_[p])^m‖ <δ:=by rwa [Padic.norm_p_pow]
    intro i
    fin_cases i
    · simpa [aj,g,z] using h0
    · simpa [aj,g,z] using hh
theorem iu (p:ℕ) [Fact p.Prime]
    {K:Set (o p)} (hK:IsCompact K):K≠univ:=by
  obtain ⟨δ,hh,h0⟩:=d7 p hK
  obtain ⟨g,hg⟩:=kb p δ hh
  intro heq
  exact hg (h0 g (heq▸mem_univ _))
theorem gK (p:ℕ) [Fact p.Prime]
    [MeasurableSpace (o p)] [BorelSpace (o p)]
    (ν:ProbabilityMeasure (o p))
    (hl:∀h:SL(2,ℝ),MeasurePreserving
      (fun x:o p=> ((h,1):a0 p)•x) (ν:Measure (o p)) ν)
    {K:Set (o p)} (hK:IsCompact K):
    (ν:Measure (o p)) K<1:=by
  have hle: (ν:Measure (o p)) K≤1:=
    (measure_mono (subset_univ K)).trans_eq measure_univ
  refine lt_of_le_of_ne hle fun h=> ?_
  let :DiscreteTopology ((a9.diagonal p).range):=
    av.cM p
  let :T2Space (o p):=QuotientGroup.instT2Space
  have h0:Kᶜ.Nonempty:=by
    by_contra h0
    apply iu p hK
    exact eq_univ_of_forall (fun x=>by
      by_contra hx
      exact h0 ⟨x,hx⟩)
  have hh:=gn p ν hl hK h hK.isClosed.isOpen_compl
    h0
  rw [measure_compl hK.isClosed.measurableSet (measure_ne_top _ _),measure_univ,h,tsub_self]
    at hh
  exact (lt_irrefl _ hh)
end a1
end
section
namespace a1
open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal Topology
variable {X J:Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
def aS (g:J→C(X,X)):Set (ProbabilityMeasure X):=
  {ν | ∀i,MeasurePreserving (g i) (ν:Measure X) ν}
private theorem i9 [T2Space X] [HasOuterApproxClosed X]
    (g:J→C(X,X)):IsClosed (aS g):=by
  have he:aS g=
      ⋂i,{ν:ProbabilityMeasure X | ν.map (g i).continuous.measurable.aemeasurable=ν}:=by
    ext ν
    simp only [aS,mem_ofPred_eq,mem_iInter]
    constructor
    · intro h i
      exact Subtype.ext (h i).map_eq
    · intro h i
      exact ⟨(g i).continuous.measurable,congrArg Subtype.val (h i)⟩
  rw [he]
  exact isClosed_iInter fun i=>isClosed_eq (ProbabilityMeasure.continuous_map (g i).continuous)
    continuous_id
omit [TopologicalSpace X] [BorelSpace X] in
private theorem dY {f:X→X} {μ:Measure X}
    (hh:MeasurePreserving f μ μ) {B:Set X} (hB:MeasurableSet B)
    (h0:f⁻¹' B=ᵐ[μ] B):
    MeasurePreserving f μ[|B] μ[|B]:=by
  have h:=hh.restrict_preimage hB
  rw [Measure.restrict_congr_set h0] at h
  exact h.smul_measure _
private noncomputable def moment (ν:ProbabilityMeasure X) (u:X→ᵇ ℝ):ℝ:=
  ∫x,u x∂(ν:Measure X)
private theorem kR:Continuous (moment:ProbabilityMeasure X→ (X→ᵇ ℝ)→ℝ):=
  continuous_pi fun u=>ProbabilityMeasure.continuous_integral_boundedContinuousFunction u
private theorem kW [T2Space X] [HasOuterApproxClosed X]:
    Function.Injective (moment:ProbabilityMeasure X→ (X→ᵇ ℝ)→ℝ):=by
  intro μ ν h
  have h0:Tendsto (fun _:ℕ=>μ) atTop (𝓝 ν):=by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro u
    have hu:=congrFun h u
    change (∫x,u x∂(μ:Measure X))=∫x,u x∂(ν:Measure X) at hu
    rw [←hu]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds h0
private theorem k2
    (a b:ℝ) (ha:0≤a) (hb:0≤b) (hab:a+b=1) (μ ν:ProbabilityMeasure X):
    moment (aX a b ha hb hab μ ν)=a•moment μ+b•moment ν:=by
  funext u
  change (∫x,u x∂(ENNReal.ofReal a• (μ:Measure X)+ENNReal.ofReal b• (ν:Measure X)))=
    a*(∫x,u x∂(μ:Measure X))+b*(∫x,u x∂(ν:Measure X))
  rw [integral_add_measure,integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb,smul_eq_mul,smul_eq_mul]
  · exact (u.integrable _).smul_measure ENNReal.ofReal_ne_top
  · exact (u.integrable _).smul_measure ENNReal.ofReal_ne_top
theorem j0 [T2Space X] [HasOuterApproxClosed X] [CompactSpace X]
    (g:J→C(X,X)) (F:ProbabilityMeasure X→ℝ)
    (lg: (aS g).Nonempty)
    (hE:UpperSemicontinuousOn F (aS g))
    (hQ:∀a b (ha:0≤a) (hb:0≤b) (hab:a+b=1)
      (μ:ProbabilityMeasure X),μ∈aS g→
      ∀ν∈aS g,
        F (aX a b ha hb hab μ ν)≤a*F μ+b*F ν):
    ∃μ∈aS g,IsMaxOn F (aS g) μ∧
      ∀B:Set X,MeasurableSet B→
        (∀i,g i⁻¹' B=ᵐ[(μ:Measure X)] B)→
        (μ:Measure X) B=0∨ (μ:Measure X) B=1:=by
  let I:=aS g
  have hv:=i9 g
  obtain ⟨hh,hR,ht⟩:=hE.exists_isMaxOn lg hv.isCompact
  let M:=I∩F⁻¹' Ici (F hh)
  have hM:IsClosed M:=by
    obtain ⟨V,hV,he⟩:=upperSemicontinuousOn_iff_preimage_Ici.mp hE (F hh)
    change IsClosed (I∩F⁻¹' Ici (F hh))
    rw [he]
    exact hv.inter hV
  have hZ:M.Nonempty:=⟨hh,hR,show F hh≤F hh from le_rfl⟩
  obtain ⟨m,hm⟩:=(hM.isCompact.image kR).extremePoints_nonempty
    (hZ.image moment)
  rcases mem_extremePoints_iff_left.mp hm with ⟨⟨μ,hl,rfl⟩,he⟩
  refine ⟨μ,hl.1,?_,?_⟩
  · intro ν hn
    change F ν≤F μ
    exact (ht hn).trans hl.2
  intro B hB hinv
  let h0:Measure X:=μ
  change h0 B=0∨h0 B=1
  by_contra! hBad
  have hr:=hBad.1
  have hz:h0 Bᶜ≠0:=by
    intro h
    have hF:=measure_add_measure_compl (μ:=h0) hB
    rw [h,add_zero,measure_univ] at hF
    exact hBad.2 hF
  let a:=(h0 B).toReal
  let b:=(h0 Bᶜ).toReal
  have ha:0<a:=ENNReal.toReal_pos hr (measure_ne_top _ _)
  have hb:0<b:=ENNReal.toReal_pos hz (measure_ne_top _ _)
  have hab:a+b=1:=by
    change (h0 B).toReal+ (h0 Bᶜ).toReal=1
    rw [←ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measure_add_measure_compl hB,measure_univ,ENNReal.toReal_one]
  let ν:ProbabilityMeasure X:=⟨h0[|B],cond_isProbabilityMeasure hr⟩
  let ξ:ProbabilityMeasure X:=⟨h0[|Bᶜ],cond_isProbabilityMeasure hz⟩
  have hn:ν∈I:=fun i=>dY (hl.1 i) hB (hinv i)
  have hu:ξ∈I:=fun i=>dY (hl.1 i) hB.compl
    (by simpa only [preimage_compl] using (hinv i).compl)
  have hH:aX a b ha.le hb.le hab ν ξ=μ:=by
    apply ProbabilityMeasure.toMeasure_injective
    ext S hS
    change (ENNReal.ofReal a•h0[|B]+ENNReal.ofReal b•h0[|Bᶜ]) S=h0 S
    rw [Measure.add_apply,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,
      show ENNReal.ofReal a=h0 B from ENNReal.ofReal_toReal (measure_ne_top _ _),
      show ENNReal.ofReal b=h0 Bᶜ from ENNReal.ofReal_toReal (measure_ne_top _ _),
      mul_comm (h0 B),mul_comm (h0 Bᶜ)]
    exact cond_add_cond_compl_eq hB h0
  have hJ:=hQ a b ha.le hb.le hab ν hn ξ hu
  rw [hH] at hJ
  have hA:=ht hn
  have hC:=ht hu
  have hN:F hh≤F μ:=hl.2
  have hT (r s:ℝ):r* (F hh-F ν)+s* (F hh-F ξ)=
      (r+s)*F hh- (r*F ν+s*F ξ):=by ring
  have hsum:a* (F hh-F ν)+b* (F hh-F ξ)≤0:=by
    rw [hT,hab,one_mul,sub_nonpos]
    exact hN.trans hJ
  have hX:a* (F hh-F ν)=0:=le_antisymm
    (by linarith [mul_nonneg hb.le (sub_nonneg.mpr hC)])
    (mul_nonneg ha.le (sub_nonneg.mpr hA))
  have hY:b* (F hh-F ξ)=0:=le_antisymm
    (by linarith [mul_nonneg ha.le (sub_nonneg.mpr hA)])
    (mul_nonneg hb.le (sub_nonneg.mpr hC))
  have ih:ν∈M:=⟨hn,(sub_eq_zero.mp ((mul_eq_zero.mp hX).resolve_left ha.ne')).le⟩
  have lf:ξ∈M:=⟨hu,(sub_eq_zero.mp ((mul_eq_zero.mp hY).resolve_left hb.ne')).le⟩
  have hO:moment μ∈openSegment ℝ (moment ν) (moment ξ):=
    ⟨a,b,ha,hb,hab,by rw [←k2 a b ha.le hb.le hab,hH]⟩
  have hU:ν=μ:=kW (he _ ⟨ν,ih,rfl⟩ _ ⟨ξ,lf,rfl⟩ hO)
  have hK: (ν:Measure X) B=1:=by
    change h0[B | B]=1
    rw [cond_apply hB,mul_comm,inter_self,ENNReal.mul_inv_cancel hr (measure_ne_top _ _)]
  rw [hU] at hK
  exact hBad.2 hK
theorem gQ [T2Space X] [HasOuterApproxClosed X] [CompactSpace X]
    (g:J→C(X,X)) (j:J)
    (hC:UpperSemicontinuousOn (a8 (g j)) (aS g))
    (hl:∀ν∈aS g,a8 (g j) ν≠∞)
    (hH:∃ν∈aS g,0<a8 (g j) ν):
    ∃μ∈aS g,0<a8 (g j) μ∧
      ∀B:Set X,MeasurableSet B→
        (∀i,g i⁻¹' B=ᵐ[(μ:Measure X)] B)→
        (μ:Measure X) B=0∨ (μ:Measure X) B=1:=by
  obtain ⟨ν,hh,hz⟩:=hH
  let F (μ:ProbabilityMeasure X):=(a8 (g j) μ).toReal
  have ht:UpperSemicontinuousOn F (aS g):=by
    intro μ h0 r hJ
    have hr:0<r:=ENNReal.toReal_nonneg.trans_lt hJ
    have hE:a8 (g j) μ<ENNReal.ofReal r:=by
      apply (ENNReal.toReal_lt_toReal (hl μ h0) ENNReal.ofReal_ne_top).1
      rwa [ENNReal.toReal_ofReal hr.le]
    filter_upwards [hC μ h0 _ hE] with ν hh
    have hA:=(ENNReal.toReal_lt_toReal hh.ne_top ENNReal.ofReal_ne_top).2 hh
    simpa only [F,ENNReal.toReal_ofReal hr.le] using hA
  have hu (a b:ℝ) (ha:0≤a) (hb:0≤b) (hab:a+b=1)
      (μ:ProbabilityMeasure X) (h0:μ∈aS g)
      (ξ:ProbabilityMeasure X) (hn:ξ∈aS g):
      F (aX a b ha hb hab μ ξ)≤a*F μ+b*F ξ:=
    gy (g j) a b ha hb hab μ ξ (hl μ h0) (hl ξ hn)
      (h0 j) (hn j)
  obtain ⟨μ,h0,hF,hB⟩:=j0 g F ⟨ν,hh⟩ ht hu
  have hv:=(ENNReal.toReal_pos hz.ne' (hl ν hh)).trans_le (hF hh)
  exact ⟨μ,h0,ENNReal.toReal_pos_iff.mp hv |>.1,hB⟩
end a1
end
section
namespace a1
open av af a9
open Filter Function MeasureTheory Set
open Matrix.SpecialLinearGroup
open scoped ENNReal MatrixGroups
def b5 {A X:Type*} [MeasurableSpace X] (g:A→X→X)
    (μ:ProbabilityMeasure X):Prop:=
  ∀B:Set X,MeasurableSet B→ (∀a,g a⁻¹' B=ᵐ[(μ:Measure X)] B)→
    (μ:Measure X) B=0∨ (μ:Measure X) B=1
theorem b5.map {A X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {g:A→X→X} {h:A→Y→Y} {μ:ProbabilityMeasure X} (hn:b5 g μ)
    (j:X→Y) (hj:Measurable j) (hh:∀a,Semiconj j (g a) (h a)):
    b5 h (μ.map hj.aemeasurable):=by
  intro B hB hinv
  have hl (a:A):g a⁻¹' (j⁻¹' B)=ᵐ[(μ:Measure X)] j⁻¹' B:=by
    have H:=ae_of_ae_map hj.aemeasurable (hinv a)
    filter_upwards [H] with x hx
    change (h a (j x)∈B)=(j x∈B) at hx
    change (j (g a x)∈B)=(j x∈B)
    rwa [hh a x]
  have h0:=hn (j⁻¹' B) (hj hB) hl
  simpa only [ProbabilityMeasure.map_apply' _ _ hB] using h0
theorem iZ {A X:Type*} [MeasurableSpace X]
    {g:A→X→X} {μ:ProbabilityMeasure X} (hr:b5 g μ)
    (e:X→ℝ≥0∞) (he:Measurable e)
    (hinv:∀a,e∘g a=ᵐ[(μ:Measure X)] e)
    (hn:0<∫⁻ x,e x∂(μ:Measure X)):
    ∀ᵐ x∂(μ:Measure X),0<e x:=by
  let B:Set X:={x | 0<e x}
  have hB:MeasurableSet B:=measurableSet_lt measurable_const he
  have hh (a:A):g a⁻¹' B=ᵐ[(μ:Measure X)] B:=
    (hinv a).mono fun _ hv=>congrArg (fun r:ℝ≥0∞=>0<r) hv
  rcases hr B hB hh with hzero | hl
  · have h0:e=ᵐ[(μ:Measure X)] 0:=by
      rw [Filter.EventuallyEq,ae_iff]
      simpa only [B,mem_ofPred_eq,Pi.zero_apply,pos_iff_ne_zero] using hzero
    exact (hn.ne' ((lintegral_eq_zero_iff he).2 h0)).elim
  · rw [ae_iff]
    change (μ:Measure X) Bᶜ=0
    rw [measure_compl hB (measure_ne_top _ _),measure_univ,hl,tsub_self]
variable (p:ℕ) [Fact p.Prime] [MeasurableSpace (o p)]
noncomputable def bc (r: {s:ℝ//0<s}) (x:o p):
    o p:=((diag2 r.val r.property.ne',1):a0 p)•x
noncomputable def aP (a:aQ) (x:o p):o p:=
  ar p a.1 a.2 a.2.property•x
noncomputable def aK (x:o p):o p:=
  a2 p 1•x
def ft (ν:ProbabilityMeasure (o p)):Prop:=
  ∀B:Set (o p),MeasurableSet B→
    ∀ᵐ x∂(ν:Measure (o p)),x∈B→
      ∀C:Set SL(2,ℚ_[p]),IsCompact C→∃g∉C,((1,g):a0 p)•x∈B
def df (ν:ProbabilityMeasure (o p)):Prop:=
  ∀r,MeasurePreserving (bc p r) (ν:Measure (o p)) ν
def kF (ν:ProbabilityMeasure (o p)):Prop:=
  ∀h:SL(2,ℝ),MeasurePreserving (fun x:o p=> ((h,1):a0 p)•x)
    (ν:Measure (o p)) ν
def aJ (ν:ProbabilityMeasure (o p)):Prop:=
  ∀a,MeasurePreserving (aP p a) (ν:Measure (o p)) ν
structure f2 (ν:ProbabilityMeasure (o p)) where
  component:o p→ProbabilityMeasure (o p)
  measurable_eval:∀B:Set (o p),MeasurableSet B→
    Measurable (fun x=> (component x:Measure (o p)) B)
  barycenter_eq:∀B:Set (o p),MeasurableSet B→
    (∫⁻ x,(component x:Measure (o p)) B∂(ν:Measure (o p)))=
      (ν:Measure (o p)) B
  ergodic_ae:∀ᵐ x∂(ν:Measure (o p)),
    df p (component x)∧b5 (bc p) (component x)
structure d5 (ν:ProbabilityMeasure (o p))
    extends f2 p ν where
  measurable_entropy:AEMeasurable (fun x=>a8 (aK p) (component x))
    (ν:Measure (o p))
  invariant_entropy:∀a,
    (fun x=>a8 (aK p) (component (aP p a x)))=ᵐ[
      (ν:Measure (o p))]
      (fun x=>a8 (aK p) (component x))
  zero_entropy_of_components_zero:
    (∀ᵐ x∂(ν:Measure (o p)),a8 (aK p) (component x)=0)→
      a8 (aK p) ν=0
theorem fO (ν:ProbabilityMeasure (o p))
    (hn:aJ p ν) (hl:b5 (aP p) ν)
    (D:d5 p ν)
    (hPos:0<a8 (aK p) ν):
    ∀ᵐ x∂(ν:Measure (o p)),0<a8 (aK p) (D.component x):=by
  let e (x:o p):=a8 (aK p) (D.component x)
  have he:AEMeasurable e (ν:Measure (o p)):=D.measurable_entropy
  let E:=he.mk e
  have h0:e=ᵐ[(ν:Measure (o p))] E:=he.ae_eq_mk
  have hInv (a:aQ): (fun x=>E (aP p a x))=ᵐ[
      (ν:Measure (o p))] E:=by
    have H:=h0.comp_tendsto (hn a).quasiMeasurePreserving.tendsto_ae
    exact H.symm.trans ((D.invariant_entropy a).trans h0)
  have hh:0<∫⁻ x,E x∂(ν:Measure (o p)):=by
    by_contra! hh
    have hr:=(lintegral_eq_zero_iff he.measurable_mk).1 (le_antisymm hh bot_le)
    exact hPos.ne' (D.zero_entropy_of_components_zero (h0.trans hr))
  filter_upwards [iZ hl E he.measurable_mk hInv hh,h0] with x hx ht
  change 0<e x
  rwa [ht]
def ep:Prop:=
  ∀ν:ProbabilityMeasure (o p),df p ν→ft p ν→
    ∀D:f2 p ν,
      (∀ᵐ x∂(ν:Measure (o p)),
        0<a8 (aK p) (D.component x))→
      kF p ν
variable [BorelSpace (o p)]
theorem bf (ν:ProbabilityMeasure (o p))
    (h0:aJ p ν):df p ν:=by
  intro r
  have H:=dS p ν h0 (r.val)⁻¹
    (inv_pos.mpr r.property) 0
  change MeasurePreserving
    (fun x:o p=> ((diag2 r.val r.property.ne',1):a0 p)•x)
    (ν:Measure (o p)) ν
  simpa only [zpow_zero,mul_one,inv_inv] using H
theorem j8 (ν:ProbabilityMeasure (o p))
    (h0:aJ p ν):ft p ν:=iK p ν h0
theorem h8 (ν:ProbabilityMeasure (o p))
    (h0:aJ p ν) (hn:b5 (aP p) ν)
    (D:d5 p ν) (hl:ep p)
    {K:Set (o p)} (hK:IsCompact K) (ht: (ν:Measure (o p)) K=1):
    a8 (aK p) ν=0:=by
  by_contra hPos
  have hh:=fO p ν h0 hn D
    (pos_iff_ne_zero.mpr hPos)
  have hr:=hl ν (bf p ν h0)
    (j8 p ν h0) D.tof2 hh
  exact (gK p ν hr hK).ne ht
end a1
end
section
namespace a1
open av af a9
open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal
local instance (p:ℕ) [Fact p.Prime]:T2Space (o p):=sliceQuotient_t2Space p
def dc (p:ℕ) [Fact p.Prime]:Prop:=
  ∀ (K:Set (o p)),IsCompact K→
    ∀ [MeasurableSpace (aa p K)] [BorelSpace (aa p K)],
      let f:=aN p K bb
      let I:={ν:ProbabilityMeasure (aa p K) |
        MeasurePreserving f (ν:Measure _) (ν:Measure _)}
      UpperSemicontinuousOn (a8 f) I∧
        ∀ν∈I,a8 f ν≠∞
def iX (p:ℕ) [Fact p.Prime]
    [MeasurableSpace (o p)]:Prop:=
  ∀ν:ProbabilityMeasure (o p),aJ p ν→
    b5 (aP p) ν→
    ∀K:Set (o p),IsCompact K→ (ν:Measure (o p)) K=1→
      Nonempty (d5 p ν)
private theorem i6 (p:ℕ) [Fact p.Prime]
    (K:Set (o p)) (hK:IsCompact K)
    [MeasurableSpace (aa p K)] [BorelSpace (aa p K)]
    (a:aQ):MeasurableEmbedding
      (aN p K a:aa p K→aa p K):=by
  let :CompactSpace (aa p K):=
    isCompact_iff_compactSpace.mp (b9 p K hK)
  apply ((aN p K a).continuous.isClosedEmbedding ?_).measurableEmbedding
  intro x y he
  apply Subtype.ext
  have hv:=congrArg Subtype.val he
  let s:=ar p a.1 a.2 a.2.property
  change s•x.val=s•y.val at hv
  have hh:=congrArg (fun z:o p=>s⁻¹•z) hv
  simpa only [inv_smul_smul] using hh
theorem dQ (p:ℕ) [Fact p.Prime]
    (K:Set (o p)) (hK:IsCompact K)
    [MeasurableSpace (o p)] [BorelSpace (o p)]
    [MeasurableSpace (aa p K)] [BorelSpace (aa p K)]
    (hH:dc p)
    (lf:∀ν:ProbabilityMeasure (o p),aJ p ν→
      b5 (aP p) ν→
      (ν:Measure (o p)) (aa p K)=1→
      a8 (aK p) ν=0):dimH (bJ p K)=0:=by
  apply dN p K hK
  by_contra! hpos
  let X:=aa p K
  let g:=aN p K
  let f:=g bb
  let I:={ν:ProbabilityMeasure X | MeasurePreserving f (ν:Measure X) ν}
  have hC:IsCompact (aa p K):=b9 p K hK
  let :CompactSpace X:=isCompact_iff_compactSpace.mp hC
  let :MetrizableSpace X:=cK p K hK
  let :MetricSpace X:=TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨ht,hY⟩:=hH K hK
  obtain ⟨hh,k,P,hN,hP,lg,_,hX⟩:=
    fN p K hK hpos
  have hz:0<a8 f hh:=
    hX.trans_le (bB f hh k P hP lg)
  let c:=a8 f hh
  let E:=I∩ (a8 f)⁻¹' Ici c
  have hF:IsClosed I:=by
    have hI:I={ν:ProbabilityMeasure X |
      ν.map f.continuous.measurable.aemeasurable=ν}:=by
      ext ν
      constructor
      · intro h0
        exact Subtype.ext h0.map_eq
      · intro h0
        exact ⟨f.continuous.measurable,congrArg Subtype.val h0⟩
    rw [hI]
    exact isClosed_eq (ProbabilityMeasure.continuous_map f.continuous) continuous_id
  have hE:IsClosed E:=by
    obtain ⟨V,hV,ih⟩:=upperSemicontinuousOn_iff_preimage_Ici.mp ht c
    change IsClosed (I∩ (a8 f)⁻¹' Ici c)
    rw [ih]
    exact hF.inter hV
  have hT (a:aQ) (ν:ProbabilityMeasure X) (h0:ν∈E) (n:ℕ):
      aF (g a) ν n∈E:=by
    have h:=jq f (g a)
      (eQ p K bb a)
      (i6 p K hK a) ν h0.1 n
    refine ⟨h.1,?_⟩
    change c≤a8 f (aF (g a) ν n)
    rw [h.2]
    exact h0.2
  have hU:E.Nonempty:=⟨hh,hN,show c≤a8 f hh from le_rfl⟩
  obtain ⟨hr,hO,hZ⟩:=dK
    p K hK E hE hU hT
  have hB:hr∈aS g:=
    fun a=> ⟨(g a).continuous.measurable,congrArg Subtype.val (hZ a)⟩
  have hl:aS g⊆I:=fun _ h=>h bb
  obtain ⟨μ,lh,lj,hM⟩:=gQ g bb
    (ht.mono hl) (fun ν h0=>hY ν (hl h0))
    ⟨hr,hB,hz.trans_le hO.2⟩
  let j:X→ o p:=Subtype.val
  have hj:MeasurableEmbedding j:=hC.isClosed.isClosedEmbedding_subtypeVal.measurableEmbedding
  let ν:=μ.map hj.measurable.aemeasurable
  have hn (a:aQ):Semiconj j (g a) (aP p a):=fun _=>rfl
  have hR:aJ p ν:=by
    intro a
    have hA:Measurable (aP p a):=(continuous_const_smul _).measurable
    refine ⟨hA,?_⟩
    change ((μ:Measure X).map j).map (aP p a)=(μ:Measure X).map j
    rw [Measure.map_map hA hj.measurable,← (hn a).comp_eq,
      ←Measure.map_map hj.measurable (g a).continuous.measurable,(lh a).map_eq]
  have hQ:b5 (aP p) ν:=
    b5.map hM j hj.measurable hn
  have hJ: (ν:Measure (o p)) (aa p K)=1:=by
    rw [ProbabilityMeasure.map_apply' _ _ hC.isClosed.measurableSet,
      show j⁻¹' aa p K=univ from eq_univ_of_forall (fun x=>x.property),measure_univ]
  have hv:Semiconj j f (aK p):=by
    intro x
    change j ((aN p K bb) x)=_
    rw [dd p K]
    rfl
  have hu:Measurable (aK p):=(continuous_const_smul _).measurable
  have hS:0<a8 (aK p) ν:=by
    rwa [cY μ j hj f _ hu hv]
  exact hS.ne' (lf ν hR hQ hJ)
theorem l9 (p:ℕ) [Fact p.Prime]
    (K:Set (o p)) (hK:IsCompact K)
    [MeasurableSpace (o p)] [BorelSpace (o p)]
    [MeasurableSpace (aa p K)] [BorelSpace (aa p K)]
    (hn:dc p) (hr:iX p)
    (ht:ep p):dimH (bJ p K)=0:=by
  apply dQ p K hK hn
  intro ν hl hh h0
  have hC:=b9 p K hK
  obtain ⟨D⟩:=hr ν hl hh _ hC h0
  exact h8 p ν hl hh D ht hC h0
end a1
end
section
namespace a1
open Filter Set Topology
open av
private theorem kM {G:Type*} [Group G] (a v:G) (j:ℕ):
    a* (a^j*v* (a^j)⁻¹)*a⁻¹=a^ (j+1)*v* (a^ (j+1))⁻¹:=by
  rw [pow_succ']
  group
theorem ie {G:Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (Γ:Subgroup G) {K:Set (G⧸Γ)} (hK:IsCompact K)
    {U:Set G} (hU:IsOpen U) (hu:1∈U) (hT:∀a∈U,a∈Γ→a=1)
    (a:G) (O:Set G) (hO:O∈𝓝 (1:G)):
    ∃V:Set G,IsOpen V∧1∈V∧V⊆O∧
      ∀ (x y:G⧸Γ) (n:ℕ),
        (∀j≤n,a^j•x∈K)→
        (∀j≤n,∃v∈V,v• (a^j•x)=a^j•y)→
        ∃v:G,∀j≤n,a^j*v* (a^j)⁻¹∈V∧
          (a^j*v* (a^j)⁻¹)• (a^j•x)=a^j•y:=by
  obtain ⟨W,hW,ht⟩:=d9 Γ hK hU hu hT
  let d (z:G×G):=z.1⁻¹*z.2
  have hd:Continuous d:=continuous_fst.inv.mul continuous_snd
  have hM:d⁻¹' W∈𝓝 ((1:G),(1:G)):=
    hd.continuousAt.preimage_mem_nhds (by simpa [d] using hW)
  obtain ⟨A,hA,B,hB,hAB⟩:=mem_nhds_prod_iff.mp hM
  let c (v:G):=a*v*a⁻¹
  have hc:Continuous c:=(continuous_const.mul continuous_id).mul continuous_const
  have hJ:c⁻¹' B∈𝓝 (1:G):=
    hc.continuousAt.preimage_mem_nhds (by simpa [c] using hB)
  obtain ⟨V,h0,hn,hr⟩:=mem_nhds_iff.mp (inter_mem (inter_mem hA hJ) hO)
  refine ⟨V,hn,hr,fun _ hv=> (h0 hv).2,?_⟩
  intro x y n hE hl
  obtain ⟨v,hv,hC⟩:=hl 0 (Nat.zero_le n)
  have hS:v•x=y:=by simpa using hC
  refine ⟨v,?_⟩
  have hh (j:ℕ): (a^j*v* (a^j)⁻¹)• (a^j•x)=a^j•y:=by
    calc
      (a^j*v* (a^j)⁻¹)• (a^j•x)=a^j• (v•x):=by
        rw [←mul_smul,inv_mul_cancel_right,mul_smul]
      _=a^j•y:=by rw [hS]
  intro j hj
  refine ⟨?_,hh j⟩
  induction j with
  | zero=>simpa using hv
  | succ j ih=>
    obtain ⟨w,hw,hR⟩:=hl (j+1) hj
    have hN:=ih (Nat.le_of_succ_le hj)
    let b:=a^(j+1)*v* (a^(j+1))⁻¹
    have hb:b∈B:=by
      change a^(j+1)*v* (a^(j+1))⁻¹∈B
      rw [←kM a v j]
      change c (a^j*v* (a^j)⁻¹)∈B
      exact (h0 hN).1.2
    have hQ:w∈A:=(h0 hw).1.1
    have hF:w⁻¹*b∈W:=@hAB (w,b) ⟨hQ,hb⟩
    have hz: (w⁻¹*b)• (a^(j+1)•x)=a^(j+1)•x:=by
      rw [mul_smul,show b• (a^(j+1)•x)=_ from hh (j+1),←hR,
        inv_smul_smul]
    have he:=ht _ (hE (j+1) hj) _ hF hz
    have hH:b=w:=by
      calc
        b=w* (w⁻¹*b):=(mul_inv_cancel_left w b).symm
        _=w:=by rw [he,mul_one]
    change b∈V
    rwa [hH]
end a1
end
section
namespace a1
open Set Matrix Matrix.SpecialLinearGroup Topology TopologicalSpace
open a9 av af
open scoped MatrixGroups Matrix.Norms.Elementwise
local instance {R:Type*} [NormedAddCommGroup R] [ProperSpace R]:
    ProperSpace (Matrix (Fin 2) (Fin 2) R):=
  inferInstanceAs (ProperSpace (Fin 2→Fin 2→R))
theorem bT (p:ℕ) [Fact p.Prime] (n:ℕ):
    (a2 p 1)^n=a2 p n:=by
  induction n with
  | zero=>rw [pow_zero,cb]
  | succ n ih=>rw [pow_succ',ih,cO p n]
def aU (a b:ℝ) (M:Matrix (Fin 2) (Fin 2) ℝ):
    Matrix (Fin 2) (Fin 2) ℝ:=
  !![M 0 0,a*M 0 1;b*M 1 0,M 1 1]
theorem ju:Continuous
    (fun z: (ℝ×ℝ)×Matrix (Fin 2) (Fin 2) ℝ=>aU z.1.1 z.1.2 z.2):=by
  apply continuous_matrix
  intro i j
  fin_cases i<;>fin_cases j<;>simp [aU]<;>fun_prop
theorem cA (p:ℕ) [Fact p.Prime] (n:ℕ) (g:a0 p):
    (↑((a2 p n*g* (a2 p n)⁻¹).1):Matrix (Fin 2) (Fin 2) ℝ)=
      aU (Real.exp (-2*(n:ℝ))) (Real.exp (2*(n:ℝ))) g.1.val:=by
  let e:=Real.exp (n:ℝ)
  have he:e≠0:=Real.exp_ne_zero _
  have h0:Real.exp (2*(n:ℝ))=e^2:=by rw [two_mul,Real.exp_add,pow_two]
  have hh:Real.exp (-2*(n:ℝ))=(e^2)⁻¹:=by
    rw [neg_mul,Real.exp_neg,h0]
  change (diag2 e⁻¹ (inv_ne_zero he)*g.1* (diag2 e⁻¹ (inv_ne_zero he))⁻¹).val=_
  simp only [diag2_inv,coe_mul,diag2_coe',inv_inv,h0,hh]
  ext i j
  fin_cases i<;>fin_cases j<;>
    simp [aU,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]<;>
    field_simp [he]
theorem d6 (p:ℕ) [Fact p.Prime] (n:ℕ) (g:a0 p):
    (a2 p n*g* (a2 p n)⁻¹).2=g.2:=by
  simp [a2]
theorem ip (p:ℕ) [Fact p.Prime] {j n:ℕ}
    (h0:j≤n) (g:a0 p):
    (↑((a2 p j*g* (a2 p j)⁻¹).1):Matrix (Fin 2) (Fin 2) ℝ)=
      aU (Real.exp (-2* (j:ℝ))) (Real.exp (-2* ((n-j:ℕ):ℝ)))
        (aU 1 (Real.exp (2*(n:ℝ))) g.1.val):=by
  rw [cA]
  have he:Real.exp (-(2* ((n-j:ℕ):ℝ)))*Real.exp (2*(n:ℝ))=Real.exp (2*(j:ℝ)):=by
    rw [←Real.exp_add,Nat.cast_sub h0]
    congr 1
    ring
  ext i k
  fin_cases i<;>fin_cases k<;>simp [aU,←mul_assoc,he]
theorem jc {A B C:Type*}
    [PseudoMetricSpace A] [PseudoMetricSpace B] [TopologicalSpace C]
    {K:Set A} (hK:IsCompact K) {L:Set B} (hL:IsCompact L)
    (F:A×B→C) (hF:Continuous F) {R:Set (C×C)} (hR:IsOpen R)
    (hrefl:∀c:C,(c,c)∈R):
    ∃δ:ℝ,0<δ∧∀a∈K,∀b∈L,∀a':A,dist a a'<δ→
      (F (a,b),F (a',b))∈R:=by
  let D:=(fun z:A×B=> (z,z)) '' (K×ˢ L)
  have hD:IsCompact D:=(hK.prod hL).image (continuous_id.prodMk continuous_id)
  let W:=(Prod.map F F)⁻¹' R
  have hW:IsOpen W:=hR.preimage (hF.prodMap hF)
  have hn:D⊆W:=by
    rintro z ⟨u,hu,rfl⟩
    exact hrefl (F u)
  obtain ⟨U,hU,_,h0⟩:=lebesgue_number_of_compact_open hD hW hn
  obtain ⟨δ,ht,hl⟩:=Metric.mem_uniformity_dist.mp hU
  refine ⟨δ,ht,fun a ha b hb a' hh=> ?_⟩
  have hr: ((a,b),(a,b))∈D:=⟨(a,b),⟨ha,hb⟩,rfl⟩
  change ((a,b),(a',b))∈W
  apply h0 _ hr
  apply hl
  simpa [Prod.dist_eq,dist_nonneg] using hh
abbrev c9 (p:ℕ) [Fact p.Prime]:=
  Matrix (Fin 2) (Fin 2) ℝ×Matrix (Fin 2) (Fin 2) ℚ_[p]
def ca (p:ℕ) [Fact p.Prime] (g:a0 p):c9 p:=
  (g.1.val,g.2.val)
theorem j4 (p:ℕ) [Fact p.Prime]:
    IsClosedEmbedding (ca p):=
  (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n:=Fin 2) (R:=ℝ)).prodMap
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n:=Fin 2) (R:=ℚ_[p]))
noncomputable def bk (p:ℕ) [Fact p.Prime] (n:ℕ) (g:a0 p):c9 p:=
  (aU 1 (Real.exp (2*(n:ℝ))) g.1.val,g.2.val)
theorem ja (p:ℕ) [Fact p.Prime]:
    ∃ (O:Set (a0 p)) (K:Set (c9 p)),O∈𝓝 (1:a0 p)∧IsCompact K∧
      (∀n (g:a0 p),g∈O→a2 p n*g* (a2 p n)⁻¹∈O→
        bk p n g∈K)∧
      ∀U:Set (a0 p),IsOpen U→ (1:a0 p)∈U→
        ∃δ>0,∀ {n j:ℕ},j≤n→∀g h:a0 p,
          bk p n g∈K→
          dist (bk p n g) (bk p n h)<δ→
          (a2 p j*h* (a2 p j)⁻¹)* (a2 p j*g* (a2 p j)⁻¹)⁻¹∈U:=by
  let e:=ca p
  have he:=j4 p
  let O:=e⁻¹' Metric.ball (e 1) 1
  let K:=Metric.closedBall (e 1).1 1×ˢ Metric.closedBall (e 1).2 1
  refine ⟨O,K,he.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ zero_lt_one),
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _),?_,?_⟩
  · intro n g h0 hn
    change dist (e g) (e 1)<1 at h0
    change dist (e (a2 p n*g* (a2 p n)⁻¹)) (e 1)<1 at hn
    rw [Prod.dist_eq,max_lt_iff] at h0 hn
    refine ⟨?_,Metric.mem_closedBall.mpr h0.2.le⟩
    apply Metric.mem_closedBall.mpr
    apply (dist_pi_le_iff zero_le_one).mpr
    intro i
    apply (dist_pi_le_iff zero_le_one).mpr
    intro j
    have cell {M N:Matrix (Fin 2) (Fin 2) ℝ} (h:dist M N≤1) (i j:Fin 2):
        dist (M i j) (N i j)≤1:=
      (dist_pi_le_iff zero_le_one).mp ((dist_pi_le_iff zero_le_one).mp h i) j
    have hh:=cell h0.1.le i j
    have hl:=cell hn.1.le i j
    change dist ((↑((a2 p n*g* (a2 p n)⁻¹).1):Matrix (Fin 2) (Fin 2) ℝ) i j)
      ((e 1).1 i j)≤1 at hl
    rw [cA] at hl
    fin_cases i<;>fin_cases j
    · simpa [bk,aU,e,ca] using hh
    · simpa [bk,aU,e,ca] using hh
    · simpa [bk,aU,e,ca] using hl
    · simpa [bk,aU,e,ca] using hh
  · intro U hU hE
    let ht:Set (a0 p×a0 p):={z | z.2*z.1⁻¹∈U}
    have hC:IsOpen ht:=hU.preimage (continuous_snd.mul continuous_fst.inv)
    have hA:=he.prodMap he
    obtain ⟨R,hR,hz⟩:=hA.isInducing.isOpen_iff.mp hC
    let R':=R∪ (range (Prod.map e e))ᶜ
    have hK:IsOpen R':=hR.union hA.isClosed_range.isOpen_compl
    have hrefl (x:c9 p): (x,x)∈R':=by
      by_cases hx: (x,x)∈range (Prod.map e e)
      · obtain ⟨⟨a,b⟩,hab⟩:=hx
        have hJ:e a=e b:=(congrArg Prod.fst hab).trans (congrArg Prod.snd hab).symm
        have hO:a=b:=he.injective hJ
        subst b
        apply Or.inl
        rw [←hab]
        change (a,a)∈ (Prod.map e e)⁻¹' R
        rw [hz]
        simpa [ht] using hE
      · exact Or.inr hx
    let S:Set (ℝ×ℝ):=Icc 0 1×ˢ Icc 0 1
    let F (z:c9 p× (ℝ×ℝ)):c9 p:=
      (aU z.2.1 z.2.2 z.1.1,z.1.2)
    have hF:Continuous F:=
      (ju.comp (continuous_snd.prodMk continuous_fst.fst)).prodMk
        continuous_fst.snd
    obtain ⟨δ,hM,hB⟩:=jc
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
      (isCompact_Icc.prod isCompact_Icc) F hF hK hrefl
    refine ⟨δ,hM,fun {n j} hj g h hg hdist=> ?_⟩
    let τ:=(Real.exp (-2*(j:ℝ)),Real.exp (-2*((n-j:ℕ):ℝ)))
    have hN:τ∈S:=by
      constructor <;>exact ⟨Real.exp_nonneg _,Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))⟩
    let C (v:a0 p):=a2 p j*v* (a2 p j)⁻¹
    have hu (v:a0 p):F (bk p n v,τ)=e (C v):=by
      apply Prod.ext
      · exact (ip p hj v).symm
      · exact congrArg Subtype.val (d6 p j v).symm
    have hv:=hB _ hg τ hN _ hdist
    rw [hu,hu] at hv
    have hr: (e (C g),e (C h))∈R:=hv.resolve_right (fun hH=>hH ⟨(C g,C h),rfl⟩)
    change (C g,C h)∈ht
    exact hz▸hr
end a1
end
section
namespace a1
open Set Filter Topology
open a9 av af
open scoped Matrix.Norms.Elementwise
theorem gl (p:ℕ) [Fact p.Prime]
    (K:Set (o p)) (hK:IsCompact K):
    ∃V:Set (a0 p),IsOpen V∧1∈V∧
      ∀U:Set (a0 p),IsOpen U→ (1:a0 p)∈U→
        ∃N:ℕ,∀ (x:o p) (S:Set (o p)) (n:ℕ),
          (∀j≤n,a2 p j•x∈K)→
          (∀y∈S,∀j≤n,∃v∈V,v• (a2 p j•x)=a2 p j•y)→
          ∃T:Finset (o p),T.card≤N∧ (↑T:Set (o p))⊆S∧
            ∀y∈S,∃z∈T,∀j≤n,
              ∃u∈U,u• (a2 p j•z)=a2 p j•y:=by
  classical
  obtain ⟨O,A,hO,hA,hQ,hr⟩:=ja p
  obtain ⟨W,hW,hJ,hS⟩:=ck p
  obtain ⟨V,hV,hH,hl,hlift⟩:=ie
    (diagonal p).range hK hW hJ hS (a2 p 1) O hO
  refine ⟨V,hV,hH,fun U hU hF=> ?_⟩
  obtain ⟨δ,hX,ht⟩:=hr U hU hF
  obtain ⟨B,_,hh,hv⟩:=hA.finite_cover_balls (half_pos hX)
  let h0:=hh.toFinset
  refine ⟨h0.card,fun x S n hR hE=> ?_⟩
  have lifts (y:S):∃v:a0 p,∀j≤n,
      a2 p j*v* (a2 p j)⁻¹∈V∧
        (a2 p j*v* (a2 p j)⁻¹)• (a2 p j•x)=a2 p j• (y:o p):=by
    simpa only [bT] using hlift x y n
      (by simpa only [bT] using hR)
      (by simpa only [bT] using hE y y.property)
  choose g hg using lifts
  let φ (y:S):=bk p n (g y)
  have hn (y:S):φ y∈A:=hQ n (g y) (hl (by
    simpa only [cb,one_mul,inv_one,mul_one] using (hg y 0 (Nat.zero_le n)).1))
    (hl (hg y n le_rfl).1)
  let good:=h0.filter fun b=>∃y:S,dist (φ y) b<δ/2
  have hC (b:good):∃y:S,dist (φ y) b.val<δ/2:=(Finset.mem_filter.mp b.property).2
  choose select hz using hC
  let T:=good.attach.image fun b=> (select b:o p)
  have hT:T.card≤h0.card:=Finset.card_image_le.trans
    ((show good.attach.card=good.card from Finset.card_attach).le.trans (Finset.card_filter_le _ _))
  refine ⟨T,hT,?_,?_⟩
  · intro y hy
    obtain ⟨b,_,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact (select b).property
  · intro y hy
    let a:S:=⟨y,hy⟩
    obtain ⟨b,hb,hM⟩:=mem_iUnion₂.mp (hv (hn a))
    have hB:dist (φ a) b<δ/2:=hM
    let index:good:=⟨b,Finset.mem_filter.mpr ⟨hh.mem_toFinset.mpr hb,a,hB⟩⟩
    let c:=select index
    refine ⟨c,Finset.mem_image_of_mem _ (Finset.mem_attach _ index),fun j hj=> ?_⟩
    have hN:dist (φ c) (φ a)<δ:=
      (dist_triangle_right _ _ b).trans_lt (by linarith [hz index])
    let h₁:=a2 p j*g c* (a2 p j)⁻¹
    let h₂:=a2 p j*g a* (a2 p j)⁻¹
    have hu:h₂*h₁⁻¹∈U:=ht hj (g c) (g a) (hn c) hN
    refine ⟨h₂*h₁⁻¹,hu,?_⟩
    rw [mul_smul,← (hg c j hj).2,inv_smul_smul,(hg a j hj).2]
theorem f0 {G Z:Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
    {Y:Set Z} (hY:IsCompact Y) (D:MetricSpace Y)
    (hD:D.toUniformSpace.toTopologicalSpace=(inferInstance:TopologicalSpace Y))
    {δ:ℝ} (hA:0<δ):
    ∃U:Set G,IsOpen U∧1∈U∧∀g∈U,∀x y:Y,
      g•x.val=y.val→@dist Y D.toDist x y<δ:=by
  let R:Set (Y×Y):={w | @dist Y D.toDist w.1 w.2<δ}
  have hR:IsOpen R:=by
    have hr:=congrArg (fun t:TopologicalSpace Y=>@instTopologicalSpaceProd Y Y t t) hD
    have hl:@IsOpen (Y×Y) (@instTopologicalSpaceProd Y Y
        D.toUniformSpace.toTopologicalSpace D.toUniformSpace.toTopologicalSpace) R:=by
      let :MetricSpace Y:=D
      let :TopologicalSpace Y:=D.toUniformSpace.toTopologicalSpace
      exact isOpen_lt (continuous_fst.dist continuous_snd) continuous_const
    exact hr▸hl
  let j:Y→Z:=Subtype.val
  have hj:Topology.IsInducing j:=Topology.IsInducing.subtypeVal
  obtain ⟨O,hO,hh⟩:=(hj.prodMap hj).isOpen_iff.mp hR
  let T:Set (G×Y):=(fun z:G×Y=> (z.2.val,z.1•z.2.val))⁻¹' O
  have hT:IsOpen T:=
    hO.preimage ((continuous_subtype_val.comp continuous_snd).prodMk
      (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)))
  have hn: {(1:G)}×ˢ (univ:Set Y)⊆T:=by
    rintro ⟨g,x⟩ ⟨hg,_⟩
    have hg':g=1:=Set.mem_singleton_iff.mp hg
    subst g
    change (x.val,(1:G)•x.val)∈O
    rw [one_smul]
    change (x,x)∈ (Prod.map j j)⁻¹' O
    rw [hh]
    change @dist Y D.toDist x x<δ
    have hz:@dist Y D.toDist x x=0:=@dist_self Y D.toPseudoMetricSpace x
    rwa [hz]
  let :CompactSpace Y:=isCompact_iff_compactSpace.mp hY
  obtain ⟨U,W,hU,_,ht,hW,hu⟩:=generalized_tube_lemma isCompact_singleton isCompact_univ hT hn
  refine ⟨U,hU,ht (mem_singleton _),fun g hg x y hv=> ?_⟩
  have h0: (x.val,g•x.val)∈O:=hu (show (g,x)∈U×ˢ W from ⟨hg,hW (mem_univ _)⟩)
  rw [hv] at h0
  change (x,y)∈R
  exact hh▸h0
private theorem cB (p:ℕ) [Fact p.Prime] (Y:Set (o p))
    (hInv:MapsTo (fun x=>a2 p 1•x) Y Y) (j:ℕ) (x:Y):
    (((b7 p Y hInv)^[j]) x:o p)=a2 p j•x.val:=by
  induction j with
  | zero=>simp [cb]
  | succ j ih=>
    rw [Function.iterate_succ_apply']
    change a2 p 1• (((b7 p Y hInv)^[j]) x:o p)=_
    rw [ih,←mul_smul,cO p j]
theorem fH (p:ℕ) [Fact p.Prime]
    (Y:Set (o p)) (hY:IsCompact Y) (D:MetricSpace Y)
    (hD:D.toUniformSpace.toTopologicalSpace=(inferInstance:TopologicalSpace Y))
    (hInv:MapsTo (fun x=>a2 p 1•x) Y Y):
    letI:MetricSpace Y:=D
    let f:=b7 p Y hInv
    ∃ε>0,∀δ>0,∃N:ℕ,∀ (x:Y) (S:Set Y) (n:ℕ),
      (∀y∈S,∀j≤n,dist ((f^[j]) x) ((f^[j]) y)<ε)→
      ∃T:Finset Y,T.card≤N∧ (↑T:Set Y)⊆S∧
        ∀y∈S,∃z∈T,∀j≤n,dist ((f^[j]) z) ((f^[j]) y)<δ:=by
  classical
  let :T2Space (o p):=sliceQuotient_t2Space p
  obtain ⟨V,hV,hE,hl⟩:=gl p Y hY
  let R:SetRel Y Y:={z | ∃v∈V,v• (z.1:o p)=(z.2:o p)}
  let :CompactSpace Y:=isCompact_iff_compactSpace.mp hY
  let G:UniformSpace Y:=uniformSpaceOfCompactR1
  have hR:R∈@uniformity Y G:=
    dV (diagonal p).range hY (hV.mem_nhds hE)
  have hU:G=D.toUniformSpace:=unique_uniformity_of_compact rfl hD
  rw [hU] at hR
  let :MetricSpace Y:=D
  obtain ⟨ε,hε,hH⟩:=Metric.mem_uniformity_dist.mp hR
  refine ⟨ε,hε,fun δ hK=> ?_⟩
  obtain ⟨U,hn,hC,hF⟩:=f0 (G:=a0 p) hY D hD hK
  obtain ⟨N,hN⟩:=hl U hn hC
  refine ⟨N,fun x S n hS=> ?_⟩
  let f:=b7 p Y hInv
  let j:Y→ o p:=Subtype.val
  obtain ⟨A,hA,hJ,h0⟩:=hN x (j '' S) n
    (fun t _=>cB p Y hInv t x▸ ((f^[t]) x).property) (by
      rintro _ ⟨y,hy,rfl⟩ t ht
      have h:=hH (hS y hy t ht)
      change ∃v∈V,v•j ((f^[t]) x)=j ((f^[t]) y) at h
      simpa only [j,f,cB] using h)
  have hB (z:A):∃w∈S,j w=z.val:=hJ z.property
  choose lift hv hh using hB
  let T:=A.attach.image lift
  have hT:T.card≤N:=Finset.card_image_le.trans (Finset.card_attach.le.trans hA)
  refine ⟨T,hT,?_,?_⟩
  · intro y hy
    obtain ⟨z,_,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact hv z
  · intro y hy
    obtain ⟨z,hz,hr⟩:=h0 (j y) ⟨y,hy,rfl⟩
    let zA:A:=⟨z,hz⟩
    refine ⟨lift zA,Finset.mem_image_of_mem _ (Finset.mem_attach _ zA),fun t ht=> ?_⟩
    obtain ⟨u,hu,heq⟩:=hr t ht
    apply hF u hu
    rw [cB,cB]
    change u• (a2 p t•j (lift zA))=a2 p t•j y
    rw [show j (lift zA)=z from hh zA]
    exact heq
end a1
end
section
namespace a1
open Set Finset Filter Function MeasureTheory
open scoped ENNReal Topology
variable {X α β:Type*}
private def a7 (a:X→α) (i:α):Set X:=a⁻¹' {i}
private theorem bu (a:X→α) (x:X): ∃! i,x∈a7 a i:=
  ⟨a x,rfl,fun _ h=>h.symm⟩
private noncomputable def bz (P:α→Set X) (hP:∀x:X, ∃! i,x∈P i):X→α:=
  fun x=>Classical.choose (hP x)
private theorem bD (P:α→Set X) (hP:∀x:X, ∃! i,x∈P i):
    a7 (bz P hP)=P:=by
  ext i x
  have h:=Classical.choose_spec (hP x)
  change Classical.choose (hP x)=i↔x∈P i
  exact ⟨fun he=>he▸h.1,fun hx=> (h.2 _ hx).symm⟩
private theorem bK (a:X→α) (b:X→β) (i:α×β):
    a7 (fun x=> (a x,b x)) i=a7 a i.1∩a7 b i.2:=by
  ext x
  simp [a7,Prod.ext_iff]
private theorem bx (a:X→α) (f:X→X) (n:ℕ):
    a7 (fun x (t:Fin n)=>a ((f^[t.val]) x))=
      a6 f (a7 a) (n:=n):=by
  ext w x
  simp [a7,a6,funext_iff]
variable [MeasurableSpace X]
private theorem cN [Fintype α] [Fintype β]
    (μ:ProbabilityMeasure X) (a:X→α) (b:X→β)
    (ha:∀i,MeasurableSet (a7 a i)) (hb:∀i,MeasurableSet (a7 b i)):
    a3 (a7 (fun x=> (a x,b x))) μ≤
      a3 (a7 a) μ+a3 (a7 b) μ:=by
  rw [funext (bK a b)]
  exact eM μ _ _ (bu a) (bu b) ha hb
private theorem di [Fintype α] [Fintype β] [Nonempty α]
    (μ:ProbabilityMeasure X) (a:X→α) (b:X→β)
    (hb:∀i,MeasurableSet (a7 b i))
    (h0:∀x y,b x=b y→a x=a y):
    a3 (a7 a) μ≤a3 (a7 b) μ:=by
  classical
  let decode (i:β):α:=if h:∃x,b x=i then a (Classical.choose h) else Classical.arbitrary α
  refine ej μ _ _ decode
    (bu a) (bu b) hb fun i x hx=> ?_
  change b x=i at hx
  change a x=decode i
  have hi:∃z,b z=i:=⟨x,hx⟩
  simp only [decode,dif_pos hi]
  exact h0 x (Classical.choose hi) (hx.trans (Classical.choose_spec hi).symm)
private theorem d2 [Fintype α] (μ:ProbabilityMeasure X)
    (f:X→X) (hf:MeasurePreserving f (μ:Measure X) μ) (P:α→Set X)
    (hP:∀x:X, ∃! i,x∈P i) (hm:∀i,MeasurableSet (P i)):
    ∀n:ℕ,a3 (a6 f P (n:=n)) μ≤ (n:ℝ)*a3 P μ:=by
  classical
  intro n
  induction n with
  | zero=>
    have hh:Nonempty (Fin 0→α):=⟨Fin.elim0⟩
    have h:=cx μ (a6 f P (n:=0))
      (bh f P hP _) (aT f hf.measurable P hm)
    simpa [Fintype.card_fun] using h
  | succ n ih=>
    have h:=db μ f hf.measurable P hP hm n 1
    have he:μ.map (hf.measurable.iterate n).aemeasurable=μ:=by
      apply Subtype.ext
      exact (hf.iterate n).map_eq
    rw [he] at h
    have h0:a3 (a6 f P (n:=1)) μ=a3 P μ:=by
      unfold a3
      have heq (w:Fin 1→α):a6 f P w=P (w 0):=by
        ext x
        simp only [a6,mem_iInter,Set.mem_preimage]
        refine ⟨fun h=>h 0,fun h t=> ?_⟩
        rw [Subsingleton.elim t 0]
        exact h
      simp_rw [heq]
      exact Equiv.sum_comp (Equiv.funUnique (Fin 1) α) (fun i=>
        Real.negMulLog (((μ:Measure X) (P i)).toReal))
    rw [h0] at h
    rw [Nat.cast_succ,add_mul,one_mul]
    exact h.trans (add_le_add ih le_rfl)
private theorem k7 {Y W:Type*} [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [Fintype W]
    (f:C(Y,Y)) (w:Y→W) (hw:∀i,MeasurableSet (a7 w i))
    (n N:ℕ) (δ:ℝ) (T:W→Finset Y) (hT:∀i,(T i).card≤N)
    (ht:∀x:Y,∃z∈T (w x),∀j≤n,dist ((f^[j]) z) ((f^[j]) x)<δ):
    ∃c:Y→Fin (N+1),(∀i,MeasurableSet (a7 c i))∧
      ∀x y,w x=w y→c x=c y→∀j≤n,dist ((f^[j]) x) ((f^[j]) y)<2*δ:=by
  classical
  let e (i:W):T i→Fin (N+1):=fun z=>
    Fin.castLE (by simpa using (hT i).trans (Nat.le_succ N)) (Fintype.equivFin (T i) z)
  have he (i:W):Injective (e i):=(Fin.castLE_injective _).comp (Fintype.equivFin (T i)).injective
  let h0 (z:Y):Set Y:=⋂t:Fin (n+1),{x | dist ((f^[t.val]) z) ((f^[t.val]) x)<δ}
  have hu (z:Y):MeasurableSet (h0 z):=by
    apply MeasurableSet.iInter
    intro t
    exact (isOpen_lt (continuous_const.dist (f.continuous.iterate t.val)) continuous_const).measurableSet
  let hl (k:ℕ):=⋃i:W,⋃z:T i,
    if (e i z).val=k then a7 w i∩h0 z else ∅
  have hn (k:ℕ):MeasurableSet (hl k):=by
    apply MeasurableSet.iUnion
    intro i
    apply MeasurableSet.iUnion
    intro z
    split_ifs
    · exact (hw i).inter (hu z)
    · exact MeasurableSet.empty
  have hh (x:Y) (k:ℕ):x∈hl k↔
      ∃z:T (w x),(e (w x) z).val=k∧x∈h0 z:=by
    constructor
    · intro hx
      obtain ⟨i,z,hz⟩:=Set.mem_iUnion.mp hx |>.imp fun _ h=>Set.mem_iUnion.mp h
      split_ifs at hz with hez
      · have hi:w x=i:=hz.1
        subst i
        exact ⟨z,hez,hz.2⟩
      · exact hz.elim
    · rintro ⟨z,hz,hr⟩
      exact Set.mem_iUnion.mpr ⟨w x,Set.mem_iUnion.mpr ⟨z,by simp [hz,hr,a7]⟩⟩
  have hex (x:Y):∃k:ℕ,x∈hl k:=by
    obtain ⟨z,hz,hv⟩:=ht x
    refine ⟨(e (w x) ⟨z,hz⟩).val,(hh x _).mpr ⟨⟨z,hz⟩,rfl,?_⟩⟩
    exact Set.mem_iInter.mpr fun t=>hv t.val (Nat.le_of_lt_succ t.isLt)
  let c (x:Y):Fin (N+1):=⟨Nat.find (hex x),by
    obtain ⟨z,hz,_⟩:=(hh x _).mp (Nat.find_spec (hex x))
    rw [←hz]
    exact (e _ z).isLt⟩
  have hc:Measurable fun x=>Nat.find (hex x):=measurable_find hex hn
  refine ⟨c,fun i=> ?_,fun x y hE hB j hj=> ?_⟩
  · have hA:a7 c i=(fun x=>Nat.find (hex x))⁻¹' {i.val}:=by
      ext x
      simp [a7,c,Fin.ext_iff]
    rw [hA]
    exact hc (measurableSet_singleton i.val)
  · have hx:∃z:T (w x),(e (w x) z).val=(c x).val∧x∈h0 z:=
      (hh x _).mp (Nat.find_spec (hex x))
    have hy:∃z:T (w y),(e (w y) z).val=(c y).val∧y∈h0 z:=
      (hh y _).mp (Nat.find_spec (hex y))
    rw [←hE,←hB] at hy
    obtain ⟨z,hz,hJ⟩:=hx
    obtain ⟨z',hH,hK⟩:=hy
    have hN:=he _ (Fin.ext (hz.trans hH.symm))
    subst z'
    have hC:=Set.mem_iInter.mp hJ (⟨j,Nat.lt_succ_of_le hj⟩:Fin (n+1))
    have hF:=Set.mem_iInter.mp hK (⟨j,Nat.lt_succ_of_le hj⟩:Fin (n+1))
    change dist ((f^[j]) z.val) ((f^[j]) x)<δ at hC
    change dist ((f^[j]) z.val) ((f^[j]) y)<δ at hF
    have hM:=dist_triangle_left ((f^[j]) x) ((f^[j]) y) ((f^[j]) z.val)
    linarith
private def aV {k:ℕ} (Q C:Fin k→Set X) (i:Option (Fin k)):Set X:=
  i.elim (⋃j,C j) (fun j=>Q j\ (⋃a,C a))
omit [MeasurableSpace X] in
private theorem aM {k:ℕ} (Q C:Fin k→Set X)
    (hQ:∀x:X, ∃! i:Fin k,x∈Q i) (x:X):
    ∃! i,x∈aV Q C i:=by
  by_cases hx:x∈⋃j,C j
  · refine ⟨none,hx,?_⟩
    rintro (_|i) hi
    · rfl
    · exact (hi.2 hx).elim
  · obtain ⟨i,hi,hu⟩:=hQ x
    refine ⟨some i,⟨hi,hx⟩,?_⟩
    rintro (_|j) hj
    · exact (hx hj).elim
    · exact congrArg some (hu j hj.1)
private theorem cF {k:ℕ} (Q C:Fin k→Set X)
    (hQ:∀i,MeasurableSet (Q i)) (hC:∀i,MeasurableSet (C i))
    (i:Option (Fin k)):MeasurableSet (aV Q C i):=by
  cases i with
  | none=>exact MeasurableSet.iUnion hC
  | some i=>exact (hQ i).diff (MeasurableSet.iUnion hC)
private theorem cU {Y:Type*} [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ:ProbabilityMeasure Y) {k:ℕ} (Q:Fin k→Set Y)
    (hQ:∀x:Y, ∃! i:Fin k,x∈Q i) (hm:∀i,MeasurableSet (Q i))
    (η:ℝ) (hη:0<η):
    ∃C:Fin k→Set Y,(∀i,IsCompact (C i))∧ (∀i,C i⊆Q i)∧
      a3 (aV Q C) μ<η:=by
  let t:=η/ ((k+1:ℕ):ℝ)
  have ht:0<t:=by dsimp [t];positivity
  have hh (a:ℝ) (ha:Real.negMulLog a=0):
      ∃δ>0,∀b:ℝ,dist b a<δ→Real.negMulLog b<t:=by
    obtain ⟨δ,hv,h⟩:=Metric.continuousAt_iff.mp Real.continuous_negMulLog.continuousAt t ht
    exact ⟨δ,hv,fun b hb=>by simpa [ha,Real.dist_eq,abs_of_nonneg] using
      (lt_of_le_of_lt (le_abs_self (Real.negMulLog b)) (by simpa [Real.dist_eq,ha] using h hb))⟩
  obtain ⟨δ₀,hH,hz⟩:=hh 0 Real.negMulLog_zero
  obtain ⟨hO,hJ,hA⟩:=hh 1 Real.negMulLog_one
  let δ:=min δ₀ hO
  have hv:0<δ:=lt_min hH hJ
  let s:=δ/ ((k+1:ℕ):ℝ)
  have hs:0<s:=by dsimp [s];positivity
  have hK (i:Fin k):=(hm i).exists_isCompact_sdiff_lt
    (μ:=(μ:Measure Y)) (measure_ne_top _ _) (ENNReal.ofReal_pos.mpr hs).ne'
  choose C hu hC hB using hK
  refine ⟨C,hC,hu,?_⟩
  let G:=⋃i,C i
  have hG:MeasurableSet G:=MeasurableSet.iUnion fun i=> (hC i).isClosed.measurableSet
  have hF:Gᶜ=⋃i,Q i\C i:=by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,_⟩:=hQ x
      exact Set.mem_iUnion.mpr ⟨i,hi,fun hr=>hx (Set.mem_iUnion.mpr ⟨i,hr⟩)⟩
    · intro hx
      obtain ⟨i,hi,hn⟩:=Set.mem_iUnion.mp hx
      intro h0
      obtain ⟨j,hj⟩:=Set.mem_iUnion.mp h0
      have he:=(hQ x).unique (hu j hj) hi
      subst j
      exact hn hj
  let ν:Measure Y:=μ
  have hM:ν Gᶜ≤ (k:ℝ≥0∞)*ENNReal.ofReal s:=by
    rw [hF]
    refine (measure_iUnion_fintype_le ν _).trans ?_
    calc
      (∑i:Fin k,ν (Q i\C i))≤∑_i:Fin k,ENNReal.ofReal s:=
        Finset.sum_le_sum fun i _=> (hB i).le
      _=_:=by simp [nsmul_eq_mul]
  have hE: (ν Gᶜ).toReal≤ (k:ℝ)*s:=by
    have h:=ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) hM
    simpa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hs.le] using h
  have hl: (ν Gᶜ).toReal<δ:=hE.trans_lt (by
    unfold s
    rw [←mul_div_assoc]
    apply (div_lt_iff₀ (by positivity)).mpr
    push_cast
    nlinarith)
  have hR: (ν G).toReal+ (ν Gᶜ).toReal=1:=by
    rw [←ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measure_add_measure_compl hG,measure_univ,ENNReal.toReal_one]
  have h0:Real.negMulLog ((ν G).toReal)<t:=by
    apply hA
    rw [Real.dist_eq,show (ν G).toReal-1=-(ν Gᶜ).toReal by linarith,
      abs_neg,abs_of_nonneg ENNReal.toReal_nonneg]
    exact hl.trans_le (min_le_right _ _)
  have hN (i:Option (Fin k)):Real.negMulLog ((ν (aV Q C i)).toReal)<t:=by
    cases i with
    | none=>exact h0
    | some i=>
      apply hz
      rw [Real.dist_eq,sub_zero,abs_of_nonneg ENNReal.toReal_nonneg]
      have h:=ENNReal.toReal_mono (measure_ne_top ν Gᶜ) (measure_mono (μ:=ν)
        (show aV Q C (some i)⊆Gᶜ from fun _ hx=>hx.2))
      exact h.trans_lt (hl.trans_le (min_le_left _ _))
  change ∑i:Option (Fin k),Real.negMulLog ((ν (aV Q C i)).toReal)<η
  calc
    _<∑_i:Option (Fin k),t:=Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _=>hN i)
    _=_:=by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_option,Fintype.card_fin,nsmul_eq_mul,t]
      field_simp
def cD {Y:Type*} [MetricSpace Y] (f:Y→Y) (ε:ℝ):Prop:=
  ∀δ>0,∃N:ℕ,∀ (x:Y) (S:Set Y) (n:ℕ),
    (∀y∈S,∀j≤n,dist ((f^[j]) x) ((f^[j]) y)<ε)→
    ∃T:Finset Y,T.card≤N∧ (↑T:Set Y)⊆S∧
      ∀y∈S,∃z∈T,∀j≤n,dist ((f^[j]) z) ((f^[j]) y)<δ
private theorem cZ {Y:Type*} [MetricSpace Y] {k:ℕ}
    (Q C:Fin k→Set Y) (hQ:∀x:Y, ∃! i:Fin k,x∈Q i)
    (hC:∀i,IsCompact (C i)) (h0:∀i,C i⊆Q i):
    ∃δ>0,∀i j,i≠j→∀x∈C i,∀y∈C j,2*δ≤dist x y:=by
  classical
  let D:=⋃i,⋃j,if i=j then ∅ else C i×ˢ C j
  have hD:IsCompact D:=by
    apply isCompact_iUnion
    intro i
    apply isCompact_iUnion
    intro j
    split_ifs
    · exact isCompact_empty
    · exact (hC i).prod (hC j)
  by_cases hd:D.Nonempty
  · obtain ⟨z,hz,hn⟩:=hD.exists_isMinOn hd (continuous_fst.dist continuous_snd).continuousOn
    obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hz
    obtain ⟨j,hj⟩:=Set.mem_iUnion.mp hi
    have hh:i≠j:=by
      intro he
      simp [he] at hj
    simp only [if_neg hh] at hj
    have hl:0<dist z.1 z.2:=dist_pos.mpr fun he=>
      hh ((hQ z.1).unique (h0 i hj.1) (he▸h0 j hj.2))
    refine ⟨dist z.1 z.2/2,half_pos hl,fun i j hij x hx y hy=> ?_⟩
    have hr: (x,y)∈D:=Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,by simp [hij,hx,hy]⟩⟩
    linarith [show dist z.1 z.2≤dist x y from hn hr]
  · refine ⟨1,zero_lt_one,fun i j hij x hx y hy=> ?_⟩
    exact (hd ⟨(x,y),Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,by simp [hij,hx,hy]⟩⟩⟩).elim
private theorem gT {Y:Type*} [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (f:C(Y,Y)) (μ:ProbabilityMeasure Y)
    (hv:MeasurePreserving f (μ:Measure Y) μ) {ε:ℝ} (hR:cD f ε)
    {k l:ℕ} (P:Fin k→Set Y) (Q C:Fin l→Set Y)
    (hP:∀x:Y, ∃! i:Fin k,x∈P i) (hQ:∀x:Y, ∃! i:Fin l,x∈Q i)
    (ih:∀i,MeasurableSet (P i)) (lf:∀i,MeasurableSet (Q i))
    (hU:∀i x y,x∈P i→y∈P i→dist x y<ε)
    (hC:∀i,IsCompact (C i)) (hl:∀i,C i⊆Q i):
    ∃N:ℕ,∀n:ℕ,
      a3 (a6 f Q (n:=n+1)) μ≤
        a3 (a6 f P (n:=n+1)) μ+Real.log ((N+1:ℕ):ℝ)+
          ((n+1:ℕ):ℝ)*a3 (aV Q C) μ:=by
  classical
  obtain ⟨δ,ll,hV⟩:=cZ Q C hQ hC hl
  obtain ⟨N,hN⟩:=hR δ ll
  refine ⟨N,fun n=> ?_⟩
  let p:=bz P hP
  let q:=bz Q hQ
  let A:=aV Q C
  let G:=⋃i,C i
  let e:=bz A (aM Q C hQ)
  have hZ:a7 e=A:=bD _ _
  have lj:a7 q=Q:=bD _ _
  have lh:a7 p=P:=bD _ _
  have hF:∀i,MeasurableSet (A i):=cF Q C lf
    (fun i=> (hC i).isClosed.measurableSet)
  let w (x:Y) (t:Fin (n+1)):=p ((f^[t.val]) x)
  let v (x:Y) (t:Fin (n+1)):=q ((f^[t.val]) x)
  let r (x:Y) (t:Fin (n+1)):=e ((f^[t.val]) x)
  have hu:a7 w=a6 f P (n:=n+1):=by
    dsimp only [w]
    rw [bx,lh]
  have lk:a7 v=a6 f Q (n:=n+1):=by
    dsimp only [v]
    rw [bx,lj]
  have hJ:a7 r=a6 f A (n:=n+1):=by
    dsimp only [r]
    rw [bx,hZ]
  have ht:∀i,MeasurableSet (a7 w i):=hu▸aT f hv.measurable P ih
  have hH:∀i,MeasurableSet (a7 r i):=hJ▸aT f hv.measurable A hF
  have hex (a:Fin (n+1)→Fin k):∃T:Finset Y,T.card≤N∧
      ∀x∈a7 w a,∃z∈T,∀j≤n,dist ((f^[j]) z) ((f^[j]) x)<δ:=by
    by_cases h: (a7 w a).Nonempty
    · obtain ⟨z,hz⟩:=h
      have H (x:Y) (hx:x∈a7 w a) (j:ℕ) (hj:j≤n):
          dist ((f^[j]) z) ((f^[j]) x)<ε:=by
        rw [hu] at hz hx
        let t:Fin (n+1):=⟨j,Nat.lt_succ_of_le hj⟩
        exact hU (a t) _ _ (Set.mem_iInter.mp hz t) (Set.mem_iInter.mp hx t)
      obtain ⟨T,hT,_,hc⟩:=hN z (a7 w a) n H
      exact ⟨T,hT,hc⟩
    · exact ⟨∅,by simp,fun x hx=> (h ⟨x,hx⟩).elim⟩
  choose T hT hX using hex
  obtain ⟨c,hn,hc⟩:=k7 f w ht n N δ T hT (fun x=>hX (w x) x rfl)
  have hO (x y:Y) (heq: (w x,c x,r x)=(w y,c y,r y)):v x=v y:=by
    have hw:=congrArg Prod.fst heq
    have hY:=congrArg (fun z=>z.2.1) heq
    have hr:=congrArg (fun z=>z.2.2) heq
    funext t
    let b:=(f^[t.val]) x
    let d:=(f^[t.val]) y
    have he:e b=e d:=congrFun hr t
    have hh (a:Y):a∈Q (q a):=Classical.choose_spec (hQ a) |>.1
    have hE (a:Y) (ha:a∈G):e a=none:=
      (aM Q C hQ a).unique (Classical.choose_spec (aM Q C hQ a)).1 ha
    have h0 (a:Y) (ha:a∉G):e a=some (q a):=
      (aM Q C hQ a).unique (Classical.choose_spec (aM Q C hQ a)).1
        ⟨hh a,ha⟩
    change q b=q d
    by_cases hb:b∈G
    · have hd:d∈G:=by
        by_contra hd
        rw [hE _ hb,h0 _ hd] at he
        cases he
      obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hb
      obtain ⟨j,hj⟩:=Set.mem_iUnion.mp hd
      have hij:i=j:=by
        by_contra lg
        exact (not_lt_of_ge (hV i j lg b hi d hj)) (hc x y hw hY t.val (Nat.le_of_lt_succ t.isLt))
      calc
        q b=i:=(hQ b).unique (hh b) (hl i hi)
        _=j:=hij
        _=q d:=(hQ d).unique (hl j hj) (hh d)
    · have hd:d∉G:=by
        intro hd
        rw [h0 _ hb,hE _ hd] at he
        cases he
      rw [h0 _ hb,h0 _ hd] at he
      exact Option.some.inj he
  have hM:Nonempty Y:=nonempty_of_isProbabilityMeasure (μ:Measure Y)
  have ln:Nonempty (Fin (n+1)→Fin l):=⟨v (Classical.choice hM)⟩
  have hB (i:Fin (N+1)× (Fin (n+1)→Option (Fin l))):
      MeasurableSet (a7 (fun x=> (c x,r x)) i):=by
    rw [bK]
    exact (hn _).inter (hH _)
  have hS (i: (Fin (n+1)→Fin k)×Fin (N+1)× (Fin (n+1)→Option (Fin l))):
      MeasurableSet (a7 (fun x=> (w x,c x,r x)) i):=by
    rw [bK]
    exact (ht _).inter (hB _)
  have hK:=(di μ v (fun x=> (w x,c x,r x)) hS hO).trans
    (cN μ w (fun x=> (c x,r x)) ht hB)
  have hA:=cx μ (a7 c) (bu c) hn
  rw [Fintype.card_fin] at hA
  rw [←lk,←hu]
  calc
    _≤a3 (a7 w) μ+
        (a3 (a7 c) μ+a3 (a7 r) μ):=
      hK.trans (add_le_add le_rfl (cN μ c r hn hH))
    _≤_:=by
      rw [hJ,add_assoc]
      exact add_le_add le_rfl (add_le_add hA (d2 μ f hv A
        (aM Q C hQ) hF (n+1)))
theorem fD {Y:Type*} [MetricSpace Y]
    [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (f:C(Y,Y)) (μ:ProbabilityMeasure Y) (hl:MeasurePreserving f (μ:Measure Y) μ)
    {ε:ℝ} (hr:cD f ε) {k:ℕ} (P:Fin k→Set Y)
    (hP:∀x:Y, ∃! i:Fin k,x∈P i) (h0:∀i,MeasurableSet (P i))
    (hv:∀i x y,x∈P i→y∈P i→dist x y<ε):
    a8 f μ=an f P μ:=by
  refine le_antisymm ?_ (bB f μ k P hP h0)
  unfold a8
  refine iSup_le fun l=>iSup_le fun Q=>iSup_le fun hQ=>iSup_le fun hh=> ?_
  obtain ⟨p,_,hp,hz⟩:=bL f P μ hl hP h0
  obtain ⟨q,_,hq,hA⟩:=bL f Q μ hl hQ hh
  rw [hp,hq]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_forall_pos_le_add
  intro η hη
  obtain ⟨C,hC,hE,ht⟩:=cU μ Q hQ hh η hη
  obtain ⟨N,hN⟩:=gT f μ hl hr P Q C
    hP hQ h0 hh hv hC hE
  let c:=Real.log ((N+1:ℕ):ℝ)
  let e:=a3 (aV Q C) μ
  have hB:Tendsto (fun n:ℕ=> ((n+1:ℕ):ℝ)) atTop atTop:=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hu:Tendsto (fun n:ℕ=>c/ ((n+1:ℕ):ℝ)) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop hB
  have hn:Tendsto (fun n:ℕ=>
      a3 (a6 f P (n:=n+1)) μ/ ((n+1:ℕ):ℝ)+
        c/ ((n+1:ℕ):ℝ)+e) atTop (𝓝 (p+e)):=by
    simpa only [add_zero] using (hz.add hu).add tendsto_const_nhds
  have hF:q≤p+e:=by
    refine le_of_tendsto_of_tendsto' hA hn fun n=> ?_
    have h:=div_le_div_of_nonneg_right (hN n) (show (0:ℝ)≤ ((n+1:ℕ):ℝ) by positivity)
    have hdiv: ((n+1:ℕ):ℝ)*e/ ((n+1:ℕ):ℝ)=e:=by
      field_simp [show ((n+1:ℕ):ℝ)≠0 by positivity]
    simpa only [add_div,show ((n+1:ℕ):ℝ)*a3 (aV Q C) μ/
        ((n+1:ℕ):ℝ)=e from hdiv,c] using h
  exact hF.trans (add_le_add le_rfl ht.le)
theorem jn {Y:Type*} [MeasurableSpace Y]
    (μ:ProbabilityMeasure Y) {k:ℕ} (Q:Fin k→Set Y)
    (hQ:∀x:Y, ∃! i,x∈Q i) (hu:∀i,MeasurableSet (Q i))
    (ε:ℝ) (hε:0<ε):
    ∃τ>0,∀ {G:Set Y},MeasurableSet G→
      (μ:Measure Y) Gᶜ<ENNReal.ofReal τ→
      ∃b:Y→Fin (k+1),(∀i,MeasurableSet (b⁻¹' {i}))∧
        a3 (fun i=>b⁻¹' {i}) μ<ε∧
        ∀x y,b x=b y→ (x∈G∧y∈G)∨∃i,x∈Q i∧y∈Q i:=by
  let t:=ε/((k+1:ℕ):ℝ)
  have ht:0<t:=by dsimp [t];positivity
  have hr (a:ℝ) (ha:Real.negMulLog a=0):
      ∃δ>0,∀b:ℝ,dist b a<δ→Real.negMulLog b<t:=by
    obtain ⟨δ,hE,h⟩:=Metric.continuousAt_iff.mp Real.continuous_negMulLog.continuousAt t ht
    exact ⟨δ,hE,fun b hb=> (le_abs_self _).trans_lt (by simpa [Real.dist_eq,ha] using h hb)⟩
  obtain ⟨δ₀,hh,hv⟩:=hr 0 Real.negMulLog_zero
  obtain ⟨hn,hl,hz⟩:=hr 1 Real.negMulLog_one
  refine ⟨min δ₀ hn,lt_min hh hl,fun {G} hG hmass=> ?_⟩
  let ν:Measure Y:=μ
  let C (i:Fin k):=G∩Q i
  have h0: (⋃i,C i)=G:=by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hx
      exact hi.1
    · intro hx
      obtain ⟨i,hi,_⟩:=hQ x
      exact Set.mem_iUnion.mpr ⟨i,hx,hi⟩
  let a:=bz (aV Q C) (aM Q C hQ)
  have ha:=bD (aV Q C) (aM Q C hQ)
  let e:Option (Fin k)≃Fin (k+1):=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_option])
  let b:=e∘a
  have hb (i:Fin (k+1)):a7 b i=aV Q C (e.symm i):=by
    rw [←ha]
    ext x
    change e (a x)=i↔a x=e.symm i
    exact ⟨fun h=>by rw [←h,e.symm_apply_apply],
      fun h=> (congrArg e h).trans (e.apply_symm_apply i)⟩
  refine ⟨b,?_,?_,?_⟩
  · intro i
    change MeasurableSet (a7 b i)
    rw [hb]
    exact cF Q C hu (fun i=>hG.inter (hu i)) _
  · have hA: (ν Gᶜ).toReal<δ₀:=by
      have h:=ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hmass
      rw [ENNReal.toReal_ofReal (lt_min hh hl).le] at h
      exact h.trans_le (min_le_left _ _)
    have hB: (ν Gᶜ).toReal<hn:=by
      have h:=ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hmass
      rw [ENNReal.toReal_ofReal (lt_min hh hl).le] at h
      exact h.trans_le (min_le_right _ _)
    have hF: (ν G).toReal+ (ν Gᶜ).toReal=1:=by
      rw [←ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        measure_add_measure_compl hG,measure_univ,ENNReal.toReal_one]
    have hC (i:Option (Fin k)):Real.negMulLog ((ν (aV Q C i)).toReal)<t:=by
      cases i with
      | none=>
        apply hz
        change dist ((ν (⋃i,C i)).toReal) 1<hn
        rw [h0,Real.dist_eq,show (ν G).toReal-1=-(ν Gᶜ).toReal by linarith,
          abs_neg,abs_of_nonneg ENNReal.toReal_nonneg]
        exact hB
      | some i=>
        apply hv
        rw [Real.dist_eq,sub_zero,abs_of_nonneg ENNReal.toReal_nonneg]
        have hSub:aV Q C (some i)⊆Gᶜ:=fun x hx=>by
          rw [←h0]
          exact hx.2
        exact (ENNReal.toReal_mono (measure_ne_top ν Gᶜ) (measure_mono hSub)).trans_lt hA
    change (∑i:Fin (k+1),Real.negMulLog ((ν (a7 b i)).toReal))<ε
    simp_rw [hb]
    calc
      _<∑_i:Fin (k+1),t:=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _=>hC (e.symm i))
      _=ε:=by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,t]
        field_simp
  · intro x y heq
    have h:=e.injective heq
    have hx:x∈aV Q C (a x):=by rw [←ha];rfl
    have hy:y∈aV Q C (a x):=by rw [h,←ha];rfl
    cases he:a x with
    | none=>
      rw [he] at hx hy
      change x∈⋃i,C i at hx
      change y∈⋃i,C i at hy
      rw [h0] at hx hy
      exact Or.inl ⟨hx,hy⟩
    | some i=>
      rw [he] at hx hy
      exact Or.inr ⟨i,hx.1,hy.1⟩
theorem l7 {Y:Type*} [MetricSpace Y]
    [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (f:C(Y,Y)) (μ:ProbabilityMeasure Y) (ht:MeasurePreserving f (μ:Measure Y) μ)
    (hV:∀δ>0,∀η>0,∃ (k m:ℕ) (a:Y→Fin k) (b:Y→Fin m),
      (∀i,MeasurableSet (a⁻¹' {i}))∧ (∀j,MeasurableSet (b⁻¹' {j}))∧
      a3 (fun j=>b⁻¹' {j}) μ<η∧
      ∀ (n:ℕ) (x y:Y),a x=a y→
        (∀j≤n,b ((f^[j]) x)=b ((f^[j]) y))→
        ∀j≤n,dist ((f^[j]) x) ((f^[j]) y)<δ):
    a8 f μ=0:=by
  classical
  refine le_antisymm ?_ bot_le
  unfold a8
  refine iSup_le fun l=>iSup_le fun Q=>iSup_le fun hQ=>iSup_le fun hB=> ?_
  obtain ⟨q,lr,hq,ih⟩:=bL f Q μ ht hQ hB
  rw [hq]
  suffices q≤0 by simp [ENNReal.ofReal_eq_zero.mpr this]
  apply le_of_forall_pos_le_add
  intro ε hε
  let η:=ε/2
  have hη:0<η:=half_pos hε
  obtain ⟨C,hC,hA,hR⟩:=cU μ Q hQ hB η hη
  obtain ⟨δ,lq,lg⟩:=cZ Q C hQ hC hA
  obtain ⟨k,m,a,b,ha,hb,hE,hT⟩:=hV δ lq η hη
  let A:=aV Q C
  let G:=⋃i,C i
  let h0:=bz Q hQ
  let e:=bz A (aM Q C hQ)
  have lj:a7 e=A:=bD _ _
  have hX:a7 h0=Q:=bD _ _
  have hJ:∀i,MeasurableSet (A i):=cF Q C hB
    (fun i=> (hC i).isClosed.measurableSet)
  let M:=a3 (a7 a) μ
  let c:=a3 (a7 b) μ+a3 A μ
  have hN (n:ℕ):a3 (a6 f Q (n:=n+1)) μ≤
      M+ ((n+1:ℕ):ℝ)*c:=by
    let w (x:Y) (t:Fin (n+1)):=b ((f^[t.val]) x)
    let v (x:Y) (t:Fin (n+1)):=h0 ((f^[t.val]) x)
    let r (x:Y) (t:Fin (n+1)):=e ((f^[t.val]) x)
    have hw:a7 w=a6 f (a7 b) (n:=n+1):=
      bx b f (n+1)
    have hv:a7 v=a6 f Q (n:=n+1):=by
      rw [show v=fun x t=>h0 ((f^[t.val]) x) from rfl,bx,hX]
    have hr:a7 r=a6 f A (n:=n+1):=by
      rw [show r=fun x t=>e ((f^[t.val]) x) from rfl,bx,lj]
    have hM:∀i,MeasurableSet (a7 w i):=
      hw▸aT f ht.measurable (a7 b) hb
    have hK:∀i,MeasurableSet (a7 r i):=
      hr▸aT f ht.measurable A hJ
    have hO (x y:Y) (heq: (a x,w x,r x)=(a y,w y,r y)):v x=v y:=by
      have lh:=congrArg Prod.fst heq
      have ln:=congrArg (fun z=>z.2.1) heq
      have ll:=congrArg (fun z=>z.2.2) heq
      have hZ:=hT n x y lh fun j hj=>congrFun ln ⟨j,Nat.lt_succ_of_le hj⟩
      funext t
      let x₀:=(f^[t.val]) x
      let hh:=(f^[t.val]) y
      change h0 x₀=h0 hh
      have he:e x₀=e hh:=congrFun ll t
      have hl (z:Y):z∈Q (h0 z):=(Classical.choose_spec (hQ z)).1
      have hH (z:Y) (hz:z∈G):e z=none:=
        (aM Q C hQ z).unique
          (Classical.choose_spec (aM Q C hQ z)).1 hz
      have hu (z:Y) (hz:z∉G):e z=some (h0 z):=
        (aM Q C hQ z).unique
          (Classical.choose_spec (aM Q C hQ z)).1 ⟨hl z,hz⟩
      by_cases hx:x₀∈G
      · have hy:hh∈G:=by
          by_contra hy
          rw [hH _ hx,hu _ hy] at he
          cases he
        obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hx
        obtain ⟨j,hj⟩:=Set.mem_iUnion.mp hy
        have heq:i=j:=by
          by_contra hn
          exact (not_le_of_gt (hZ t.val (Nat.le_of_lt_succ t.isLt))).elim
            ((le_of_lt (by linarith :δ<2*δ)).trans (lg i j hn _ hi _ hj))
        exact ((hQ x₀).unique (hl x₀) (hA i hi)).trans
          (heq.trans ((hQ hh).unique (hl hh) (hA j hj)).symm)
      · have hy:hh∉G:=by
          intro hy
          rw [hu _ hx,hH _ hy] at he
          cases he
        rw [hu _ hx,hu _ hy] at he
        exact Option.some.inj he
    have hF (i: (Fin (n+1)→Fin m)× (Fin (n+1)→Option (Fin l))):
        MeasurableSet (a7 (fun x=> (w x,r x)) i):=by
      rw [bK]
      exact (hM _).inter (hK _)
    have hY (i:Fin k× (Fin (n+1)→Fin m)× (Fin (n+1)→Option (Fin l))):
        MeasurableSet (a7 (fun x=> (a x,w x,r x)) i):=by
      rw [bK]
      exact (ha _).inter (hF _)
    let :Nonempty (Fin (n+1)→Fin l):=⟨v (Classical.choice
      (nonempty_of_isProbabilityMeasure (μ:Measure Y)))⟩
    have H:=(di μ v (fun x=> (a x,w x,r x)) hY hO).trans
      (cN μ a (fun x=> (w x,r x)) ha hF)
    calc
      _≤M+ (a3 (a7 w) μ+a3 (a7 r) μ):=
        hv▸H.trans (add_le_add le_rfl (cN μ w r hM hK))
      _≤_:=by
        change _≤M+ ((n+1:ℕ):ℝ)*
          (a3 (a7 b) μ+a3 A μ)
        rw [hw,hr,mul_add]
        exact add_le_add le_rfl (add_le_add
          (d2 μ f ht (a7 b) (bu b) hb _)
          (d2 μ f ht A (aM Q C hQ) hJ _))
  have lf:Tendsto (fun n:ℕ=> ((n+1:ℕ):ℝ)) atTop atTop:=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hU:Tendsto (fun n:ℕ=>M/((n+1:ℕ):ℝ)+c) atTop (𝓝 c):=by
    simpa only [zero_add] using (tendsto_const_nhds.div_atTop lf).add tendsto_const_nhds
  have lk:q≤c:=by
    refine le_of_tendsto_of_tendsto' ih hU fun n=> ?_
    have h:=div_le_div_of_nonneg_right (hN n) (show (0:ℝ)≤ ((n+1:ℕ):ℝ) by positivity)
    have hdiv: ((n+1:ℕ):ℝ)*c/((n+1:ℕ):ℝ)=c:=by
      field_simp [show ((n+1:ℕ):ℝ)≠0 by positivity]
    simpa only [add_div,hdiv] using h
  have hS:c≤0+ε:=by
    change a3 (a7 b) μ<η at hE
    dsimp [c,η] at *
    linarith only [hE,hR]
  exact lk.trans hS
theorem h3 {Y:Type*} [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (f:C(Y,Y)) {ε:ℝ} (hε:0<ε)
    (hn:cD f ε):
    let I:={ν:ProbabilityMeasure Y | MeasurePreserving f (ν:Measure Y) ν}
    UpperSemicontinuousOn (a8 f) I∧∀ν∈I,a8 f ν≠∞:=by
  intro I
  have H (μ:ProbabilityMeasure Y) (h0:μ∈I):∃ (k:ℕ) (P:Fin k→Set Y),
      UpperSemicontinuousAt (an f P) μ∧
      an f P μ≠∞∧∀ν∈I,a8 f ν=an f P ν:=by
    obtain ⟨k,P,hP,hm,ht,hr⟩:=e5 μ ε hε
    exact ⟨k,P,gF f f.continuous P μ h0 ht,
      d8 f P μ h0 hP hm,fun ν hl=>
        fD f ν hl hn P hP hm hr⟩
  constructor
  · intro μ h0 b hb
    obtain ⟨_,P,hu,_,hh⟩:=H μ h0
    rw [hh μ h0] at hb
    filter_upwards [(hu b hb).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with ν hl hI
    rwa [hh ν hI]
  · intro μ h0
    obtain ⟨_,_,_,hv,hh⟩:=H μ h0
    rwa [hh μ h0]
end a1
end
section
namespace a1
open Set MeasureTheory TopologicalSpace
open a9 av af
theorem jX (p:ℕ) [Fact p.Prime]:dc p:=by
  intro K hK _ _
  let Y:=aa p K
  have hC:IsCompact (aa p K):=b9 p K hK
  let :CompactSpace Y:=isCompact_iff_compactSpace.mp hC
  let :MetrizableSpace Y:=cK p K hK
  let D:MetricSpace Y:=TopologicalSpace.metrizableSpaceMetric Y
  let :MetricSpace Y:=D
  obtain ⟨ε,hε,h0⟩:=fH p Y hC D rfl
    (bC p K)
  let f:=aN p K bb
  have hf: (f:Y→Y)=b7 p Y (bC p K):=
    dd p K
  have h:cD f ε:=hf.symm▸h0
  exact h3 f hε h
end a1
end
open MeasureTheory Set
open a1 av af a9
open scoped ENNReal
set_option maxHeartbeats 1500000 in
theorem l0:OMA.cd.H1:=by
  intro p hp K hK m b hz
  let :MeasurableSpace (o p):=m
  let :BorelSpace (o p):=b
  let :MeasurableSpace (aa p K):=borel (aa p K)
  let :BorelSpace (aa p K):=⟨rfl⟩
  by_contra hh
  apply hz.ne'
  change dimH (bJ p K)=0
  apply dQ p K hK (jX p)
  intro ν ht hn hu
  apply le_antisymm ?_ zero_le
  apply le_of_not_gt
  intro hB
  have hl:aa p K⊆K:=by
    intro x hx
    have H:=hx 0 1 le_rfl
    have hA:ar p 0 1 le_rfl=1:=by
      simpa only [Nat.cast_zero,Real.exp_zero,cb] using (dm p 0)
    simpa only [hA,one_smul] using H
  have hr: (ν:Measure (o p)) K=1:=
    le_antisymm ((measure_mono (subset_univ K)).trans_eq measure_univ)
      (by rw [←hu];exact measure_mono hl)
  let step (x:o p):o p:=
    ((Matrix.SpecialLinearGroup.diag2 (Real.exp 1)⁻¹
        (inv_ne_zero (Real.exp_ne_zero _)),1):a0 p)•x
  have hv:step=aK p:=by
    funext x
    simp only [step,aK,a2,Nat.cast_one]
  have h0:0<a8 step ν:=by rwa [hv]
  exact hh ⟨ν,⟨ht,hn⟩,hr,h0⟩
end
section
section
open scoped MatrixGroups
open Matrix.SpecialLinearGroup
namespace a9
open scoped Matrix
end a9
end
section
open scoped MatrixGroups Topology MeasureTheory NNReal ENNReal BigOperators
open Matrix.SpecialLinearGroup Set Filter Topology
namespace av
open a9
end av
end
section
namespace af
open Set Filter Topology UniformSpace Dynamics
open scoped MatrixGroups NNReal ENNReal SetRel Uniformity
open a9 av
open Matrix.SpecialLinearGroup
local instance sliceQuotient_t2SpaceHH2 (p:ℕ) [Fact p.Prime]:T2Space (o p):=by
  let :DiscreteTopology ((diagonal p).range):=cM p
  exact QuotientGroup.instT2Space
end af
end
section
namespace a1
open af a9
open Filter Matrix MeasureTheory Set TopologicalSpace Topology UniformSpace
open Matrix.SpecialLinearGroup
open scoped MatrixGroups
theorem gh {X:Type*} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]:PolishSpace X:=by
  let :T3Space X:=inferInstance
  let :MetrizableSpace X:=inferInstance
  let :MetricSpace X:=TopologicalSpace.metrizableSpaceMetric X
  let j:X→ Completion X:=fun x=>x
  have hj:IsEmbedding j:=(Completion.isUniformEmbedding_coe X).isEmbedding
  have hn:Dense (range j):=Completion.denseRange_coe
  have hr:IsOpen (range j):=by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x,rfl⟩
    obtain ⟨K,hK,hu⟩:=exists_compact_mem_nhds x
    obtain ⟨U,hv,hU,hz⟩:=_root_.mem_nhds_iff.mp hu
    obtain ⟨V,hV,h0⟩:=hj.isInducing.isOpen_iff.mp hU
    have hA:j x∈V:=by rwa [←h0] at hz
    have ht:V∩range j⊆j '' K:=by
      rintro _ ⟨hy,⟨y,rfl⟩⟩
      have hh:y∈j⁻¹' V:=hy
      rw [h0] at hh
      exact ⟨y,hv hh,rfl⟩
    have hl:V⊆range j:=(hn.open_subset_closure_inter hV).trans
      (((hK.image hj.continuous).isClosed.closure_subset_iff.mpr ht).trans (image_subset_range _ _))
    exact mem_of_superset (hV.mem_nhds hA) hl
  let :PolishSpace (Completion X):=inferInstance
  let :PolishSpace (range j):=hr.polishSpace
  exact hj.toHomeomorph.isClosedEmbedding.polishSpace
theorem eW (p:ℕ) [Fact p.Prime]:SecondCountableTopology (a0 p):=by
  let :SeparableSpace ℚ_[p]:=SeparableSpace.of_denseRange (fun q:ℚ=> (q:ℚ_[p]))
    (Padic.denseRange_ratCast p)
  let :SecondCountableTopology ℚ_[p]:=inferInstance
  let :SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℝ):=
    inferInstanceAs (SecondCountableTopology (Fin 2→Fin 2→ℝ))
  let :SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℚ_[p]):=
    inferInstanceAs (SecondCountableTopology (Fin 2→Fin 2→ℚ_[p]))
  let :SecondCountableTopology (SL(2,ℝ)):=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n:=Fin 2) (R:=ℝ)).isEmbedding.secondCountableTopology
  let :SecondCountableTopology (SL(2,ℚ_[p])):=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n:=Fin 2) (R:=ℚ_[p])).isEmbedding.secondCountableTopology
  exact inferInstanceAs (SecondCountableTopology (SL(2,ℝ)×SL(2,ℚ_[p])))
theorem k9 (p:ℕ) [Fact p.Prime]:Countable ((diagonal p).range):=by
  let :SecondCountableTopology (a0 p):=eW p
  let :DiscreteTopology ((diagonal p).range):=av.cM p
  exact separableSpace_iff_countable.mp inferInstance
theorem c5 (p:ℕ) [Fact p.Prime]:PolishSpace (o p):=by
  let :T2Space (o p):=sliceQuotient_t2SpaceHH2 p
  let :SecondCountableTopology (a0 p):=eW p
  let :SecondCountableTopology (o p):=
    (QuotientGroup.isQuotientMap_mk (diagonal p).range).secondCountableTopology
      QuotientGroup.isOpenMap_coe
  let :LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℝ):=
    inferInstanceAs (LocallyCompactSpace (Fin 2→Fin 2→ℝ))
  let :LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℚ_[p]):=
    inferInstanceAs (LocallyCompactSpace (Fin 2→Fin 2→ℚ_[p]))
  let :LocallyCompactSpace (SL(2,ℝ)):=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n:=Fin 2) (R:=ℝ)).locallyCompactSpace
  let :LocallyCompactSpace (SL(2,ℚ_[p])):=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n:=Fin 2) (R:=ℚ_[p])).locallyCompactSpace
  let :LocallyCompactSpace (a0 p):=inferInstanceAs (LocallyCompactSpace (SL(2,ℝ)×SL(2,ℚ_[p])))
  let :LocallyCompactSpace (o p):=QuotientGroup.instLocallyCompactSpace (diagonal p).range
  exact gh
end a1
end
section
namespace a1
open Filter Finset Function MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal Topology
variable {X:Type*} [TopologicalSpace X]
  [MeasurableSpace X] [BorelSpace X]
end a1
end
section
namespace a1
open Set MeasureTheory Topology TopologicalSpace
open a9 av af
local instance (p:ℕ) [Fact p.Prime]:T2Space (o p):=
  sliceQuotient_t2SpaceHH2 p
end a1
end
section
namespace a1
open af a9 Filter Function MeasureTheory Set
open Matrix.SpecialLinearGroup
open scoped ENNReal Matrix MatrixGroups Topology
end a1
end
section
namespace a1
open Filter Finset Function MeasureTheory Set
open scoped ENNReal Topology
variable {X ι:Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
theorem eB {α β:Type*} [Fintype α] [Fintype β]
    (ν:ProbabilityMeasure X) (P:α→Set X) (Q:β→Set X)
    (hP:∀x:X, ∃! i:α,x∈P i) (hQ:∀x:X, ∃! j:β,x∈Q j)
    (h0:∀i,MeasurableSet (P i)) (hh:∀j,MeasurableSet (Q j)):
    a3 (fun a:α×β=>P a.1∩Q a.2) ν≤
      a3 P ν+a3 Q ν:=by
  let μ:Measure X:=ν
  let p (i:α) (j:β):=(μ (P i∩Q j)).toReal
  have hr (i:α):∑j,p i j=(μ (P i)).toReal:=by
    dsimp [p]
    rw [←ENNReal.toReal_sum (fun j _=>measure_ne_top μ (P i∩Q j))]
    rw [bR μ Q hQ hh (P i) (h0 i)]
  have hc (j:β):∑i,p i j=(μ (Q j)).toReal:=by
    simp only [p,Set.inter_comm (P _) (Q j)]
    rw [←ENNReal.toReal_sum (fun i _=>measure_ne_top μ (Q j∩P i))]
    rw [bR μ P hP h0 (Q j) (hh j)]
  have hl:∑i,∑j,p i j=1:=by
    simp_rw [hr]
    rw [←ENNReal.toReal_sum (fun i _=>measure_ne_top μ (P i))]
    have h:=bR μ P hP h0 univ MeasurableSet.univ
    simp only [Set.univ_inter,measure_univ] at h
    rw [h,ENNReal.toReal_one]
  simpa only [a3,Fintype.sum_prod_type,hr,hc,p,μ] using
    es p (fun _ _=>ENNReal.toReal_nonneg) hl
theorem eC [Fintype ι]
    (ν:ProbabilityMeasure X) (f:X→X) (hf:Measurable f) (P:ι→Set X)
    (hP:∀x:X, ∃! i:ι,x∈P i) (hm:∀i,MeasurableSet (P i)) (m n:ℕ):
    a3 (a6 f P (n:=m+n)) ν≤
      a3 (a6 f P (n:=m)) ν+
        a3 (a6 f P (n:=n)) (ν.map (hf.iterate m).aemeasurable):=by
  classical
  let A:=a6 f P (n:=m)
  let B (w:Fin n→ι):=f^[m]⁻¹' a6 f P w
  have hA:=bh f P hP m
  have hB (x:X): ∃! w,x∈B w:=bh f P hP n ((f^[m]) x)
  have ht:=aT f hf P hm (n:=m)
  have hu (w:Fin n→ι):MeasurableSet (B w):=
    (hf.iterate m) (aT f hf P hm w)
  have h0:=eB ν A B hA hB ht hu
  have hh (a: (Fin m→ι)× (Fin n→ι)):
      a6 f P (Fin.appendEquiv m n a)=A a.1∩B a.2:=by
    ext x
    simp only [A,B,Set.mem_inter_iff,a6,Set.mem_iInter,Set.mem_preimage]
    constructor
    · intro h
      refine ⟨fun i=> ?_,fun j=> ?_⟩
      · simpa only [Fin.appendEquiv,Equiv.coe_fn_mk,Fin.append_left,Fin.val_castAdd] using
          h (Fin.castAdd n i)
      · simpa only [Fin.appendEquiv,Equiv.coe_fn_mk,Fin.append_right,Fin.val_natAdd,
          Nat.add_comm m,Function.iterate_add_apply] using h (Fin.natAdd m j)
    · rintro ⟨hl,hr⟩
      refine Fin.addCases (fun i=> ?_) (fun j=> ?_)
      · simpa only [Fin.appendEquiv,Equiv.coe_fn_mk,Fin.append_left,Fin.val_castAdd] using hl i
      · simpa only [Fin.appendEquiv,Equiv.coe_fn_mk,Fin.append_right,Fin.val_natAdd,
          Nat.add_comm m,Function.iterate_add_apply] using hr j
  have hsum:a3 (fun a: (Fin m→ι)× (Fin n→ι)=>A a.1∩B a.2) ν=
      a3 (a6 f P (n:=m+n)) ν:=by
    unfold a3
    simp_rw [←hh]
    exact Equiv.sum_comp (Fin.appendEquiv m n)
      (fun w=>Real.negMulLog (((ν:Measure X) (a6 f P w)).toReal))
  have hn:a3 B ν=
      a3 (a6 f P (n:=n)) (ν.map (hf.iterate m).aemeasurable):=by
    unfold a3
    congr with w
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply (hf.iterate m)
      (aT f hf P hm w)]
  rwa [hsum,hn] at h0
end a1
end
section
namespace a1
open Filter Function MeasureTheory Set
open scoped ENNReal Topology
variable {X ι:Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
theorem jf [Fintype ι]
    (f:X→X) (P:ι→Set X) (ν:ProbabilityMeasure X)
    (hl:MeasurePreserving f (ν:Measure X) ν)
    (hP:∀x:X, ∃! i:ι,x∈P i) (hm:∀i,MeasurableSet (P i)):
    ∃ℓ:ℝ,0≤ℓ∧an f P ν=ENNReal.ofReal ℓ∧
      Tendsto (fun n:ℕ=>a3 (a6 f P (n:=n+1)) ν/
        ((n+1:ℕ):ℝ)) atTop (𝓝 ℓ):=by
  let u (n:ℕ):=a3 (a6 f P (n:=n)) ν
  have h0:Subadditive u:=by
    intro m n
    have h:=eC ν f hl.measurable P hP hm m n
    have he:ν.map (hl.measurable.iterate m).aemeasurable=ν:=by
      apply Subtype.ext
      exact (hl.iterate m).map_eq
    rwa [he] at h
  have hn:BddBelow (range fun n:ℕ=>u n/n):=by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact div_nonneg (cn ν _) (Nat.cast_nonneg n)
  have hh:Tendsto (fun n:ℕ=>u (n+1)/ ((n+1:ℕ):ℝ)) atTop (𝓝 h0.lim):=
    (h0.tendsto_lim hn).comp (tendsto_add_atTop_nat 1)
  have hr:0≤h0.lim:=
    ge_of_tendsto' hh (fun n=>div_nonneg (cn ν _) (Nat.cast_nonneg (n+1)))
  refine ⟨h0.lim,hr,?_,hh⟩
  have ht:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp hh
  unfold an
  apply le_antisymm
  · apply ge_of_tendsto' ht
    intro n
    simpa only [u,Function.comp_apply,Nat.cast_add,Nat.cast_one] using
      (iInf_le (fun n:ℕ=>ENNReal.ofReal (u (n+1)/ (n+1:ℝ))) n)
  · apply le_iInf
    intro n
    have h:=h0.lim_le_div hn (n:=n+1) (Nat.succ_ne_zero n)
    exact ENNReal.ofReal_le_ofReal (by simpa only [u,Nat.cast_add,Nat.cast_one] using h)
end a1
end
section
namespace a1
open Filter Function MeasureTheory Set
open scoped ENNReal
variable {X Y ι:Type*} [MeasurableSpace X] [MeasurableSpace Y]
end a1
end
section
namespace a1
open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal Topology
variable {X J:Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
end a1
end
section
namespace a1
open av af a9
open Filter Function MeasureTheory Set
open Matrix.SpecialLinearGroup
open scoped ENNReal MatrixGroups
variable (p:ℕ) [Fact p.Prime] [MeasurableSpace (o p)]
variable [BorelSpace (o p)]
end a1
end
section
namespace a1
open av af a9
open Matrix.SpecialLinearGroup
open MeasureTheory Set
open scoped Matrix MatrixGroups ENNReal
noncomputable def a5 (p:ℕ) [Fact p.Prime] (s:ℝ):a0 p:=
  (transvection (i:=(0:Fin 2)) (j:=1) zero_ne_one s,1)
private theorem fj {R S:Type*} [CommRing R] [CommRing S]
    (e:R→+*S) (k:Fin 2) (c:R):
    e∘Pi.single k c=Pi.single k (e c):=by
  funext j
  by_cases hj:j=k
  · subst j
    simp
  · simp [Function.comp_apply,hj]
private theorem iL (p:ℕ) [hp:Fact p.Prime]
    (g:a0 p) (δ:ℝ) (hh:0<δ):
    ∃ (r: {s:ℝ//0<s}) (s:ℝ),
      ¬bl p δ ((((diag2 r.val r.property.ne',1):a0 p)*
        a5 p s)*g):=by
  obtain ⟨k,hk⟩:∃k:Fin 2,g.1 1 k≠0:=by
    by_contra! h
    have hr:g.1 0 0*g.1 1 1-g.1 0 1*g.1 1 0=1:=by
      rw [←Matrix.det_fin_two]
      exact g.1.prop
    simp [h 0,h 1] at hr
  let C:=max ‖g.2 0 k‖ ‖g.2 1 k‖ +1
  have hC:0<C:=add_pos_of_nonneg_of_pos
    ((norm_nonneg (g.2 0 k)).trans (le_max_left _ _)) zero_lt_one
  obtain ⟨m,hm⟩:=PadicInt.exists_pow_neg_lt p (div_pos hh hC)
  have h0: (0:ℝ)<p:=by exact_mod_cast hp.out.pos
  let z:Fin 2→ah p:=Pi.single k ((p:ah p)^m)
  have hz:z≠0:=by
    intro he
    have h:=congrArg (fun w:Fin 2→ah p=>ak p (w k)) he
    exact (pow_pos h0 m).ne' (by simpa [z] using h)
  let w:=g.1.val*ᵥ (ak p∘z)
  have hE:w 1=g.1 1 k* (p:ℝ)^m:=by
    dsimp [w,z]
    rw [fj,map_pow,map_natCast,Matrix.mulVec_single]
    rfl
  have hw:w 1≠0:=by
    rw [hE]
    exact mul_ne_zero hk (pow_ne_zero _ h0.ne')
  let a:=(δ/2)/ |w 1|
  have ha:0<a:=div_pos (half_pos hh) (abs_pos.mpr hw)
  let r: {s:ℝ//0<s}:=⟨a⁻¹,inv_pos.mpr ha⟩
  let t:=-(w 0)/w 1
  let v:a0 p:=(((diag2 r.val r.property.ne',1):a0 p)*
    a5 p t)*g
  let u:=(a5 p t).1
  have hA: (u.val*ᵥ w) 0=0:=by
    simp [u,a5,transvection_coe,Matrix.mulVec,dotProduct,
      Matrix.single,Fin.sum_univ_two,t,div_mul_cancel₀ _ hw]
  have hB: (u.val*ᵥ w) 1=w 1:=by
    simp [u,a5,transvection_coe,Matrix.mulVec,dotProduct,
      Matrix.single,Fin.sum_univ_two]
  have hn: (aj p v z).1=(diag2 r.val r.property.ne').val*ᵥ (u.val*ᵥ w):=by
    change (((diag2 r.val r.property.ne'*u)*g.1).val*ᵥ (ak p∘z))=_
    rw [coe_mul,←Matrix.mulVec_mulVec,coe_mul,←Matrix.mulVec_mulVec]
  have hl (i:Fin 2): (aj p v z).2 i=g.2 i k* (p:ℚ_[p])^m:=by
    have hv:v.2=g.2:=by simp [v,a5]
    simp only [aj,hv,z]
    rw [fj,map_pow,map_natCast,Matrix.mulVec_single]
    rfl
  refine ⟨r,t,fun h=>h z hz ⟨?_,?_⟩⟩
  · rw [hn]
    have ht (y:Fin 2→ℝ):
        ((diag2 r.val r.property.ne').val*ᵥ y) 0=r.val*y 0:=by
      simp [diag2_coe',Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    have hu (y:Fin 2→ℝ):
        ((diag2 r.val r.property.ne').val*ᵥ y) 1=a*y 1:=by
      simp [diag2_coe',Matrix.mulVec,dotProduct,Fin.sum_univ_two,r]
    intro i
    fin_cases i
    · change ‖((diag2 r.val r.property.ne').val*ᵥ (u.val*ᵥ w)) 0‖ <δ
      rwa [ht,hA,mul_zero,norm_zero]
    · have hF: ‖a*w 1‖ <δ:=by
        rw [Real.norm_eq_abs,abs_mul,abs_of_pos ha]
        change (δ/2)/ |w 1| * |w 1| <δ
        rw [div_mul_cancel₀ _ (abs_ne_zero.mpr hw)]
        linarith
      change ‖((diag2 r.val r.property.ne').val*ᵥ (u.val*ᵥ w)) 1‖ <δ
      rwa [hu,hB]
  · intro i
    have hi: ‖g.2 i k‖ ≤C:=by
      fin_cases i
      · exact (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
      · exact (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
    rw [hl,norm_mul,Padic.norm_p_pow]
    refine (mul_le_mul_of_nonneg_right hi (by positivity)).trans_lt ?_
    rwa [mul_comm,←lt_div_iff₀ hC]
theorem iq (p:ℕ) [Fact p.Prime]
    {K:Set (o p)} (hK:IsCompact K) (x:o p):
    ∃ (r: {s:ℝ//0<s}) (s:ℝ),bc p r (a5 p s•x)∉K:=by
  obtain ⟨g,rfl⟩:=QuotientGroup.mk_surjective x
  obtain ⟨δ,hl,h0⟩:=d7 p hK
  obtain ⟨r,s,hh⟩:=iL p g δ hl
  refine ⟨r,s,fun h=>hh (h0 _ ?_)⟩
  change QuotientGroup.mk ((((diag2 r.val r.property.ne',1):a0 p)*
    a5 p s)*g)∈K
  change QuotientGroup.mk (((diag2 r.val r.property.ne',1):a0 p)*
    (a5 p s*g))∈K at h
  rwa [mul_assoc]
variable (p:ℕ) [Fact p.Prime] [MeasurableSpace (o p)]
variable [BorelSpace (o p)]
end a1
end
section
namespace a1
open av af a9
open Filter Function Matrix Set Topology
open Matrix.SpecialLinearGroup
open scoped Matrix MatrixGroups
abbrev b3:=ℝ× {d:ℝ//d≠0}
private abbrev c8:={g:SL(2,ℝ)//g 1 1≠0}
private theorem cH (i j:Fin 2):Continuous (fun g:SL(2,ℝ)=>g i j):=
  (_root_.continuous_apply j).comp (Matrix.SpecialLinearGroup.continuous_apply _ continuous_id i)
private theorem kp:IsOpen {g:SL(2,ℝ) | g 1 1≠0}:=
  isOpen_compl_singleton.preimage (cH 1 1)
noncomputable def bn (z:b3) (t:ℝ):SL(2,ℝ):=
  ⟨!![(z.2:ℝ)⁻¹+t*z.1,t*z.2.val;z.1,z.2.val],by
    rw [Matrix.det_fin_two_of,add_mul,inv_mul_cancel₀ z.2.property]
    ring⟩
@[simp] private theorem ko (z:b3) (t:ℝ):
    bn z t 1 1=z.2.val:=rfl
private noncomputable def dr (g:c8):b3×ℝ:=
  ((g.val 1 0,⟨g.val 1 1,g.property⟩),g.val 0 1/g.val 1 1)
private noncomputable def dn (q:b3×ℝ):c8:=
  ⟨bn q.1 q.2,by simpa only [ko] using q.1.2.property⟩
private theorem jA:RightInverse dr dn:=by
  intro g
  apply Subtype.ext
  apply Subtype.ext
  have h0:=Matrix.SpecialLinearGroup.det_coe g.val
  rw [Matrix.det_fin_two] at h0
  change (g.val 0 0)* (g.val 1 1)- (g.val 0 1)* (g.val 1 0)=1 at h0
  have hh: (g.val 1 1)⁻¹+g.val 0 1/g.val 1 1*g.val 1 0=g.val 0 0:=by
    field_simp [g.property]
    linarith
  ext i j
  fin_cases i<;>fin_cases j
  · exact hh
  · exact div_mul_cancel₀ (g.val 0 1) g.property
  · rfl
  · rfl
private theorem jK:LeftInverse dr dn:=by
  intro q
  rcases q with ⟨⟨c,⟨d,hd⟩⟩,t⟩
  apply Prod.ext
  · rfl
  · exact mul_div_cancel_right₀ t hd
noncomputable def ct: (b3×ℝ)≃ₜ c8 where
  toFun:=dn
  invFun:=dr
  left_inv:=jK
  right_inv:=jA
  continuous_toFun:=by
    apply Continuous.subtype_mk
    apply (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n:=Fin 2) (R:=ℝ)).isEmbedding.isInducing.continuous_iff.mpr
    change Continuous fun q:b3×ℝ=>
      (!![(q.1.2:ℝ)⁻¹+q.2*q.1.1,q.2*q.1.2.val;q.1.1,q.1.2.val]:Matrix (Fin 2) (Fin 2) ℝ)
    have hc:Continuous (fun q:b3×ℝ=>q.1.1):=continuous_fst.comp continuous_fst
    have hd:Continuous (fun q:b3×ℝ=>q.1.2.val):=
      continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
    have hi:Continuous (fun q:b3×ℝ=>q.1.2.val⁻¹):=
      hd.inv₀ (fun q=>q.1.2.property)
    refine continuous_matrix fun i j=> ?_
    fin_cases i<;>fin_cases j
    · exact hi.add (continuous_snd.mul hc)
    · exact continuous_snd.mul hd
    · exact hc
    · exact hd
  continuous_invFun:=by
    have hc:=(cH 1 0).comp (continuous_subtype_val:Continuous (Subtype.val:c8→_))
    have hd:=(cH 1 1).comp (continuous_subtype_val:Continuous (Subtype.val:c8→_))
    have hb:=(cH 0 1).comp (continuous_subtype_val:Continuous (Subtype.val:c8→_))
    exact (hc.prodMk (hd.subtype_mk _)).prodMk (hb.div hd fun g=>g.property)
theorem et (z:b3) (t a:ℝ):
    transvection (i:=(0:Fin 2)) (j:=1) zero_ne_one a*bn z t=
      bn z (t+a):=by
  apply Subtype.ext
  rw [coe_mul]
  change (transvection (i:=(0:Fin 2)) (j:=1) zero_ne_one a).val*
    !![z.2.val⁻¹+t*z.1,t*z.2.val;z.1,z.2.val]=
      !![z.2.val⁻¹+(t+a)*z.1,(t+a)*z.2.val;z.1,z.2.val]
  ext i j
  fin_cases i<;>fin_cases j<;>
    simp [transvection_coe,Matrix.single,Matrix.mul_apply,Fin.sum_univ_two]<;>ring
theorem cC (p:ℕ) [Fact p.Prime]:Continuous (a5 p):=by
  apply Continuous.prodMk _ continuous_const
  refine Topology.IsInducing.subtypeVal.continuous_iff.mpr ?_
  refine continuous_matrix fun i j=> ?_
  change Continuous fun c:ℝ=> (Matrix.transvection (0:Fin 2) 1 c) i j
  fin_cases i<;>fin_cases j<;>simp [Matrix.transvection,Matrix.single]<;>fun_prop
theorem cj (p:ℕ) [Fact p.Prime]:
    Continuous (fun q:o p×ℝ=>a5 p q.2•q.1):=
  ((cC p).comp continuous_snd).smul continuous_fst
variable (p:ℕ) [Fact p.Prime]
abbrev a4:=b3×SL(2,ℚ_[p])
private def jR: (a4 p×ℝ)≃ₜ
    ((b3×ℝ)×SL(2,ℚ_[p])) where
  toFun x:=((x.1.1,x.2),x.1.2)
  invFun x:=((x.1.1,x.2),x.1.2)
  left_inv:=fun _=>rfl
  right_inv:=fun _=>rfl
  continuous_toFun:=((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
    (continuous_snd.comp continuous_fst)
  continuous_invFun:=((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
    (continuous_snd.comp continuous_fst)
noncomputable def ag (q:a4 p×ℝ):a0 p:=
  (bn q.1.1 q.2,q.1.2)
theorem bY:IsOpenEmbedding (ag p):=by
  have h:IsOpenEmbedding (fun q:b3×ℝ=>bn q.1 q.2):=
    kp.isOpenEmbedding_subtypeVal.comp ct.isOpenEmbedding
  exact (h.prodMap (Homeomorph.refl SL(2,ℚ_[p])).isOpenEmbedding).comp (jR p).isOpenEmbedding
private theorem fF
    {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (Γ:Subgroup G) {O:Set G} (hO:IsOpen O) (hn:1∈O)
    (hl:∀a∈O,a∈Γ→a=1) (g:G):
    ∃U:Set G,IsOpen U∧g∈U∧InjOn (QuotientGroup.mk:G→G⧸Γ) U:=by
  let r (q:G×G):=q.1⁻¹*q.2
  have hr:Continuous r:=continuous_fst.inv.mul continuous_snd
  have h:r⁻¹' O∈𝓝 (g,g):=hr.continuousAt.preimage_mem_nhds
    (hO.mem_nhds (show r (g,g)∈O by simpa [r] using hn))
  rw [nhds_prod_eq,mem_prod_self_iff] at h
  obtain ⟨W,hW,ht⟩:=h
  obtain ⟨U,hh,hU,hu⟩:=mem_nhds_iff.mp hW
  refine ⟨U,hU,hu,fun x hx y hy he=> ?_⟩
  have h0: (x,y)∈r⁻¹' O:=ht ⟨hh hx,hh hy⟩
  change x⁻¹*y∈O at h0
  exact eq_of_inv_mul_eq_one (hl _ h0 (QuotientGroup.eq.mp he))
theorem gs (g:a0 p):
    ∃U:Set (a0 p),IsOpen U∧g∈U∧
      InjOn (QuotientGroup.mk:a0 p→ o p) U:=by
  obtain ⟨O,hO,hh,h0⟩:=ck p
  exact fF (diagonal p).range hO hh h0 g
noncomputable def ai (g:a0 p)
    (q:a4 p×ℝ):o p:=
  QuotientGroup.mk (ag p q*g)
theorem cV (g:a0 p):Continuous (ai p g):=
  QuotientGroup.continuous_mk.comp
    ((bY p).continuous.mul continuous_const)
theorem cW (g:a0 p) (z:a4 p)
    (t a:ℝ):a5 p a•ai p g (z,t)=
      ai p g (z,t+a):=by
  change QuotientGroup.mk (a5 p a* (ag p (z,t)*g))=_
  rw [←mul_assoc]
  have h:a5 p a*ag p (z,t)=ag p (z,t+a):=by
    apply Prod.ext
    · exact et z.1 t a
    · change 1*z.2=z.2
      exact one_mul _
  rw [h]
  rfl
private noncomputable def bI:a4 p:=((0,⟨1,one_ne_zero⟩),1)
private theorem eD:ag p (bI p,0)=1:=by
  apply Prod.ext
  · apply Subtype.ext
    change !![((1:ℝ)⁻¹+0*0),0*1;0,1]=(1:Matrix (Fin 2) (Fin 2) ℝ)
    rw [Matrix.one_fin_two]
    simp
  · rfl
theorem ir (g:a0 p)
    (U:Set (a4 p)) (I:Set ℝ)
    (hU:bI p∈U) (hI:0∈I):
    QuotientGroup.mk g∈range (fun q:U×ˢ I=>ai p g q.val):=by
  refine ⟨⟨(bI p,0),hU,hI⟩,?_⟩
  change QuotientGroup.mk (ag p (bI p,0)*g)=_
  rw [eD,one_mul]
theorem iE (g:a0 p):
    ∃ (U:Set (a4 p)) (I:Set ℝ),
      IsOpen U∧IsOpen I∧bI p∈U∧0∈I∧
      IsOpenEmbedding (fun q: (U×ˢ I:Set (a4 p×ℝ))=>
        ai p g q.val):=by
  obtain ⟨W,hW,hg,hh⟩:=gs p g
  let H (q:a4 p×ℝ):=ag p q*g
  have hH:IsOpenEmbedding H:=(Homeomorph.mulRight g).isOpenEmbedding.comp
    (bY p)
  have hc:H (bI p,0)=g:=by
    change ag p (bI p,0)*g=g
    rw [eD,one_mul]
  have hN:H⁻¹' W∈𝓝 (bI p,0):=
    hH.continuous.continuousAt.preimage_mem_nhds (hW.mem_nhds (hc.symm▸hg))
  rw [nhds_prod_eq,mem_prod_iff] at hN
  obtain ⟨A,hA,B,hB,hAB⟩:=hN
  obtain ⟨U,hn,hU,hu⟩:=mem_nhds_iff.mp hA
  obtain ⟨I,hl,hI,hi⟩:=mem_nhds_iff.mp hB
  let j: (U×ˢ I:Set (a4 p×ℝ))→_:=Subtype.val
  have hj:IsOpenEmbedding j:=(hU.prod hI).isOpenEmbedding_subtypeVal
  have h0 (q:U×ˢ I):H (j q)∈W:=hAB ⟨hn q.property.1,hl q.property.2⟩
  refine ⟨U,I,hU,hI,hu,hi,IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_⟩
  · exact QuotientGroup.continuous_mk.comp (hH.continuous.comp hj.continuous)
  · intro x y he
    exact hj.injective (hH.injective (hh (h0 x) (h0 y) he))
  · exact QuotientGroup.isOpenMap_coe.comp (hH.isOpenMap.comp hj.isOpenMap)
end a1
end
section
namespace a1
open af a9
open Filter Function Matrix MeasureTheory Set Topology
open Matrix.SpecialLinearGroup
open scoped MatrixGroups
variable (p:ℕ) [Fact p.Prime]
theorem eI:LocallyCompactSpace (a0 p):=by
  have :LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℝ):=
    inferInstanceAs (LocallyCompactSpace (Fin 2→Fin 2→ℝ))
  have :LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℚ_[p]):=
    inferInstanceAs (LocallyCompactSpace (Fin 2→Fin 2→ℚ_[p]))
  have :LocallyCompactSpace SL(2,ℝ):=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n:=Fin 2) (R:=ℝ)).locallyCompactSpace
  have :LocallyCompactSpace SL(2,ℚ_[p]):=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n:=Fin 2) (R:=ℚ_[p])).locallyCompactSpace
  exact inferInstanceAs (LocallyCompactSpace (SL(2,ℝ)×SL(2,ℚ_[p])))
variable [MeasurableSpace (o p)] [BorelSpace (o p)]
theorem h4
    {K:Set (o p)} (hK:IsCompact K)
    {U:Set (a0 p)} (hU:IsOpen U) (hC:1∈U):
    ∃ (m:ℕ) (label:o p→Fin m→Bool),Measurable label∧
      ∀x∈K,∀y∈K,label x=label y→∃a∈U,y=a•x:=by
  classical
  let π:a0 p→ o p:=QuotientGroup.mk
  have hπ:IsOpenMap π:=QuotientGroup.isOpenMap_coe
  let M (q:a0 p×a0 p):=q.1*q.2⁻¹
  have hM:Continuous M:=continuous_fst.mul continuous_snd.inv
  have hN:M⁻¹' U∈𝓝 ((1:a0 p),1):=
    (hU.preimage hM).mem_nhds (show M (1,1)∈U by simpa [M] using hC)
  rw [nhds_prod_eq,mem_prod_self_iff] at hN
  obtain ⟨h0,hA,hu⟩:=hN
  obtain ⟨W,hh,hW,hB⟩:=mem_nhds_iff.mp hA
  have hv (a b:a0 p) (ha:a∈W) (hb:b∈W):a*b⁻¹∈U:=
    hu (show (a,b)∈h0×ˢ h0 from ⟨hh ha,hh hb⟩)
  let V (g:a0 p):=π '' ((fun w:a0 p=>w*g) '' W)
  have hV (g:a0 p):IsOpen (V g):=
    hπ _ ((Homeomorph.mulRight g).isOpenMap _ hW)
  have hr:K⊆⋃g,V g:=by
    intro x _
    obtain ⟨g,rfl⟩:=QuotientGroup.mk_surjective x
    exact mem_iUnion.mpr ⟨g,g,⟨1,hB,one_mul _⟩,rfl⟩
  obtain ⟨J,hJ⟩:=hK.elim_finite_subcover V hV hr
  let m:=Fintype.card (↥J)
  let e:↥J≃Fin m:=Fintype.equivFin _
  let O (i:Fin m):=V (e.symm i).val
  let label (x:o p) (i:Fin m):Bool:=if x∈O i then true else false
  have ht:Measurable label:=by
    apply measurable_pi_lambda
    intro i
    exact Measurable.ite (hV _).measurableSet measurable_const measurable_const
  refine ⟨m,label,ht,?_⟩
  intro x hx y _ hE
  obtain ⟨g,hg,hl⟩:=mem_iUnion₂.mp (hJ hx)
  let i:=e ⟨g,hg⟩
  have hO:O i=V g:=by simp [O,i]
  have hF:x∈O i:=hO.symm▸hl
  have hz:label x i=true:=if_pos hF
  have hn:y∈O i:=by
    by_contra hH
    have H:=congrFun hE i
    rw [hz,show label y i=false from if_neg hH] at H
    contradiction
  rw [hO] at hn
  obtain ⟨_,⟨a,ha,rfl⟩,rfl⟩:=hl
  obtain ⟨_,⟨b,hb,rfl⟩,rfl⟩:=hn
  refine ⟨b*a⁻¹,hv b a hb ha,?_⟩
  change π (b*g)=π ((b*a⁻¹)*(a*g))
  rw [mul_assoc,inv_mul_cancel_left]
end a1
end
section
namespace a1
open Finset
end a1
end
section
namespace a1
open Filter Finset Function MeasureTheory Set
open scoped ENNReal SetRel Topology Uniformity
variable {X ι:Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
end a1
end
section
namespace a1
open Set MeasureTheory TopologicalSpace
open a9 av af
open scoped ENNReal
local instance (p:ℕ) [Fact p.Prime]:T2Space (o p):=sliceQuotient_t2SpaceHH2 p
end a1
end
section
namespace a1
open Filter Set Topology
open av
end a1
end
section
namespace a1
open Set Matrix Matrix.SpecialLinearGroup Topology TopologicalSpace
open a9 av af
open scoped MatrixGroups Matrix.Norms.Elementwise
local instance {R:Type*} [NormedAddCommGroup R] [ProperSpace R]:
    ProperSpace (Matrix (Fin 2) (Fin 2) R):=
  inferInstanceAs (ProperSpace (Fin 2→Fin 2→R))
end a1
end
section
namespace a1
open Set Filter Topology
open a9 av af
open scoped Matrix.Norms.Elementwise
end a1
end
section
namespace a1
open av
open Filter Function Set Topology
theorem fI
    {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    (Γ:Subgroup G) {K:Set (G⧸Γ)} (hK:IsCompact K)
    {S:Set G} (hS:IsOpen S) (hE:1∈S) (hR:∀a∈S,a∈Γ→a=1)
    (a:G) {O:Set G} (hO:O∈𝓝 (1:G)):
    ∃ (H V:Set G),IsCompact H∧H∈𝓝 (1:G)∧IsOpen V∧1∈V∧V⊆O∧
      (∀v∈V,a*v*a⁻¹∈H)∧
      ∀x∈K,∀b∈H,∀w∈V,b•x=w•x→b=w:=by
  obtain ⟨W,hW,hA⟩:=d9 Γ hK hS hE hR
  let d (z:G×G):=z.1⁻¹*z.2
  have hd:Continuous d:=continuous_fst.inv.mul continuous_snd
  have hM:d⁻¹' W∈𝓝 ((1:G),(1:G)):=
    hd.continuousAt.preimage_mem_nhds (by simpa [d] using hW)
  obtain ⟨P,hP,Q,hQ,hPQ⟩:=mem_nhds_prod_iff.mp hM
  obtain ⟨Q₀,hr,hu,hl⟩:=mem_nhds_iff.mp hQ
  obtain ⟨H,hH,ht,hn⟩:=exists_compact_subset hu hl
  have hh:H∈𝓝 (1:G):=mem_interior_iff_mem_nhds.mp ht
  let c (v:G):=a*v*a⁻¹
  have hc:Continuous c:=(continuous_const.mul continuous_id).mul continuous_const
  have hJ:c⁻¹' H∈𝓝 (1:G):=
    hc.continuousAt.preimage_mem_nhds (by simpa [c] using hh)
  obtain ⟨V,h0,hF,hz⟩:=mem_nhds_iff.mp (inter_mem (inter_mem hP hJ) hO)
  refine ⟨H,V,hH,hh,hF,hz,fun _ hv=> (h0 hv).2,
    fun _ hv=> (h0 hv).1.2,?_⟩
  intro x hx b hb w hw he
  have hN:w⁻¹*b∈W:=@hPQ (w,b) ⟨(h0 hw).1.1,hr (hn hb)⟩
  have hB: (w⁻¹*b)•x=x:=by rw [mul_smul,he,inv_smul_smul]
  have hC:=hA x hx (w⁻¹*b) hN hB
  exact (inv_mul_eq_one.mp hC).symm
theorem iD {G X:Type*} [Group G] [MulAction G X]
    (a:G) (K:Set X) (H V:Set G)
    (hu:∀v∈V,a*v*a⁻¹∈H)
    (hn:∀x∈K,∀b∈H,∀w∈V,b•x=w•x→b=w)
    (x y:X) (v:G) (hv:v∈V) (hB:v•x=y) (n:ℕ)
    (hr:∀j≤n,a^j•x∈K)
    (hh:∀j≤n,
      (∃w∈V,w• (a^j•x)=a^j•y)∨
        (a^j*v*(a^j)⁻¹∈H→a^j*v*(a^j)⁻¹∈V)):
    ∀j≤n,a^j*v*(a^j)⁻¹∈V∧ (a^j*v*(a^j)⁻¹)• (a^j•x)=a^j•y:=by
  have h0 (j:ℕ): (a^j*v*(a^j)⁻¹)• (a^j•x)=a^j•y:=by
    rw [←mul_smul,inv_mul_cancel_right,mul_smul,hB]
  intro j hj
  refine ⟨?_,h0 j⟩
  induction j with
  | zero=>simpa only [pow_zero,one_mul,inv_one,mul_one] using hv
  | succ j ih=>
    have hl:a^(j+1)*v*(a^(j+1))⁻¹=
        a* (a^j*v*(a^j)⁻¹)*a⁻¹:=by rw [pow_succ'];group
    have hIn:a^(j+1)*v*(a^(j+1))⁻¹∈H:=by
      rw [hl]
      exact hu _ (ih (Nat.le_of_succ_le hj))
    rcases hh (j+1) hj with ⟨w,hw,hA⟩ | ht
    · have hz:=hn _ (hr (j+1) hj) _ hIn w hw ((h0 (j+1)).trans hA.symm)
      exact hz▸hw
    · exact ht hIn
end a1
end
section
namespace a1
open Finset Function MeasureTheory Set
open scoped ENNReal
variable {X α β:Type*} [MeasurableSpace X]
end a1
end
section
namespace a1
open Set Finset Filter Function MeasureTheory
open scoped ENNReal Topology
variable {X α β:Type*}
variable [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
private theorem fc [Fintype α] [Fintype β]
    (μ:ProbabilityMeasure X) (a:X→α) (b:X→β)
    (ha:∀i,MeasurableSet (a7 a i)) (hb:∀i,MeasurableSet (a7 b i)):
    a3 (a7 (fun x=> (a x,b x))) μ≤
      a3 (a7 a) μ+a3 (a7 b) μ:=by
  rw [funext (bK a b)]
  exact eB μ _ _ (bu a) (bu b) ha hb
private theorem ek [Fintype α] (μ:ProbabilityMeasure X)
    (f:X→X) (hf:MeasurePreserving f (μ:Measure X) μ) (P:α→Set X)
    (hP:∀x:X, ∃! i,x∈P i) (hm:∀i,MeasurableSet (P i)):
    ∀n:ℕ,a3 (a6 f P (n:=n)) μ≤ (n:ℝ)*a3 P μ:=by
  classical
  intro n
  induction n with
  | zero=>
    have hh:Nonempty (Fin 0→α):=⟨Fin.elim0⟩
    have h:=cx μ (a6 f P (n:=0))
      (bh f P hP _) (aT f hf.measurable P hm)
    simpa [Fintype.card_fun] using h
  | succ n ih=>
    have h:=eC μ f hf.measurable P hP hm n 1
    have he:μ.map (hf.measurable.iterate n).aemeasurable=μ:=by
      apply Subtype.ext
      exact (hf.iterate n).map_eq
    rw [he] at h
    have h0:a3 (a6 f P (n:=1)) μ=a3 P μ:=by
      unfold a3
      have heq (w:Fin 1→α):a6 f P w=P (w 0):=by
        ext x
        simp only [a6,mem_iInter,Set.mem_preimage]
        refine ⟨fun h=>h 0,fun h t=> ?_⟩
        rw [Subsingleton.elim t 0]
        exact h
      simp_rw [heq]
      exact Equiv.sum_comp (Equiv.funUnique (Fin 1) α) (fun i=>
        Real.negMulLog (((μ:Measure X) (P i)).toReal))
    rw [h0] at h
    rw [Nat.cast_succ,add_mul,one_mul]
    exact h.trans (add_le_add ih le_rfl)
theorem g3 {Y:Type*} [MetricSpace Y]
    [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (f:C(Y,Y)) (μ:ProbabilityMeasure Y) (ht:MeasurePreserving f (μ:Measure Y) μ)
    (hV:∀δ>0,∀η>0,∃ (k m:ℕ) (a:Y→Fin k) (b:Y→Fin m),
      (∀i,MeasurableSet (a⁻¹' {i}))∧ (∀j,MeasurableSet (b⁻¹' {j}))∧
      a3 (fun j=>b⁻¹' {j}) μ<η∧
      ∀ (n:ℕ) (x y:Y),a x=a y→
        (∀j≤n,b ((f^[j]) x)=b ((f^[j]) y))→
        ∀j≤n,dist ((f^[j]) x) ((f^[j]) y)<δ):
    a8 f μ=0:=by
  classical
  refine le_antisymm ?_ bot_le
  unfold a8
  refine iSup_le fun l=>iSup_le fun Q=>iSup_le fun hQ=>iSup_le fun hB=> ?_
  obtain ⟨q,lr,hq,ih⟩:=jf f Q μ ht hQ hB
  rw [hq]
  suffices q≤0 by simp [ENNReal.ofReal_eq_zero.mpr this]
  apply le_of_forall_pos_le_add
  intro ε hε
  let η:=ε/2
  have hη:0<η:=half_pos hε
  obtain ⟨C,hC,hA,hR⟩:=cU μ Q hQ hB η hη
  obtain ⟨δ,lq,lg⟩:=cZ Q C hQ hC hA
  obtain ⟨k,m,a,b,ha,hb,hE,hT⟩:=hV δ lq η hη
  let A:=aV Q C
  let G:=⋃i,C i
  let h0:=bz Q hQ
  let e:=bz A (aM Q C hQ)
  have lj:a7 e=A:=bD _ _
  have hX:a7 h0=Q:=bD _ _
  have hJ:∀i,MeasurableSet (A i):=cF Q C hB
    (fun i=> (hC i).isClosed.measurableSet)
  let M:=a3 (a7 a) μ
  let c:=a3 (a7 b) μ+a3 A μ
  have hN (n:ℕ):a3 (a6 f Q (n:=n+1)) μ≤
      M+ ((n+1:ℕ):ℝ)*c:=by
    let w (x:Y) (t:Fin (n+1)):=b ((f^[t.val]) x)
    let v (x:Y) (t:Fin (n+1)):=h0 ((f^[t.val]) x)
    let r (x:Y) (t:Fin (n+1)):=e ((f^[t.val]) x)
    have hw:a7 w=a6 f (a7 b) (n:=n+1):=
      bx b f (n+1)
    have hv:a7 v=a6 f Q (n:=n+1):=by
      rw [show v=fun x t=>h0 ((f^[t.val]) x) from rfl,bx,hX]
    have hr:a7 r=a6 f A (n:=n+1):=by
      rw [show r=fun x t=>e ((f^[t.val]) x) from rfl,bx,lj]
    have hM:∀i,MeasurableSet (a7 w i):=
      hw▸aT f ht.measurable (a7 b) hb
    have hK:∀i,MeasurableSet (a7 r i):=
      hr▸aT f ht.measurable A hJ
    have hO (x y:Y) (heq: (a x,w x,r x)=(a y,w y,r y)):v x=v y:=by
      have lh:=congrArg Prod.fst heq
      have ln:=congrArg (fun z=>z.2.1) heq
      have ll:=congrArg (fun z=>z.2.2) heq
      have hZ:=hT n x y lh fun j hj=>congrFun ln ⟨j,Nat.lt_succ_of_le hj⟩
      funext t
      let x₀:=(f^[t.val]) x
      let hh:=(f^[t.val]) y
      change h0 x₀=h0 hh
      have he:e x₀=e hh:=congrFun ll t
      have hl (z:Y):z∈Q (h0 z):=(Classical.choose_spec (hQ z)).1
      have hH (z:Y) (hz:z∈G):e z=none:=
        (aM Q C hQ z).unique
          (Classical.choose_spec (aM Q C hQ z)).1 hz
      have hu (z:Y) (hz:z∉G):e z=some (h0 z):=
        (aM Q C hQ z).unique
          (Classical.choose_spec (aM Q C hQ z)).1 ⟨hl z,hz⟩
      by_cases hx:x₀∈G
      · have hy:hh∈G:=by
          by_contra hy
          rw [hH _ hx,hu _ hy] at he
          cases he
        obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hx
        obtain ⟨j,hj⟩:=Set.mem_iUnion.mp hy
        have heq:i=j:=by
          by_contra hn
          exact (not_le_of_gt (hZ t.val (Nat.le_of_lt_succ t.isLt))).elim
            ((le_of_lt (by linarith :δ<2*δ)).trans (lg i j hn _ hi _ hj))
        exact ((hQ x₀).unique (hl x₀) (hA i hi)).trans
          (heq.trans ((hQ hh).unique (hl hh) (hA j hj)).symm)
      · have hy:hh∉G:=by
          intro hy
          rw [hu _ hx,hH _ hy] at he
          cases he
        rw [hu _ hx,hu _ hy] at he
        exact Option.some.inj he
    have hF (i: (Fin (n+1)→Fin m)× (Fin (n+1)→Option (Fin l))):
        MeasurableSet (a7 (fun x=> (w x,r x)) i):=by
      rw [bK]
      exact (hM _).inter (hK _)
    have hY (i:Fin k× (Fin (n+1)→Fin m)× (Fin (n+1)→Option (Fin l))):
        MeasurableSet (a7 (fun x=> (a x,w x,r x)) i):=by
      rw [bK]
      exact (ha _).inter (hF _)
    let :Nonempty (Fin (n+1)→Fin l):=⟨v (Classical.choice
      (nonempty_of_isProbabilityMeasure (μ:Measure Y)))⟩
    have H:=(di μ v (fun x=> (a x,w x,r x)) hY hO).trans
      (fc μ a (fun x=> (w x,r x)) ha hF)
    calc
      _≤M+ (a3 (a7 w) μ+a3 (a7 r) μ):=
        hv▸H.trans (add_le_add le_rfl (fc μ w r hM hK))
      _≤_:=by
        change _≤M+ ((n+1:ℕ):ℝ)*
          (a3 (a7 b) μ+a3 A μ)
        rw [hw,hr,mul_add]
        exact add_le_add le_rfl (add_le_add
          (ek μ f ht (a7 b) (bu b) hb _)
          (ek μ f ht A (aM Q C hQ) hJ _))
  have lf:Tendsto (fun n:ℕ=> ((n+1:ℕ):ℝ)) atTop atTop:=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hU:Tendsto (fun n:ℕ=>M/((n+1:ℕ):ℝ)+c) atTop (𝓝 c):=by
    simpa only [zero_add] using (tendsto_const_nhds.div_atTop lf).add tendsto_const_nhds
  have lk:q≤c:=by
    refine le_of_tendsto_of_tendsto' ih hU fun n=> ?_
    have h:=div_le_div_of_nonneg_right (hN n) (show (0:ℝ)≤ ((n+1:ℕ):ℝ) by positivity)
    have hdiv: ((n+1:ℕ):ℝ)*c/((n+1:ℕ):ℝ)=c:=by
      field_simp [show ((n+1:ℕ):ℝ)≠0 by positivity]
    simpa only [add_div,hdiv] using h
  have hS:c≤0+ε:=by
    change a3 (a7 b) μ<η at hE
    dsimp [c,η] at *
    linarith only [hE,hR]
  exact lk.trans hS
end a1
end
section
namespace a1
open av af a9
open Filter Function MeasureTheory Set Topology
open scoped ENNReal
variable (p:ℕ) [Fact p.Prime]
variable [MeasurableSpace (o p)] [BorelSpace (o p)]
private theorem ed
    {K:Set (o p)} (hK:IsCompact K)
    {V:Set (a0 p)} (hV:IsOpen V) (hh:1∈V):
    ∃ (m:ℕ) (b:K→Fin m),(∀i,MeasurableSet (b⁻¹' {i}))∧
      ∀x y,b x=b y→∃v∈V,v• (x:o p)=(y:o p):=by
  obtain ⟨n,L,hL,h0⟩:=h4 p hK hV hh
  let e:=Fintype.equivFin (Fin n→Bool)
  let b (x:K):=e (L x)
  refine ⟨_,b,fun i=> ?_,fun x y hn=> ?_⟩
  · have hl:b⁻¹' {i}=(fun x:K=>L x)⁻¹' {e.symm i}:=by
      ext x
      change e (L x)=i↔L x=e.symm i
      exact ⟨fun h=>by rw [←h,e.symm_apply_apply],
        fun h=> (congrArg e h).trans (e.apply_symm_apply i)⟩
    rw [hl]
    exact (hL.comp measurable_subtype_coe) (measurableSet_singleton _)
  · obtain ⟨v,hv,he⟩:=h0 x x.property y y.property (e.injective hn)
    exact ⟨v,hv,he.symm⟩
theorem fM
    {K:Set (o p)} (hK:IsCompact K)
    (D:MetricSpace K)
    (hD:D.toUniformSpace.toTopologicalSpace=(inferInstance:TopologicalSpace K))
    [BorelSpace K] (a:a0 p)
    (f:C(K,K)) (μ:ProbabilityMeasure K) (ln:MeasurePreserving f (μ:Measure K) μ)
    (h0:∀ (n:ℕ) (x:K),((f^[n]) x).val=a^n•x.val)
    (P:o p→Prop)
    (hB:∀τ>0,∃L:Set (o p),IsCompact L∧
      (∀x∈L,P x)∧ (μ:Measure K) (Subtype.val⁻¹' L)ᶜ<ENNReal.ofReal τ)
    (hE:∀L:Set (o p),IsCompact L→ (∀x∈L,P x)→
      ∀H V:Set (a0 p),IsCompact H→IsOpen V→ (1:a0 p)∈V→
        ∃U:Set (a0 p),IsOpen U∧1∈U∧
          ∀v∈U,∀j:ℕ,let w:=a^j*v*(a^j)⁻¹
            ∀x∈L,w•x∈L→w∈H→w∈V):
    a8 f μ=0:=by
  let :MetricSpace K:=D.replaceTopology hD.symm
  let :CompactSpace K:=isCompact_iff_compactSpace.mp hK
  let :LocallyCompactSpace (a0 p):=eI p
  let :T2Space (o p):=sliceQuotient_t2SpaceHH2 p
  apply g3 f μ ln
  intro δ ll η hη
  obtain ⟨O,hO,hN,hA⟩:=f0 (G:=a0 p) hK D hD ll
  obtain ⟨S,hS,hR,lk⟩:=ck p
  obtain ⟨H,V,hH,_,hV,hh,lf,hT,hz⟩:=
    fI (diagonal p).range hK
      hS hR lk a (hO.mem_nhds hN)
  obtain ⟨m,q,hq,hY⟩:=ed p hK hV hh
  let Q (i:Fin m):Set K:=q⁻¹' {i}
  have hQ (x:K): ∃! i,x∈Q i:=⟨q x,rfl,fun _ hi=>hi.symm⟩
  obtain ⟨τ,lq,hu⟩:=jn μ Q hQ hq η hη
  obtain ⟨L,hL,hP,hM⟩:=hB τ lq
  let G:Set K:=Subtype.val⁻¹' L
  have hG:MeasurableSet G:=measurable_subtype_coe hL.isClosed.measurableSet
  obtain ⟨b,hb,hZ,hr⟩:=hu hG hM
  obtain ⟨U,hU,hX,ht⟩:=hE L hL hP H V hH hV hh
  obtain ⟨k,c,hc,hJ⟩:=ed p hK
    (hV.inter hU) ⟨hh,hX⟩
  refine ⟨k,m+1,c,b,hc,hb,hZ,?_⟩
  intro n x y lh heq
  obtain ⟨v,hv,hl⟩:=hJ x y lh
  have hC (j:ℕ) (_hj:j≤n):a^j•x.val∈K:=
    h0 j x▸ ((f^[j]) x).property
  have hn (j:ℕ) (hj:j≤n):
      (∃w∈V,w• (a^j•x.val)=a^j•y.val)∨
        (a^j*v*(a^j)⁻¹∈H→a^j*v*(a^j)⁻¹∈V):=by
    rcases hr ((f^[j]) x) ((f^[j]) y) (heq j hj) with ⟨hx,hy⟩ | ⟨i,lg,lj⟩
    · right
      intro hw
      let w:=a^j*v*(a^j)⁻¹
      have ih:w• (a^j•x.val)=a^j•y.val:=by
        change (a^j*v*(a^j)⁻¹)• (a^j•x.val)=a^j•y.val
        rw [←mul_smul,inv_mul_cancel_right,mul_smul,hl]
      apply ht v hv.2 j (a^j•x.val) (h0 j x▸hx) _ hw
      rw [ih,←h0]
      exact hy
    · left
      obtain ⟨w,hw,he⟩:=hY ((f^[j]) x) ((f^[j]) y) (lg.trans lj.symm)
      exact ⟨w,hw,by simpa only [h0] using he⟩
  have hF:=iD a K H V hT hz x.val y.val v hv.1
    hl n hC hn
  intro j hj
  obtain ⟨hw,he⟩:=hF j hj
  apply hA _ (lf hw) ((f^[j]) x) ((f^[j]) y)
  simpa only [h0] using he
end a1
end
section
namespace a1
open Filter Function MeasureTheory MeasureTheory.Measure ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
variable {Z:Type*} [MeasurableSpace Z]
noncomputable def au (ν:Measure (Z×ℝ)) [IsFiniteMeasure ν]:Kernel Z ℝ:=
  condDistrib Prod.snd Prod.fst ν
instance (ν:Measure (Z×ℝ)) [IsFiniteMeasure ν]:IsMarkovKernel (au ν):=by
  unfold au
  infer_instance
theorem bq (ν:Measure (Z×ℝ)) [IsFiniteMeasure ν]:
    (ν.map Prod.fst)⊗ₘ au ν=ν:=by
  have h:=compProd_map_condDistrib (mβ:=‹MeasurableSpace Z›) (X:=(Prod.fst:Z×ℝ→Z)) (μ:=ν)
    (Y:=(Prod.snd:Z×ℝ→ℝ)) measurable_snd.aemeasurable
  change (ν.map Prod.fst)⊗ₘ au ν=ν.map id at h
  rwa [Measure.map_id] at h
noncomputable def al (ν:Measure (Z×ℝ)) [IsFiniteMeasure ν]
    (z:Z) (t:ℝ):Measure ℝ:=
  (au ν z).map (fun s=>s-t)
instance (ν:Measure (Z×ℝ)) [IsFiniteMeasure ν] (z:Z) (t:ℝ):
    IsProbabilityMeasure (al ν z t):=
  Measure.isProbabilityMeasure_map (measurable_id.sub_const t).aemeasurable
theorem gX (ν:Measure (Z×ℝ)) [IsFiniteMeasure ν]
    (z:Z) (t a:ℝ):al ν z (t+a)=
      (al ν z t).map (fun s=>s-a):=by
  unfold al
  have ha:Measurable (fun s:ℝ=>s-a):=measurable_id.sub_const a
  have ht:Measurable (fun s:ℝ=>s-t):=measurable_id.sub_const t
  rw [Measure.map_map ha ht]
  congr 1
  funext s
  simp only [comp_apply]
  ring
theorem jJ (ν:Measure (Z×ℝ)) [IsFiniteMeasure ν] (a b:ℝ):
    au (ν.map (Prod.map id (fun s:ℝ=>a*s+b)))=ᵐ[ν.map Prod.fst]
      (au ν).map (fun s:ℝ=>a*s+b):=by
  let f (s:ℝ):=a*s+b
  have hf:Measurable f:=(measurable_id.const_mul a).add_const b
  let F:Z×ℝ→Z×ℝ:=Prod.map id f
  have hF:Measurable F:=measurable_id.prodMap hf
  have h₁:=condDistrib_map (ν:=ν) (f:=F) (X:=(Prod.fst:Z×ℝ→Z))
    (Y:=(Prod.snd:Z×ℝ→ℝ)) measurable_fst.aemeasurable measurable_snd.aemeasurable
    hF.aemeasurable
  have h₂:=condDistrib_comp (mβ:=‹MeasurableSpace Z›) (μ:=ν) (Prod.fst:Z×ℝ→Z)
    (Y:=(Prod.snd:Z×ℝ→ℝ)) measurable_snd.aemeasurable hf
  exact h₁.trans h₂
theorem ic (ν:Measure (Z×ℝ)) [IsFiniteMeasure ν] (a b:ℝ):
    ∀ᵐ z∂(ν.map Prod.fst),∀t:ℝ,
      al (ν.map (Prod.map id (fun s:ℝ=>a*s+b))) z (a*t+b)=
        (al ν z t).map (fun s:ℝ=>a*s):=by
  let f (s:ℝ):=a*s+b
  have hf:Measurable f:=(measurable_id.const_mul a).add_const b
  filter_upwards [jJ ν a b] with z hz t
  unfold al
  have hC:Measurable (fun s:ℝ=>s-(a*t+b)):=measurable_id.sub_const (a*t+b)
  have ht:Measurable (fun s:ℝ=>s-t):=measurable_id.sub_const t
  have ha:Measurable (fun s:ℝ=>a*s):=measurable_id.const_mul a
  rw [hz,Kernel.map_apply _ hf,Measure.map_map hC hf,Measure.map_map ha ht]
  congr 1
  funext s
  simp only [comp_apply]
  ring
theorem dX {W:Type*} [MeasurableSpace W]
    (ν:Measure (Z×ℝ)) [IsFiniteMeasure ν] (e:Z→W) (he:MeasurableEmbedding e):
    ∀ᵐ z∂ν.map Prod.fst,
      au (ν.map (Prod.map e id)) (e z)=au ν z:=by
  rcases isEmpty_or_nonempty Z with h | h
  · exact (ae_of_all _ fun z=>isEmptyElim z)
  let ρ:=ν.map Prod.fst
  let κ:=au ν
  let f:Z×ℝ→W×ℝ:=Prod.map e id
  let h0:=ν.map f
  let η:=κ.comap he.invFun he.measurable_invFun
  have hInv (z:Z):he.invFun (e z)=z:=he.leftInverse_invFun z
  have hf:Measurable f:=he.measurable.prodMap measurable_id
  have hl:h0.map Prod.fst=ρ.map e:=by
    change (ν.map f).map Prod.fst=(ν.map Prod.fst).map e
    rw [Measure.map_map measurable_fst hf,Measure.map_map he.measurable measurable_fst]
    rfl
  have hh:ρ.map e⊗ₘ η=h0:=by
    change ρ.map e⊗ₘ η=ν.map f
    rw [←bq ν]
    ext A hA
    rw [Measure.compProd_apply hA,Measure.map_apply hf hA,Measure.compProd_apply (hf hA),
      lintegral_map (Kernel.measurable_kernel_prodMk_left hA) he.measurable]
    apply lintegral_congr_ae
    exact Eventually.of_forall fun z=>by
      change η (e z) (Prod.mk (e z)⁻¹' A)=κ z (Prod.mk z⁻¹' (f⁻¹' A))
      simp only [η,Kernel.comap_apply,hInv]
      rfl
  have hComp:ρ.map e⊗ₘ au h0=ρ.map e⊗ₘ η:=by
    rw [hh,←hl]
    exact bq h0
  have h:=ae_of_ae_map he.measurable.aemeasurable (Kernel.ae_eq_of_compProd_eq hComp)
  filter_upwards [h] with z hz
  simpa only [η,Kernel.comap_apply,hInv] using hz
theorem jy {W:Type*} [MeasurableSpace W]
    (ν:Measure (Z×ℝ)) [IsFiniteMeasure ν] (e:Z≃ᵐ W):
    ∀ᵐ z∂ν.map Prod.fst,
      au (ν.map (Prod.map e id)) (e z)=au ν z:=
  dX ν e e.measurableEmbedding
theorem bX {W:Type*} [MeasurableSpace W]
    {hh h0:Measure (W×ℝ)} [IsFiniteMeasure hh] [IsFiniteMeasure h0]
    (he:hh=h0) (z:W) (t:ℝ):
    al hh z t=al h0 z t:=by
  subst h0
  rfl
theorem gj {W:Type*} [MeasurableSpace W]
    (ν:Measure (Z×ℝ)) [IsFiniteMeasure ν] (e:Z≃ᵐ W) (a b:ℝ):
    ∀ᵐ z∂ν.map Prod.fst,∀t:ℝ,
      al (ν.map (Prod.map e (fun s:ℝ=>a*s+b))) (e z) (a*t+b)=
        (al ν z t).map (fun s:ℝ=>a*s):=by
  let f (s:ℝ):=a*s+b
  have hf:Measurable f:=(measurable_id.const_mul a).add_const b
  let F:Z×ℝ→Z×ℝ:=Prod.map id f
  have hF:Measurable F:=measurable_id.prodMap hf
  let h0:=ν.map F
  have hh:h0.map Prod.fst=ν.map Prod.fst:=by
    change (ν.map F).map Prod.fst=_
    rw [Measure.map_map measurable_fst hF]
    rfl
  have hl:h0.map (Prod.map e id)=ν.map (Prod.map e f):=by
    change (ν.map F).map (Prod.map e id)=_
    rw [Measure.map_map (e.measurable.prodMap measurable_id) hF]
    rfl
  have h:=jy h0 e
  rw [hh] at h
  filter_upwards [h,ic ν a b] with z hz hn t
  refine (bX hl.symm (e z) (a*t+b)).trans ?_
  change (au (h0.map (Prod.map e id)) (e z)).map (fun s=>s-(a*t+b))=_
  rw [hz]
  exact hn t
end a1
end
section
namespace a1
open af a9
open Filter Function MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Topology
open scoped ENNReal ProbabilityTheory
variable (p:ℕ) [Fact p.Prime]
variable [MeasurableSpace (o p)] [BorelSpace (o p)]
variable [MeasurableSpace (a4 p)] [BorelSpace (a4 p)]
noncomputable def aG (ν:Measure (o p))
    (g:a0 p) (U:Set (a4 p)) (I:Set ℝ):
    Measure (a4 p×ℝ):=
  (ν.comap (fun q:U×ˢ I=>ai p g q.val)).map Subtype.val
instance (ν:Measure (o p)) [IsFiniteMeasure ν] (g:a0 p)
    (U:Set (a4 p)) (I:Set ℝ):
    IsFiniteMeasure (aG p ν g U I):=by
  unfold aG
  infer_instance
theorem ez (ν:Measure (o p))
    (g:a0 p) (U:Set (a4 p)) (I:Set ℝ)
    (h0:IsOpenEmbedding (fun q:U×ˢ I=>ai p g q.val)):
    (aG p ν g U I).map (ai p g)=
      ν.restrict (range (fun q:U×ˢ I=>ai p g q.val)):=by
  have hM:Measurable (ai p g):=
    (cV p g).measurable
  unfold aG
  rw [Measure.map_map hM measurable_subtype_coe]
  exact h0.measurableEmbedding.map_comap ν
end a1
end
section
namespace a1
open af a9
open Filter Function MeasureTheory MeasureTheory.Measure ProbabilityTheory Set
open scoped ENNReal
variable (p:ℕ) [Fact p.Prime]
variable [MeasurableSpace (o p)]
variable [MeasurableSpace (a4 p)]
theorem iC (ν:Measure (o p))
    (τ:o p≃ᵐ o p) (hz:MeasurePreserving τ ν ν)
    (g g':a0 p) (U U':Set (a4 p)) (I I':Set ℝ)
    (e: (a4 p×ℝ)≃ᵐ (a4 p×ℝ))
    (hh:MeasurableEmbedding (fun q:U×ˢ I=>ai p g q.val))
    (hr:MeasurableEmbedding (fun q:U'×ˢ I'=>ai p g' q.val))
    (ht:e⁻¹' (U'×ˢ I')=U×ˢ I)
    (hl:∀q∈U×ˢ I,τ (ai p g q)=ai p g' (e q)):
    (aG p ν g U I).map e=aG p ν g' U' I':=by
  let j: (U×ˢ I:Set (a4 p×ℝ))→_:=Subtype.val
  let j': (U'×ˢ I':Set (a4 p×ℝ))→_:=Subtype.val
  let f (z:U×ˢ I):=ai p g (j z)
  let f' (z:U'×ˢ I'):=ai p g' (j' z)
  ext A hA
  have hn:MeasurableSet (j⁻¹' (e⁻¹' A)):=measurable_subtype_coe (e.measurable hA)
  have hu:MeasurableSet (j'⁻¹' A):=measurable_subtype_coe hA
  change ((ν.comap f).map j).map e A=(ν.comap f').map j' A
  rw [Measure.map_apply e.measurable hA,Measure.map_apply measurable_subtype_coe (e.measurable hA),
    Measure.map_apply measurable_subtype_coe hA,
    Measure.comap_apply f hh.injective hh.measurableSet_image' ν hn,
    Measure.comap_apply f' hr.injective hr.measurableSet_image' ν hu]
  have hv:f' '' (j'⁻¹' A)=τ '' (f '' (j⁻¹' (e⁻¹' A))):=by
    ext x
    constructor
    · rintro ⟨q,hq,rfl⟩
      have h0:e.symm (j' q)∈U×ˢ I:=by
        rw [←ht]
        simpa only [mem_preimage,e.apply_symm_apply] using q.property
      let a:U×ˢ I:=⟨e.symm (j' q),h0⟩
      have ha:a∈j⁻¹' (e⁻¹' A):=by
        change e (e.symm (j' q))∈A
        rwa [e.apply_symm_apply]
      refine ⟨f a,⟨a,ha,rfl⟩,?_⟩
      change τ (ai p g (e.symm (j' q)))=ai p g' (j' q)
      rw [hl _ h0,e.apply_symm_apply]
    · rintro ⟨_,⟨q,hq,rfl⟩,rfl⟩
      have h0:e (j q)∈U'×ˢ I':=by
        change j q∈e⁻¹' (U'×ˢ I')
        rw [ht]
        exact q.property
      let a:U'×ˢ I':=⟨e (j q),h0⟩
      refine ⟨a,hq,?_⟩
      exact (hl (j q) q.property).symm
  rw [hv,τ.image_eq_preimage_symm]
  exact ((MeasurePreserving.symm τ hz).measure_preimage (hh.measurableSet_image' hn).nullMeasurableSet).symm
end a1
end
section
namespace a1
open af a9
open Filter Function Matrix MeasureTheory Set Topology
open Matrix.SpecialLinearGroup
open scoped Matrix MatrixGroups ENNReal
variable (p:ℕ) [Fact p.Prime]
noncomputable def br (a:ℝ) (ha:a≠0)
    (b:SL(2,ℚ_[p])):a4 p≃ₜ a4 p:=
  ((Homeomorph.mulLeft₀ ((a^2)⁻¹) (inv_ne_zero (pow_ne_zero _ ha))).prodCongr
    (Homeomorph.refl {d:ℝ//d≠0})).prodCongr
    ((Homeomorph.mulLeft b).trans (Homeomorph.mulRight b⁻¹))
private theorem k8 (a:ℝ) (ha:a≠0) (z:b3) (t:ℝ):
    diag2 a ha*bn z t=
      bn ((a^2)⁻¹*z.1,z.2) (a^2*t)*diag2 a ha:=by
  apply Subtype.ext
  rw [coe_mul,coe_mul,diag2_coe']
  change !![a,0;0,a⁻¹]* !![z.2.val⁻¹+t*z.1,t*z.2.val;z.1,z.2.val]=
    !![z.2.val⁻¹+(a^2*t)*((a^2)⁻¹*z.1),(a^2*t)*z.2.val;(a^2)⁻¹*z.1,z.2.val]* !![a,0;0,a⁻¹]
  ext i j
  fin_cases i<;>fin_cases j<;>simp [Matrix.mul_apply,Fin.sum_univ_two]<;>field_simp [ha]
theorem ch (a:ℝ) (ha:a≠0) (b:SL(2,ℚ_[p]))
    (g:a0 p) (z:a4 p) (t:ℝ):
    ((diag2 a ha,b):a0 p)•ai p g (z,t)=
      ai p (((diag2 a ha,b):a0 p)*g)
        (br p a ha b z,a^2*t):=by
  let h:a0 p:=(diag2 a ha,b)
  let q:=(br p a ha b z,a^2*t)
  have he:h*ag p (z,t)=ag p q*h:=by
    apply Prod.ext
    · exact k8 a ha z.1 t
    · change b*z.2=((b*z.2)*b⁻¹)*b
      rw [inv_mul_cancel_right]
  change QuotientGroup.mk (h* (ag p (z,t)*g))=
    QuotientGroup.mk (ag p q* (h*g))
  rw [←mul_assoc,he,mul_assoc]
variable [MeasurableSpace (o p)] [BorelSpace (o p)]
variable [MeasurableSpace (a4 p)] [BorelSpace (a4 p)]
theorem iQ (ν:Measure (o p)) [IsFiniteMeasure ν]
    (a:ℝ) (ha:a≠0) (b:SL(2,ℚ_[p]))
    (ht:MeasurePreserving (fun x:o p=> ((diag2 a ha,b):a0 p)•x) ν ν)
    (g:a0 p) (U U':Set (a4 p)) (I I':Set ℝ)
    (hn:IsOpenEmbedding (fun q:U×ˢ I=>ai p g q.val))
    (hh:IsOpenEmbedding (fun q:U'×ˢ I'=>
      ai p (((diag2 a ha,b):a0 p)*g) q.val))
    (hl: (Prod.map (br p a ha b) (fun s:ℝ=>a^2*s))⁻¹' (U'×ˢ I')=U×ˢ I):
    let μ:=aG p ν g U I
    let h0:=aG p ν (((diag2 a ha,b):a0 p)*g) U' I'
    ∀ᵐ z∂μ.map Prod.fst,∀t:ℝ,
      al h0 (br p a ha b z) (a^2*t)=
        (al μ z t).map (fun s:ℝ=>a^2*s):=by
  let h:a0 p:=(diag2 a ha,b)
  let F:=br p a ha b
  let e:=(F.prodCongr (Homeomorph.mulLeft₀ (a^2) (pow_ne_zero _ ha))).toMeasurableEquiv
  let τ:o p≃ᵐ o p:=(Homeomorph.smul h).toMeasurableEquiv
  let μ:=aG p ν g U I
  let h0:=aG p ν (h*g) U' I'
  have hr:μ.map e=h0:=iC p ν τ ht g (h*g) U U' I I' e
    hn.measurableEmbedding hh.measurableEmbedding hl (fun q _=>
      ch p a ha b g q.1 q.2)
  have he:=gj μ F.toMeasurableEquiv (a^2) 0
  filter_upwards [he] with z hz t
  have h':=hz t
  simp only [add_zero] at h'
  refine (bX hr.symm (F z) (a^2*t)).trans ?_
  exact h'
end a1
end
section
namespace a1
open af a9
open Filter Matrix MeasureTheory Set
open Matrix.SpecialLinearGroup
open scoped MatrixGroups ENNReal
end a1
end
section
namespace a1
open av af a9
open Filter Function Matrix MeasureTheory Set Topology
open Matrix.SpecialLinearGroup
open scoped MatrixGroups ENNReal
variable (p:ℕ) [Fact p.Prime]
def c3 (r:ℝ) (x:o p):Prop:=
  ∃ (g:a0 p) (U:Set (a4 p)) (I:Set ℝ)
    (z:a4 p) (t:ℝ),
    IsOpen U∧IsOpen I∧z∈U∧t∈I∧Ioo (t-r) (t+r)⊆I∧
      ai p g (z,t)=x∧
      IsOpenEmbedding (fun q:U×ˢ I=>ai p g q.val)
theorem e6 {K:Set (o p)} (hK:IsCompact K):
    ∃r:ℝ,0<r∧∀x∈K,c3 p r x:=by
  classical
  have hC (x:o p):∃ (g:a0 p) (U:Set (a4 p))
      (I:Set ℝ) (s:ℝ),0<s∧IsOpen U∧IsOpen I∧Ioo (-s) s⊆I∧
      x∈range (fun q:U×ˢ Ioo (-s/2) (s/2)=>ai p g q.val)∧
      IsOpenEmbedding (fun q:U×ˢ I=>ai p g q.val):=by
    obtain ⟨g,rfl⟩:=QuotientGroup.mk_surjective x
    obtain ⟨U,I,hU,hI,hA,hv,h0⟩:=iE p g
    obtain ⟨s,hs,hSub⟩:=Metric.mem_nhds_iff.mp (hI.mem_nhds hv)
    have hB:Ioo (-s) s⊆I:=by
      intro t ht
      apply hSub
      simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt,mem_Ioo] using ht
    exact ⟨g,U,I,s,hs,hU,hI,hB,ir p g U _ hA
      ⟨by linarith,by linarith⟩,h0⟩
  choose g U I s hs hU hI hl hn h0 using hC
  let V (x:o p):=range
    (fun q:U x×ˢ Ioo (-(s x)/2) (s x/2)=>ai p (g x) q.val)
  have hH (x:o p):IsOpen (V x):=by
    have hE:U x×ˢ Ioo (-(s x)/2) (s x/2)⊆U x×ˢ I x:=by
      intro q hq
      exact ⟨hq.1,hl x ⟨by linarith [hq.2.1,hs x],by linarith [hq.2.2,hs x]⟩⟩
    have hu:=(h0 x).comp (Topology.IsOpenEmbedding.inclusion hE
      (((hU x).prod isOpen_Ioo).preimage continuous_subtype_val))
    exact hu.isOpen_range
  obtain ⟨F,hF⟩:=hK.elim_finite_subcover V hH (fun x _=>mem_iUnion.mpr ⟨x,hn x⟩)
  have hh (F:Finset (o p)):∃r:ℝ,0<r∧∀y∈F,r≤ s y/2:=by
    induction F using Finset.induction_on with
    | empty=>exact ⟨1,zero_lt_one,by simp⟩
    | @insert y F hy ih=>
      obtain ⟨r,hr,hbound⟩:=ih
      refine ⟨min r (s y/2),lt_min hr (by linarith [hs y]),fun z hz=> ?_⟩
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hbound z hz)
  obtain ⟨r,hr,hh⟩:=hh F
  refine ⟨r,hr,fun x hx=> ?_⟩
  obtain ⟨y,hy,hJ⟩:=mem_iUnion₂.mp (hF hx)
  obtain ⟨q,hq⟩:=hJ
  have hM:=hh y hy
  refine ⟨g y,U y,I y,q.val.1,q.val.2,hU y,hI y,q.property.1,?_,?_,hq,h0 y⟩
  · exact hl y ⟨by linarith [q.property.2.1,hs y],by linarith [q.property.2.2,hs y]⟩
  · intro t ht
    exact hl y ⟨by linarith [q.property.2.1,ht.1],by linarith [q.property.2.2,ht.2]⟩
theorem c3.diagonal {r:ℝ} {x:o p}
    (h0:c3 p r x) (a:ℝ) (ha:a≠0):
    c3 p (a^2*r) (((diag2 a ha,1):a0 p)•x):=by
  obtain ⟨g,U,I,z,t,hU,hI,hz,ht,h0,hx,hn⟩:=h0
  let h:a0 p:=(diag2 a ha,1)
  let F:=br p a ha 1
  let L:=Homeomorph.mulLeft₀ (a^2) (pow_ne_zero _ ha)
  let E:=F.prodCongr L
  let U':=F '' U
  let I':=L '' I
  have he:E '' (U×ˢ I)=U'×ˢ I':=prodMap_image_prod _ _ _ _
  let e: (U×ˢ I:Set (a4 p×ℝ))≃ₜ
      (U'×ˢ I':Set (a4 p×ℝ)):=(E.image _).trans (Homeomorph.setCongr he)
  have hl:IsOpenEmbedding (fun q:U'×ˢ I'=>ai p (h*g) q.val):=by
    let f: (U'×ˢ I':Set (a4 p×ℝ))→_:=
      fun q=>h•ai p g (e.symm q).val
    have hf:IsOpenEmbedding f:=(Homeomorph.smul h).isOpenEmbedding.comp
      (hn.comp e.symm.isOpenEmbedding)
    have heq:f=fun q=>ai p (h*g) q.val:=by
      funext q
      have heq:E (e.symm q).val=q.val:=by
        have hr:=congrArg Subtype.val (e.apply_symm_apply q)
        exact hr
      change h•ai p g (e.symm q).val=_
      rw [←heq]
      exact ch p a ha 1 g _ _
    rwa [heq] at hf
  have hh:0<a^2:=sq_pos_of_ne_zero ha
  refine ⟨h*g,U',I',F z,a^2*t,F.isOpenMap _ hU,L.isOpenMap _ hI,
    ⟨z,hz,rfl⟩,⟨t,ht,rfl⟩,?_,?_,hl⟩
  · intro u hu
    refine ⟨u/a^2,h0 ⟨?_,?_⟩,?_⟩
    · apply (lt_div_iff₀ hh).mpr
      linarith [hu.1]
    · apply (div_lt_iff₀ hh).mpr
      linarith [hu.2]
    · change a^2*(u/a^2)=u
      field_simp
  · rw [←hx]
    exact (ch p a ha 1 g z t).symm
theorem gz
    [MeasurableSpace (o p)] [BorelSpace (o p)]
    (ν:ProbabilityMeasure (o p)) (h0:aJ p ν)
    {K:Set (o p)} (hK:IsCompact K) (hC: (ν:Measure (o p)) K=1):
    ∀ᵐ x∂(ν:Measure (o p)),∀R:ℝ,c3 p R x:=by
  let :T2Space (o p):=sliceQuotient_t2SpaceHH2 p
  let μ:Measure (o p):=ν
  obtain ⟨r,hr,hh⟩:=e6 p hK
  have hv:∀ᵐ x∂μ,x∈K:=by
    apply mem_ae_iff.mpr
    change μ Kᶜ=0
    rw [measure_compl hK.isClosed.measurableSet (measure_ne_top μ _),measure_univ,hC,tsub_self]
  have hl (n:ℕ):MeasurePreserving (fun x:o p=>a2 p n•x) μ μ:=
    bf p ν h0 ⟨(Real.exp n)⁻¹,inv_pos.mpr (Real.exp_pos _)⟩
  have hA:=ae_all_iff.2 (fun n:ℕ=> (hl n).quasiMeasurePreserving.tendsto_ae.eventually hv)
  filter_upwards [hA] with x hx R
  obtain ⟨n,hn⟩:=exists_nat_gt (max 1 (R/r))
  have hF:R≤ (Real.exp n)^2*r:=by
    have hE: (n:ℝ)≤Real.exp n:=by linarith [Real.add_one_le_exp (n:ℝ)]
    have hN:1≤ (n:ℝ):=le_of_lt ((le_max_left _ _).trans_lt hn)
    have hR:R/r≤ (Real.exp n)^2:=
      (le_max_right _ _).trans (hn.le.trans (hE.trans (le_self_pow₀ (hN.trans hE) (by decide))))
    exact (div_le_iff₀ hr).mp hR
  have hW:=(hh _ (hx n)).diagonal p (Real.exp n) (Real.exp_ne_zero _)
  have hId: ((diag2 (Real.exp n) (Real.exp_ne_zero _),1):a0 p)*a2 p n=1:=by
    apply Prod.ext
    · exact diag2_mul_inv (Real.exp n) (Real.exp_ne_zero _)
    · exact one_mul _
  rw [←mul_smul,hId,one_smul] at hW
  obtain ⟨g,U,I,z,t,hU,hI,hz,ht,hw,hx,hB⟩:=hW
  refine ⟨g,U,I,z,t,hU,hI,hz,ht,?_,hx,hB⟩
  intro u hu
  exact hw ⟨by linarith [hu.1],by linarith [hu.2]⟩
end a1
end
section
namespace a1
open Filter Function MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal
variable {X Q:Type*} [MeasurableSpace X] [MeasurableSpace Q]
noncomputable def b1 (ν:Measure X) (D:Set Q) (f:D→X):Measure Q:=
  (ν.comap f).map Subtype.val
instance (ν:Measure X) [IsFiniteMeasure ν] (D:Set Q) (f:D→X):
    IsFiniteMeasure (b1 ν D f):=by
  unfold b1
  infer_instance
theorem cw (ν:Measure X) {D:Set Q} {f:D→X}
    (hf:MeasurableEmbedding f) {A:Set Q} (hA:MeasurableSet A):
    b1 ν D f A=ν (f '' (Subtype.val⁻¹' A)):=by
  unfold b1
  rw [Measure.map_apply measurable_subtype_coe hA,
    Measure.comap_apply f hf.injective hf.measurableSet_image' ν (measurable_subtype_coe hA)]
theorem iO (ν:Measure X) {D:Set Q} {f:D→X}
    (hD:MeasurableSet D):∀ᵐ q∂(b1 ν D f),q∈D:=by
  apply mem_ae_iff.mpr
  change b1 ν D f Dᶜ=0
  unfold b1
  rw [Measure.map_apply measurable_subtype_coe hD.compl]
  have he: (Subtype.val:D→Q)⁻¹' Dᶜ= ∅ :=by
    ext x
    exact iff_of_false (fun hx=>hx x.property) (by simp)
  rw [he,measure_empty]
theorem gZ {Q':Type*} [MeasurableSpace Q']
    (ν:Measure X) {D A:Set Q} {f:D→X} (hf:MeasurableEmbedding f)
    (hA:MeasurableSet A) (j:Q'→Q) (hj:MeasurableEmbedding j) (h0:A⊆range j)
    (hh:MeasurableEmbedding (fun q: (j⁻¹' (A∩D):Set Q')=>f ⟨j q.val,q.property.2⟩)):
    (b1 ν D f).restrict A=
      (b1 ν (j⁻¹' (A∩D)) (fun q=>f ⟨j q.val,q.property.2⟩)).map j:=by
  ext S hS
  rw [Measure.restrict_apply hS,cw ν hf (hS.inter hA),
    Measure.map_apply hj.measurable hS,cw ν hh (hj.measurable hS)]
  congr 1
  ext x
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨z,hz⟩:=h0 hq.2
    have hl:z∈j⁻¹' (A∩D):=by change j z∈A∩D;rw [hz];exact ⟨hq.2,q.property⟩
    refine ⟨⟨z,hl⟩,?_,?_⟩
    · change j z∈S
      rw [hz]
      exact hq.1
    · exact congrArg f (Subtype.ext hz)
  · rintro ⟨q,hq,rfl⟩
    exact ⟨⟨j q.val,q.property.2⟩,⟨hq,q.property.1⟩,rfl⟩
theorem gY {Q':Type*} [MeasurableSpace Q']
    (ν:Measure X) {D:Set Q} {D':Set Q'}
    {f:D→X} {f':D'→X} (hf:MeasurableEmbedding f) (hf':MeasurableEmbedding f')
    (e:Q≃ᵐ Q') (hD:e⁻¹' D'=D)
    (h0:∀ (x:D) (y:D'),e x.val=y.val→f x=f' y):
    (b1 ν D f).map e=b1 ν D' f':=by
  ext S hS
  rw [Measure.map_apply e.measurable hS,cw ν hf (e.measurable hS),
    cw ν hf' hS]
  congr 1
  ext x
  constructor
  · rintro ⟨q,hq,rfl⟩
    have he:e q.val∈D':=by
      change q.val∈e⁻¹' D'
      rw [hD]
      exact q.property
    refine ⟨⟨e q.val,he⟩,hq,?_⟩
    exact (h0 q ⟨e q.val,he⟩ rfl).symm
  · rintro ⟨q,hq,rfl⟩
    have he:e.symm q.val∈D:=by
      rw [←hD]
      simpa only [mem_preimage,e.apply_symm_apply] using q.property
    have hh:e.symm q.val∈e⁻¹' S:=by
      simpa only [mem_preimage,e.apply_symm_apply] using hq
    refine ⟨⟨e.symm q.val,he⟩,hh,?_⟩
    exact h0 ⟨e.symm q.val,he⟩ q (e.apply_symm_apply q.val)
end a1
end
section
namespace a1
open af a9
open Filter Function Matrix Set Topology
open Matrix.SpecialLinearGroup
open scoped MatrixGroups
variable (p:ℕ) [Fact p.Prime]
private abbrev dh:={g:a0 p//g.1 1 1≠0}
private noncomputable def de (g:dh p):
    a4 p×ℝ:=
  let q:=ct.symm ⟨g.val.1,g.property⟩
  ((q.1,g.val.2),q.2)
private theorem iw:Continuous (de p):=by
  have h₁:Continuous (fun g:dh p=>
      ct.symm ⟨g.val.1,g.property⟩):=
    ct.symm.continuous.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk _)
  exact ((continuous_fst.comp h₁).prodMk (continuous_snd.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp h₁)
private theorem eN (g:dh p):
    ag p (de p g)=g.val:=by
  refine Prod.ext ?_ rfl
  exact congrArg Subtype.val (ct.apply_symm_apply ⟨g.val.1,g.property⟩)
private theorem eP (q:a4 p×ℝ):
    (ag p q).1 1 1=q.1.1.2.val:=rfl
private theorem eg (z:a4 p)
    (t s:ℝ):a5 p s*ag p (z,t)=ag p (z,t+s):=by
  apply Prod.ext
  · exact et z.1 t s
  · exact one_mul _
def aD (h:a0 p):Set (a4 p):=
  {z | (ag p (z,0)*h).1 1 1≠0}
theorem cz (h:a0 p):IsOpen (aD p h):=by
  have hC:Continuous (fun z:a4 p=>
      (ag p (z,0)*h).1 1 1):=by
    have h0:Continuous (fun z:a4 p=>ag p (z,0)*h):=
      ((bY p).continuous.comp
        (continuous_id.prodMk continuous_const)).mul continuous_const
    exact (_root_.continuous_apply 1).comp
      (Matrix.SpecialLinearGroup.continuous_apply _ (continuous_fst.comp h0) 1)
  exact isOpen_compl_singleton.preimage hC
private noncomputable def b4 (h:a0 p) (z:aD p h):
    a4 p×ℝ:=
  de p ⟨ag p (z.val,0)*h,z.property⟩
private theorem f5 (h:a0 p) (z:aD p h) (t:ℝ):
    ag p (z.val,t)*h=
      ag p ((b4 p h z).1,t+ (b4 p h z).2):=by
  have hh:ag p (b4 p h z)=
      ag p (z.val,0)*h:=eN p _
  have h0:ag p (z.val,t)=a5 p t*ag p (z.val,0):=by
    rw [eg,zero_add]
  rw [h0,mul_assoc,←hh,eg,add_comm]
private theorem f8 (h:a0 p) (z:aD p h):
    ag p ((b4 p h z).1,0)*h⁻¹=
      ag p (z.val,-(b4 p h z).2):=by
  have he:=f5 p h z (-(b4 p h z).2)
  rw [neg_add_cancel] at he
  calc
    _=(ag p (z.val,-(b4 p h z).2)*h)*h⁻¹:=by rw [he]
    _=_:=mul_inv_cancel_right _ _
private theorem jB (h:a0 p) (z:aD p h):
    (b4 p h z).1∈aD p h⁻¹:=by
  change (ag p ((b4 p h z).1,0)*h⁻¹).1 1 1≠0
  rw [f8,eP]
  exact z.val.1.2.property
noncomputable def bG (h:a0 p) (z:aD p h):ℝ:=
  (b4 p h z).2
noncomputable def bt (h:a0 p) (z:aD p h):
    aD p h⁻¹:=
  ⟨(b4 p h z).1,jB p h z⟩
private theorem er (h:a0 p) (z:aD p h):
    (bt p h⁻¹ (bt p h z)).val=z.val:=by
  let w:=bt p h z
  have he: (b4 p h⁻¹ w)=(z.val,-bG p h z):=by
    apply (show Injective (ag p) from bY p |>.injective)
    rw [show ag p (b4 p h⁻¹ w)=
      ag p (w.val,0)*h⁻¹ from eN p _]
    exact f8 p h z
  exact congrArg Prod.fst he
private theorem i3 (h k:a0 p) (hk:h⁻¹=k)
    (z:aD p h):
    (bt p k ⟨(bt p h z).val,
      hk▸ (bt p h z).property⟩).val=z.val:=by
  subst k
  exact er p h z
private theorem d3 (h:a0 p):Continuous (b4 p h):=by
  have hC:Continuous (fun z:aD p h=>ag p (z.val,0)*h):=
    ((bY p).continuous.comp
      (continuous_subtype_val.prodMk continuous_const)).mul continuous_const
  exact (iw p).comp (hC.subtype_mk _)
private noncomputable def eJ (h:a0 p)
    (z:aD p h⁻¹):aD p h:=by
  let w:=bt p h⁻¹ z
  have h0:aD p (h⁻¹)⁻¹=aD p h:=
    congrArg (aD p) (inv_inv h)
  exact ⟨w.val,h0▸w.property⟩
private theorem iv (h:a0 p):
    Continuous (bt p h):=
  (continuous_fst.comp (d3 p h)).subtype_mk _
private theorem i0 (h:a0 p):
    Continuous (eJ p h):=
  (continuous_fst.comp (d3 p h⁻¹)).subtype_mk _
noncomputable def cv (h:a0 p):
    aD p h≃ₜ aD p h⁻¹:=by
  refine ⟨⟨bt p h,eJ p h,?_,?_⟩,
    iv p h,i0 p h⟩
  · intro z
    exact Subtype.ext (er p h z)
  · intro z
    exact Subtype.ext (i3 p h⁻¹ h (inv_inv h) z)
theorem d1 (h:a0 p):Continuous (bG p h):=
  continuous_snd.comp (d3 p h)
theorem dZ (h:a0 p) (z:aD p h) (t:ℝ):
    ag p (z.val,t)*h=ag p
      ((cv p h z).val,t+bG p h z):=
  f5 p h z t
noncomputable def cX (h:a0 p):
    (aD p h×ℝ)≃ₜ (aD p h⁻¹×ℝ):=by
  let E:=cv p h
  let b:=bG p h
  refine ⟨{ toFun:=fun q=> (E q.1,q.2+b q.1)
            invFun:=fun q=> (E.symm q.1,q.2-b (E.symm q.1))
            left_inv:= ?_,right_inv:= ?_},?_,?_⟩
  · intro q
    simp only [E.symm_apply_apply,add_sub_cancel_right]
  · intro q
    simp only [E.apply_symm_apply,sub_add_cancel]
  · exact (E.continuous.comp continuous_fst).prodMk
      (continuous_snd.add ((d1 p h).comp continuous_fst))
  · exact (E.symm.continuous.comp continuous_fst).prodMk
      (continuous_snd.sub ((d1 p h).comp
        (E.symm.continuous.comp continuous_fst)))
theorem e4 (g₁ g₂:a0 p) (δ: (diagonal p).range)
    (q:aD p (g₁*δ.val*g₂⁻¹)×ℝ):
    let q':=cX p (g₁*δ.val*g₂⁻¹) q
    ai p g₁ (q.1.val,q.2)=
      ai p g₂ (q'.1.val,q'.2):=by
  let h:=g₁*δ.val*g₂⁻¹
  let q':=cX p h q
  have hq:ag p (q.1.val,q.2)*h=
      ag p (q'.1.val,q'.2):=dZ p h q.1 q.2
  change QuotientGroup.mk (ag p (q.1.val,q.2)*g₁)=
    QuotientGroup.mk (ag p (q'.1.val,q'.2)*g₂)
  apply QuotientGroup.eq.mpr
  have he: (ag p (q.1.val,q.2)*g₁)*δ.val=
      ag p (q'.1.val,q'.2)*g₂:=by
    rw [←hq,show h=g₁*δ.val*g₂⁻¹ from rfl]
    simp only [←mul_assoc,inv_mul_cancel_right]
  rw [←he,inv_mul_cancel_left]
  exact δ.property
private theorem ho (h:a0 p)
    (z:a4 p) (t:ℝ):
    (ag p (z,t)*h).1 1 1=(ag p (z,0)*h).1 1 1:=by
  change (bn z.1 t*h.1) 1 1=(bn z.1 0*h.1) 1 1
  rw [coe_mul,coe_mul]
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  rfl
theorem fL (g₁ g₂:a0 p)
    (h0 hh:a4 p×ℝ)
    (hn:ai p g₁ h0=ai p g₂ hh):
    ∃ (δ: (diagonal p).range)
      (z:aD p (g₁*δ.val*g₂⁻¹)),
      z.val=h0.1∧
        ((cv p (g₁*δ.val*g₂⁻¹) z).val,
          h0.2+bG p (g₁*δ.val*g₂⁻¹) z)=hh:=by
  change QuotientGroup.mk (ag p h0*g₁)=
    QuotientGroup.mk (ag p hh*g₂) at hn
  have hr:=QuotientGroup.eq.mp hn
  let δ: (diagonal p).range:=
    ⟨(ag p h0*g₁)⁻¹*(ag p hh*g₂),hr⟩
  let h:=g₁*δ.val*g₂⁻¹
  have hl:ag p h0*h=ag p hh:=by
    change ag p h0*(g₁*δ.val*g₂⁻¹)=_
    rw [←mul_assoc,←mul_assoc,show (ag p h0*g₁)*δ.val=
      ag p hh*g₂ from mul_inv_cancel_left _ _,mul_inv_cancel_right]
  have hz:h0.1∈aD p h:=by
    change (ag p (h0.1,0)*h).1 1 1≠0
    rw [←ho p h h0.1 h0.2]
    change (ag p h0*h).1 1 1≠0
    rw [hl,eP]
    exact hh.1.1.2.property
  let z:aD p h:=⟨h0.1,hz⟩
  refine ⟨δ,z,rfl,(bY p).injective ?_⟩
  rw [←dZ p h z]
  exact hl
end a1
end
section
namespace a1
open Filter Function MeasureTheory MeasureTheory.Measure ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
variable {Z:Type*} [MeasurableSpace Z]
private noncomputable def fw (κ:Kernel Z ℝ) [IsMarkovKernel κ]
    (f:Z×ℝ→ℝ) (hf:Measurable f):Kernel Z ℝ:=
  ⟨fun z=> (κ z).map (fun s=>f (z,s)),
    Measure.measurable_of_measurable_coe _ fun S hS=>by
      have he (z:Z): ((κ z).map (fun s=>f (z,s))) S=κ z (Prod.mk z⁻¹' (f⁻¹' S)):=
        Measure.map_apply (hf.comp measurable_prodMk_left) hS
      simp_rw [he]
      exact Kernel.measurable_kernel_prodMk_left (hf hS)⟩
private instance (κ:Kernel Z ℝ) [IsMarkovKernel κ] (f:Z×ℝ→ℝ) (hf:Measurable f):
    IsMarkovKernel (fw κ f hf):=
  ⟨fun _=>Measure.isProbabilityMeasure_map (hf.comp measurable_prodMk_left).aemeasurable⟩
theorem j2 (ν:Measure (Z×ℝ)) [IsFiniteMeasure ν]
    (f:Z×ℝ→ℝ) (hf:Measurable f):
    ∀ᵐ z∂ν.map Prod.fst,
      au (ν.map (fun q=> (q.1,f q))) z=
        (au ν z).map (fun s=>f (z,s)):=by
  let F (q:Z×ℝ):=(q.1,f q)
  have hF:Measurable F:=measurable_fst.prodMk hf
  let ρ:=ν.map Prod.fst
  let h0:=ν.map F
  let κ:=au ν
  let η:=fw κ f hf
  have hh:h0.map Prod.fst=ρ:=by
    change (ν.map F).map Prod.fst=_
    rw [Measure.map_map measurable_fst hF]
    rfl
  have hComp:ρ⊗ₘ η=h0:=by
    change ρ⊗ₘ η=ν.map F
    rw [←bq ν]
    ext A hA
    rw [Measure.compProd_apply hA,Measure.map_apply hF hA,Measure.compProd_apply (hF hA)]
    apply lintegral_congr_ae
    exact Eventually.of_forall fun z=>by
      change ((κ z).map (fun s=>f (z,s))) (Prod.mk z⁻¹' A)=κ z (Prod.mk z⁻¹' (F⁻¹' A))
      exact Measure.map_apply (show Measurable (fun s:ℝ=>f (z,s)) from hf.comp measurable_prodMk_left)
        (measurable_prodMk_left hA)
  have hl:ρ⊗ₘ au h0=ρ⊗ₘ η:=by
    rw [hComp,←hh]
    exact bq h0
  exact Kernel.ae_eq_of_compProd_eq hl
theorem fY (ν:Measure (Z×ℝ)) [IsFiniteMeasure ν]
    (a:ℝ) (b:Z→ℝ) (hb:Measurable b):
    ∀ᵐ z∂ν.map Prod.fst,∀t:ℝ,
      al (ν.map (fun q=> (q.1,a*q.2+b q.1))) z (a*t+b z)=
        (al ν z t).map (fun s=>a*s):=by
  let f (q:Z×ℝ):=a*q.2+b q.1
  have hf:Measurable f:=(measurable_snd.const_mul a).add (hb.comp measurable_fst)
  filter_upwards [j2 ν f hf] with z hz t
  have h0:Measurable (fun s:ℝ=>f (z,s)):=hf.comp measurable_prodMk_left
  have hC:Measurable (fun s:ℝ=>s-(a*t+b z)):=measurable_id.sub_const _
  have ht:Measurable (fun s:ℝ=>s-t):=measurable_id.sub_const t
  have ha:Measurable (fun s:ℝ=>a*s):=measurable_id.const_mul a
  unfold al
  rw [hz,Measure.map_map hC h0,Measure.map_map ha ht]
  congr 1
  funext s
  simp only [f,comp_apply]
  ring
theorem cS {W:Type*} [MeasurableSpace W]
    (ν:Measure (Z×ℝ)) [IsFiniteMeasure ν] (e:Z→W) (he:MeasurableEmbedding e):
    ∀ᵐ z∂ν.map Prod.fst,∀t:ℝ,
      al (ν.map (Prod.map e id)) (e z) t=
        al ν z t:=by
  filter_upwards [dX ν e he] with z hz t
  unfold al
  rw [hz]
theorem gp {W:Type*} [MeasurableSpace W]
    (ν:Measure (Z×ℝ)) [IsFiniteMeasure ν] (e:Z≃ᵐ W) (b:Z→ℝ) (hb:Measurable b):
    ∀ᵐ z∂ν.map Prod.fst,∀t:ℝ,
      al (ν.map (fun q=> (e q.1,q.2+b q.1))) (e z) (t+b z)=
        al ν z t:=by
  let F (q:Z×ℝ):=(q.1,q.2+b q.1)
  have hF:Measurable F:=measurable_fst.prodMk (measurable_snd.add (hb.comp measurable_fst))
  let h0:=ν.map F
  have hl:h0.map Prod.fst=ν.map Prod.fst:=by
    change (ν.map F).map Prod.fst=_
    rw [Measure.map_map measurable_fst hF]
    rfl
  have hn:h0.map (Prod.map e id)=ν.map (fun q=> (e q.1,q.2+b q.1)):=by
    change (ν.map F).map (Prod.map e id)=_
    rw [Measure.map_map (e.measurable.prodMap measurable_id) hF]
    rfl
  have he:=cS h0 e e.measurableEmbedding
  rw [hl] at he
  have hE:=fY ν 1 b hb
  simp only [one_mul] at hE
  filter_upwards [he,hE] with z hz hr t
  have hh:=hr t
  change al h0 z (t+b z)=
    (al ν z t).map id at hh
  rw [Measure.map_id] at hh
  exact (bX hn.symm (e z) (t+b z)).trans
    ((hz (t+b z)).trans hh)
end a1
end
section
namespace a1
open Filter Function MeasureTheory MeasureTheory.Measure ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
variable {Z:Type*} [MeasurableSpace Z]
private noncomputable def c7 (κ:Kernel Z ℝ) [IsFiniteKernel κ]
    {A:Set (Z×ℝ)} (hA:MeasurableSet A):Kernel Z ℝ:=
  ⟨fun z=> (κ z).restrict (Prod.mk z⁻¹' A),
    Measure.measurable_of_measurable_coe _ fun S hS=>by
      simp_rw [Measure.restrict_apply hS]
      exact Kernel.measurable_kernel_prodMk_left (κ:=κ) ((measurable_snd hS).inter hA)⟩
private instance (κ:Kernel Z ℝ) [IsFiniteKernel κ] {A:Set (Z×ℝ)} (hA:MeasurableSet A):
    IsFiniteKernel (c7 κ hA):=
  ⟨⟨κ.bound,κ.bound_lt_top,fun z=>
    ((Measure.restrict_le_self (μ:=κ z)) univ).trans (Kernel.measure_le_bound _ _ _)⟩⟩
private theorem kh (ρ:Measure Z) [IsFiniteMeasure ρ]
    (κ:Kernel Z ℝ) [IsFiniteKernel κ] {A:Set (Z×ℝ)} (hA:MeasurableSet A):
    (ρ⊗ₘ κ).restrict A=ρ⊗ₘ c7 κ hA:=by
  ext B hB
  rw [Measure.restrict_apply hB,Measure.compProd_apply (hB.inter hA),Measure.compProd_apply hB]
  apply lintegral_congr_ae
  exact Eventually.of_forall fun z=>by
    change κ z (Prod.mk z⁻¹' (B∩A))=((κ z).restrict (Prod.mk z⁻¹' A)) (Prod.mk z⁻¹' B)
    rw [Measure.restrict_apply (measurable_prodMk_left hB),preimage_inter]
theorem il (ν:Measure (Z×ℝ)) [IsFiniteMeasure ν]
    {A:Set (Z×ℝ)} (hA:MeasurableSet A):
    ∀ᵐ z∂ν.map Prod.fst,
      au ν z (Prod.mk z⁻¹' A)•au (ν.restrict A) z=
        (au ν z).restrict (Prod.mk z⁻¹' A):=by
  let hh:=ν.restrict A
  let ρ:=ν.map Prod.fst
  let κ:=au ν
  let h0:=au hh
  let w (z:Z):=κ z (Prod.mk z⁻¹' A)
  have hw:Measurable w:=Kernel.measurable_kernel_prodMk_left hA
  have hl:hh=ρ⊗ₘ c7 κ hA:=by
    change ν.restrict A=_
    nth_rw 1 [←bq ν]
    exact kh ρ κ hA
  have hn:hh.map Prod.fst=ρ.withDensity w:=by
    ext B hB
    rw [Measure.map_apply measurable_fst hB,withDensity_apply _ hB,hl]
    have he: (Prod.fst:Z×ℝ→Z)⁻¹' B=B×ˢ univ:=by ext q;simp
    rw [he,Measure.compProd_apply_prod hB MeasurableSet.univ]
    apply lintegral_congr_ae
    exact Eventually.of_forall fun z=>by
      change ((κ z).restrict (Prod.mk z⁻¹' A)) univ=κ z (Prod.mk z⁻¹' A)
      rw [Measure.restrict_apply_univ]
  let η:=h0.withDensity (fun z (_:ℝ)=>w z)
  have hr:Measurable (Function.uncurry (fun z (_:ℝ)=>w z)):=hw.comp measurable_fst
  have hη (z:Z):η z=w z•h0 z:=by
    change (h0.withDensity (fun z (_:ℝ)=>w z)) z=_
    rw [Kernel.withDensity_apply _ hr,withDensity_const]
  let :IsFiniteKernel η:=Kernel.isFiniteKernel_withDensity_of_bounded h0 ENNReal.one_ne_top
    (fun z _=>prob_le_one (μ:=κ z))
  have hC: (ρ.withDensity w)⊗ₘ h0=ρ⊗ₘ η:=by
    ext B hB
    rw [Measure.compProd_apply hB,Measure.compProd_apply hB,
      lintegral_withDensity_eq_lintegral_mul ρ hw (Kernel.measurable_kernel_prodMk_left hB)]
    apply lintegral_congr_ae
    exact Eventually.of_forall fun z=>by
      change w z*h0 z (Prod.mk z⁻¹' B)=η z (Prod.mk z⁻¹' B)
      rw [hη,Measure.smul_apply,smul_eq_mul]
  have ht:ρ⊗ₘ η=ρ⊗ₘ c7 κ hA:=calc
    ρ⊗ₘ η=(ρ.withDensity w)⊗ₘ h0:=hC.symm
    _=hh.map Prod.fst⊗ₘ h0:=by rw [hn]
    _=hh:=bq hh
    _=ρ⊗ₘ c7 κ hA:=hl
  filter_upwards [Kernel.ae_eq_of_compProd_eq ht] with z hz
  change w z•h0 z=c7 κ hA z
  rw [←hη,hz]
theorem dP (ν:Measure (Z×ℝ)) [IsFiniteMeasure ν]
    {A:Set (Z×ℝ)} (hA:MeasurableSet A):
    ∀ᵐ z∂ν.map Prod.fst,∀t:ℝ,
      au ν z (Prod.mk z⁻¹' A)•al (ν.restrict A) z t=
        (al ν z t).restrict
          ((fun r:ℝ=>r+t)⁻¹' (Prod.mk z⁻¹' A)):=by
  filter_upwards [il ν hA] with z hz t
  let e:ℝ≃ᵐ ℝ:=(Homeomorph.subRight t).toMeasurableEquiv
  let T:=Prod.mk z⁻¹' A
  let c:=au ν z T
  have he:e⁻¹' ((fun r:ℝ=>r+t)⁻¹' T)=T:=by
    ext s
    change s-t+t∈T↔s∈T
    rw [sub_add_cancel]
  change c• ((au (ν.restrict A) z).map e)=
    ((au ν z).map e).restrict ((fun r:ℝ=>r+t)⁻¹' T)
  rw [←Measure.map_smul,e.restrict_map,he]
  exact congrArg (Measure.map e) hz
end a1
end
section
namespace a1
open Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory Set
open scoped ENNReal Topology ProbabilityTheory
variable {Z:Type*} [MeasurableSpace Z]
private theorem h7 (ν:Measure (Z×ℝ)) [IsFiniteMeasure ν]
    {I:Set ℝ} (hI:IsOpen I):
    ∀ᵐ q∂ν,q.2∈I→0<au ν q.1 I:=by
  let κ:=au ν
  have h:∀ᵐ q∂((ν.map Prod.fst)⊗ₘ au ν),
      q.2∈I→0<au ν q.1 I:=by
    apply Measure.ae_compProd_of_ae_ae
    · have hM:Measurable (fun q:Z×ℝ=>κ q.1 I):=
        (κ.measurable_coe hI.measurableSet).comp measurable_fst
      have he: {q:Z×ℝ | (q.2∈I→0<κ q.1 I)}=
          (Prod.snd⁻¹' I)ᶜ∪ {q:Z×ℝ | 0<κ q.1 I}:=by
        ext q
        simp [imp_iff_not_or]
      rw [he]
      exact (measurable_snd hI.measurableSet).compl.union (measurableSet_lt measurable_const hM)
    · apply Eventually.of_forall
      intro z
      filter_upwards [support_mem_ae (μ:=κ z)] with t ht h0
      exact (mem_support_iff_forall t).mp ht I (hI.mem_nhds h0)
  simpa only [bq ν] using h
theorem ee (ν:Measure (Z×ℝ)) [IsFiniteMeasure ν]:
    ∀ᵐ q∂ν,q.2∈ (au ν q.1).support:=by
  have hn:=ae_all_iff.2 (fun (l:ℚ)=>ae_all_iff.2 (fun (r:ℚ)=>
    h7 ν (I:=Ioo (l:ℝ) (r:ℝ)) isOpen_Ioo))
  filter_upwards [hn] with q hq
  apply (mem_support_iff_forall q.2).mpr
  intro U hU
  obtain ⟨ε,hε,hSub⟩:=Metric.mem_nhds_iff.mp hU
  obtain ⟨l,hr,hh⟩:=exists_rat_btwn (show q.2-ε<q.2 by linarith)
  obtain ⟨r,hl,hu⟩:=exists_rat_btwn (show q.2<q.2+ε by linarith)
  have h0:Ioo (l:ℝ) (r:ℝ)⊆Metric.ball q.2 ε:=by
    intro t ht
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  exact (hq l r ⟨hh,hl⟩).trans_le (measure_mono (h0.trans hSub))
theorem fR (ν:Measure (Z×ℝ)) [IsFiniteMeasure ν]:
    ∀ᵐ q∂ν,0∈ (al ν q.1 q.2).support:=by
  filter_upwards [ee ν] with q hq
  apply (mem_support_iff_forall (0:ℝ)).mpr
  intro U hU
  obtain ⟨V,hn,hV,hl⟩:=mem_nhds_iff.mp hU
  let f (s:ℝ):=s-q.2
  have hf:Continuous f:=continuous_id.sub continuous_const
  have hh:f⁻¹' V∈𝓝 q.2:=
    (hV.preimage hf).mem_nhds (show f q.2∈V by simpa [f] using hl)
  have hPos:=(mem_support_iff_forall q.2).mp hq (f⁻¹' V) hh
  have h0:al ν q.1 q.2 V=au ν q.1 (f⁻¹' V):=
    Measure.map_apply hf.measurable hV.measurableSet
  rw [←h0] at hPos
  exact hPos.trans_le (measure_mono hn)
theorem ef [TopologicalSpace Z] [BorelSpace Z]
    (ν:Measure (Z×ℝ)) [IsFiniteMeasure ν] {A:Set (Z×ℝ)} (hA:IsOpen A):
    ∀ᵐ q∂ν.restrict A,0<au ν q.1 (Prod.mk q.1⁻¹' A):=by
  filter_upwards [ae_restrict_of_ae (ee ν),ae_restrict_mem hA.measurableSet]
    with q hs hq
  have h0:IsOpen (Prod.mk q.1⁻¹' A):=hA.preimage (continuous_const.prodMk continuous_id)
  exact (mem_support_iff_forall q.2).mp hs _ (h0.mem_nhds hq)
end a1
end
section
namespace a1
open af a9
open Filter Function MeasureTheory MeasureTheory.Measure Set Topology
open scoped ENNReal
variable (p:ℕ) [Fact p.Prime]
structure ab where
  center:a0 p
  transverse:Set (a4 p)
  longitudinal:Set ℝ
  transverse_open:IsOpen transverse
  longitudinal_open:IsOpen longitudinal
  isOpenEmbedding:IsOpenEmbedding (fun q:transverse×ˢ longitudinal=>
    ai p center q.val)
abbrev ab.domain (B:ab p):
    Set (a4 p×ℝ):=B.transverse×ˢ B.longitudinal
noncomputable abbrev ab.ay (B:ab p):
    B.domain p→ o p:=fun q=>ai p B.center q.val
theorem ab.cP (B:ab p):IsOpen (B.domain p):=
  B.transverse_open.prod B.longitudinal_open
variable (B C:ab p) (δ: (diagonal p).range)
private noncomputable abbrev bA:a0 p:=B.center*δ.val*C.center⁻¹
private abbrev bd:=aD p (bA p B C δ)×ℝ
private abbrev cu:=aD p (bA p B C δ)⁻¹×ℝ
private noncomputable abbrev aO:bd p B C δ≃ₜ cu p B C δ:=
  cX p (bA p B C δ)
private def aW:bd p B C δ→a4 p×ℝ:=
  Prod.map Subtype.val id
private def aZ:cu p B C δ→a4 p×ℝ:=
  Prod.map Subtype.val id
private theorem bF:IsOpenEmbedding (aW p B C δ):=
  (cz p (bA p B C δ)).isOpenEmbedding_subtypeVal.prodMap
    ((Homeomorph.refl ℝ).isOpenEmbedding)
private theorem bE:IsOpenEmbedding (aZ p B C δ):=
  (cz p (bA p B C δ)⁻¹).isOpenEmbedding_subtypeVal.prodMap
    ((Homeomorph.refl ℝ).isOpenEmbedding)
private noncomputable def b0:Set (bd p B C δ):=
  (aW p B C δ)⁻¹' B.domain p∩
    ((aZ p B C δ)∘ (aO p B C δ))⁻¹' C.domain p
private noncomputable def bV:Set (cu p B C δ):=
  (aO p B C δ) '' b0 p B C δ
private theorem cr:IsOpen (b0 p B C δ):=
  ((B.cP p).preimage (bF p B C δ).continuous).inter
    ((C.cP p).preimage ((bE p B C δ).continuous.comp
      (aO p B C δ).continuous))
private theorem dg:IsOpen (bV p B C δ):=
  (aO p B C δ).isOpenMap _ (cr p B C δ)
private theorem cJ:MapsTo (aW p B C δ)
    (b0 p B C δ) (B.domain p):=fun _ h=>h.1
private theorem fa:MapsTo (aZ p B C δ)
    (bV p B C δ) (C.domain p):=by
  rintro _ ⟨q,hq,rfl⟩
  exact hq.2
variable [MeasurableSpace (o p)] [BorelSpace (o p)]
variable [MeasurableSpace (a4 p)] [BorelSpace (a4 p)]
private noncomputable def b6 (ν:Measure (o p)):Measure (bd p B C δ):=
  b1 ν (b0 p B C δ)
    (fun q=>ai p B.center (aW p B C δ q.val))
private noncomputable def bU (ν:Measure (o p)):Measure (cu p B C δ):=
  b1 ν (bV p B C δ)
    (fun q=>ai p C.center (aZ p B C δ q.val))
private instance (ν:Measure (o p)) [IsFiniteMeasure ν]:
    IsFiniteMeasure (b6 p B C δ ν):=by
  unfold b6
  infer_instance
private instance (ν:Measure (o p)) [IsFiniteMeasure ν]:
    IsFiniteMeasure (bU p B C δ ν):=by
  unfold bU
  infer_instance
private theorem dq:MeasurableEmbedding (fun q:b0 p B C δ=>
    ai p B.center (aW p B C δ q.val)):=
  (B.isOpenEmbedding.comp<| (bF p B C δ).restrict
    (cJ p B C δ) (cr p B C δ)).measurableEmbedding
private theorem kO:MeasurableEmbedding (fun q:bV p B C δ=>
    ai p C.center (aZ p B C δ q.val)):=
  (C.isOpenEmbedding.comp<| (bE p B C δ).restrict
    (fa p B C δ) (dg p B C δ)).measurableEmbedding
private theorem dv (ν:Measure (o p)):
    (b6 p B C δ ν).map (aO p B C δ)=bU p B C δ ν:=by
  apply gY ν (dq p B C δ) (kO p B C δ)
    (aO p B C δ).toMeasurableEquiv
  · exact (aO p B C δ).injective.preimage_image _
  · intro x y he
    change (aO p B C δ) x.val=y.val at he
    rw [←he]
    exact e4 p B.center C.center δ x.val
private theorem eo {Q:Type*} [TopologicalSpace Q] [MeasurableSpace Q]
    [BorelSpace Q] (ν:Measure (o p)) (B:ab p)
    (j:Q→a4 p×ℝ) (hj:IsOpenEmbedding j)
    {A:Set Q} (hA:IsOpen A) (hh:MapsTo j A (B.domain p)):
    let μ:=b1 ν A (fun q=>ai p B.center (j q.val))
    μ.map j=(aG p ν B.center B.transverse B.longitudinal).restrict (j '' A):=by
  let S:=j '' A
  let D:=B.domain p
  have hS:IsOpen S:=hj.isOpenMap _ hA
  have hn:S⊆D:=image_subset_iff.mpr hh
  have hSub:IsOpen (j⁻¹' (S∩D)):=(hS.inter (B.cP p)).preimage hj.continuous
  have hr:MeasurableEmbedding (fun q: (j⁻¹' (S∩D):Set Q)=>
      B.ay p ⟨j q.val,q.property.2⟩):=by
    have H:MapsTo j (j⁻¹' (S∩D)) D:=fun _ h=>h.2
    exact (B.isOpenEmbedding.comp (hj.restrict H hSub)).measurableEmbedding
  have h0:=gZ ν B.isOpenEmbedding.measurableEmbedding
    hS.measurableSet j hj.measurableEmbedding (image_subset_range _ _) hr
  have hl:j⁻¹' (S∩D)=A:=by
    change j⁻¹' (j '' A∩D)=A
    rw [inter_eq_left.mpr hn,hj.injective.preimage_image]
  let F (A':Set Q):=b1 ν A'
    (fun q=>ai p B.center (j q.val))
  change (aG p ν B.center B.transverse B.longitudinal).restrict S=
    (F (j⁻¹' (S∩D))).map j at h0
  rw [hl] at h0
  exact h0.symm
private theorem eh (ν:Measure (o p)):
    (b6 p B C δ ν).map (aW p B C δ)=
      (aG p ν B.center B.transverse B.longitudinal).restrict
        ((aW p B C δ) '' b0 p B C δ):=
  eo p ν B _ (bF p B C δ)
    (cr p B C δ) (cJ p B C δ)
private theorem eb (ν:Measure (o p)):
    (bU p B C δ ν).map (aZ p B C δ)=
      (aG p ν C.center C.transverse C.longitudinal).restrict
        ((aZ p B C δ) '' bV p B C δ):=
  eo p ν C _ (bE p B C δ)
    (dg p B C δ) (fa p B C δ)
theorem jP (ν:Measure (o p)) [IsFiniteMeasure ν]:
    ∀ᵐ q∂(b6 p B C δ ν),
      let q':=aO p B C δ q
      al (bU p B C δ ν) q'.1 q'.2=
        al (b6 p B C δ ν) q.1 q.2:=by
  let h:=bA p B C δ
  let e:=(cv p h).toMeasurableEquiv
  let b:=bG p h
  have hB:Measurable b:=(d1 p h).measurable
  have hh:=gp (b6 p B C δ ν) e b hB
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hh] with q hq
  have h0:=dv p B C δ ν
  exact (bX h0.symm _ _).trans (hq q.2)
theorem jk (ν:Measure (o p)) [IsFiniteMeasure ν]:
    ∀ᵐ q∂(b6 p B C δ ν),
      let q':=aO p B C δ q
      let μ:=aG p ν B.center B.transverse B.longitudinal
      let hA:=aG p ν C.center C.transverse C.longitudinal
      let S:=(aW p B C δ) '' b0 p B C δ
      let S':=(aZ p B C δ) '' bV p B C δ
      al (hA.restrict S') q'.1.val q'.2=
        al (μ.restrict S) q.1.val q.2:=by
  let h:=bA p B C δ
  let κ:=b6 p B C δ ν
  let h0:=bU p B C δ ν
  let e:=aO p B C δ
  let j:aD p h→a4 p:=Subtype.val
  let j':aD p h⁻¹→a4 p:=Subtype.val
  have hj:MeasurableEmbedding j:=MeasurableEmbedding.subtype_coe (cz p h).measurableSet
  have hz:MeasurableEmbedding j':=MeasurableEmbedding.subtype_coe (cz p h⁻¹).measurableSet
  have hL:=ae_of_ae_map measurable_fst.aemeasurable (cS κ j hj)
  have hR:=ae_of_ae_map measurable_fst.aemeasurable (cS h0 j' hz)
  have hu:=dv p B C δ ν
  have hv:∀ᵐ q∂κ.map e,∀t:ℝ,
      al (h0.map (Prod.map j' id)) (j' q.1) t=
        al h0 q.1 t:=by
    rw [hu]
    exact hR
  filter_upwards [jP p B C δ ν,hL,ae_of_ae_map e.continuous.measurable.aemeasurable hv]
    with q hl hn hh
  have hr:=eh p B C δ ν
  have ht:=eb p B C δ ν
  exact (bX ht.symm _ _).trans
    ((hh (e q).2).trans (hl.trans ((hn q.2).symm.trans
      (bX hr _ _))))
private noncomputable abbrev dk:Set (a4 p×ℝ):=
  (aW p B C δ) '' b0 p B C δ
private noncomputable abbrev dj:Set (a4 p×ℝ):=
  (aZ p B C δ) '' bV p B C δ
omit [MeasurableSpace (o p)] [BorelSpace (o p)]
  [MeasurableSpace (a4 p)] [BorelSpace (a4 p)] in
private theorem eY:IsOpen (dk p B C δ):=
  (bF p B C δ).isOpenMap _ (cr p B C δ)
omit [MeasurableSpace (o p)] [BorelSpace (o p)]
  [MeasurableSpace (a4 p)] [BorelSpace (a4 p)] in
private theorem eV:IsOpen (dj p B C δ):=
  (bE p B C δ).isOpenMap _ (dg p B C δ)
private noncomputable def cG (q:bd p B C δ):Set ℝ:=
  (fun r:ℝ=>r+q.2)⁻¹' (Prod.mk q.1.val⁻¹' dk p B C δ)
omit [MeasurableSpace (o p)] [BorelSpace (o p)]
  [MeasurableSpace (a4 p)] [BorelSpace (a4 p)] in
private theorem kj (q:bd p B C δ):
    let q':=aO p B C δ q
    cG p B C δ q=
      (fun r:ℝ=>r+q'.2)⁻¹' (Prod.mk q'.1.val⁻¹' dj p B C δ):=by
  let e:=aO p B C δ
  let j:=aW p B C δ
  let j':=aZ p B C δ
  ext r
  let qL:bd p B C δ:=(q.1,r+q.2)
  let qR:cu p B C δ:=((e q).1,r+(e q).2)
  have he:e qL=qR:=by
    apply Prod.ext
    · rfl
    · exact add_assoc r q.2 (bG p (bA p B C δ) q.1)
  change j qL∈j '' b0 p B C δ↔j' qR∈j' '' (e '' b0 p B C δ)
  constructor
  · rintro ⟨w,hw,h0⟩
    have heq:w=qL:=(bF p B C δ).injective h0
    exact ⟨e w,⟨w,hw,rfl⟩,congrArg j' ((congrArg e heq).trans he)⟩
  · rintro ⟨_,⟨w,hw,rfl⟩,h0⟩
    have heq:e w=qR:=(bE p B C δ).injective h0
    exact ⟨w,hw,congrArg j (e.injective (heq.trans he.symm))⟩
theorem jQ (ν:Measure (o p)) [IsFiniteMeasure ν]:
    ∀ᵐ q∂(b6 p B C δ ν),
      let q':=aO p B C δ q
      let μ:=aG p ν B.center B.transverse B.longitudinal
      let h0:=aG p ν C.center C.transverse C.longitudinal
      let V:=cG p B C δ q
      ∃ (c c':ℝ≥0∞),0<c∧c≠∞∧0<c'∧c'≠∞∧
        c'• (al μ q.1.val q.2).restrict V=
          c• (al h0 q'.1.val q'.2).restrict V:=by
  let κ:=b6 p B C δ ν
  let hH:=bU p B C δ ν
  let μ:=aG p ν B.center B.transverse B.longitudinal
  let h0:=aG p ν C.center C.transverse C.longitudinal
  let S:=dk p B C δ
  let S':=dj p B C δ
  let e:=aO p B C δ
  let j:=aW p B C δ
  let j':=aZ p B C δ
  have hu:=ae_restrict_of_ae (s:=S) (ae_of_ae_map measurable_fst.aemeasurable
    (dP μ (eY p B C δ).measurableSet))
  have hC:=ae_restrict_of_ae (s:=S') (ae_of_ae_map measurable_fst.aemeasurable
    (dP h0 (eV p B C δ).measurableSet))
  have hv:=ef μ (eY p B C δ)
  have hE:=ef h0 (eV p B C δ)
  have hz:=eh p B C δ ν
  have hA:=eb p B C δ ν
  have hF:=dv p B C δ ν
  have hh:ae (κ.map j)≤ae (μ.restrict S):=by rw [hz]
  have hl:ae (κ.map (j'∘e))≤ae (h0.restrict S'):=by
    rw [←Measure.map_map (bE p B C δ).continuous.measurable e.continuous.measurable,
      hF,hA]
  filter_upwards [jk p B C δ ν,
    ae_of_ae_map (bF p B C δ).continuous.measurable.aemeasurable (hu.filter_mono hh),
    ae_of_ae_map (bF p B C δ).continuous.measurable.aemeasurable (hv.filter_mono hh),
    ae_of_ae_map (((bE p B C δ).continuous.comp e.continuous).measurable.aemeasurable)
      (hC.filter_mono hl),
    ae_of_ae_map (((bE p B C δ).continuous.comp e.continuous).measurable.aemeasurable)
      (hE.filter_mono hl)]
    with q hr ht hPos hn hB
  let q':=e q
  let c:=au μ q.1.val (Prod.mk q.1.val⁻¹' S)
  let c':=au h0 q'.1.val (Prod.mk q'.1.val⁻¹' S')
  refine ⟨c,c',hPos,measure_ne_top _ _,hB,measure_ne_top _ _,?_⟩
  have hL:=ht q.2
  have hR:=hn q'.2
  change c•al (μ.restrict S) q.1.val q.2=
    (al μ q.1.val q.2).restrict (cG p B C δ q) at hL
  change c'•al (h0.restrict S') q'.1.val q'.2=
    (al h0 q'.1.val q'.2).restrict
      ((fun r:ℝ=>r+q'.2)⁻¹' (Prod.mk q'.1.val⁻¹' S')) at hR
  rw [←kj p B C δ q] at hR
  rw [←hL,←hR,hr,smul_smul,smul_smul,mul_comm]
def c1 (h0:B.domain p) (hh:C.domain p):Set ℝ:=
  {r | r+h0.val.2∈B.longitudinal∧r+hh.val.2∈C.longitudinal}
omit [MeasurableSpace (o p)] [BorelSpace (o p)]
  [MeasurableSpace (a4 p)] [BorelSpace (a4 p)] in
private theorem j9 {q:bd p B C δ} (hq:q∈b0 p B C δ):
    let h0:B.domain p:=⟨aW p B C δ q,cJ p B C δ hq⟩
    let hh:C.domain p:=⟨aZ p B C δ (aO p B C δ q),hq.2⟩
    cG p B C δ q=c1 p B C h0 hh:=by
  let e:=aO p B C δ
  let j:=aW p B C δ
  let j':=aZ p B C δ
  ext r
  let qL:bd p B C δ:=(q.1,r+q.2)
  have he:e qL=((e q).1,r+(e q).2):=by
    apply Prod.ext
    · rfl
    · exact add_assoc r q.2 (bG p (bA p B C δ) q.1)
  change j qL∈j '' b0 p B C δ↔
    (r+q.2∈B.longitudinal∧r+(e q).2∈C.longitudinal)
  constructor
  · rintro ⟨w,hw,hl⟩
    have heq:w=qL:=(bF p B C δ).injective hl
    subst w
    have hb:j qL∈B.domain p:=hw.1
    have hc:j' (e qL)∈C.domain p:=hw.2
    rw [he] at hc
    exact ⟨hb.2,hc.2⟩
  · intro hs
    refine ⟨qL,?_,rfl⟩
    constructor
    · exact ⟨hq.1.1,hs.1⟩
    · change j' (e qL)∈C.domain p
      rw [he]
      exact ⟨hq.2.1,hs.2⟩
private noncomputable def dC (q:bd p B C δ):o p:=
  ai p B.center (aW p B C δ q)
private noncomputable def dF:Set (o p):=range
  (fun q:b0 p B C δ=>dC p B C δ q.val)
private theorem kq:MeasurableSet (dF p B C δ):=
  (dq p B C δ).measurableSet_range
theorem ec (ν:Measure (o p)) [IsFiniteMeasure ν]:
    ∀ᵐ x∂ν,∀ (h0:B.domain p) (hh:C.domain p),
      B.ay p h0=x→C.ay p hh=x→
      let μ:=aG p ν B.center B.transverse B.longitudinal
      let hl:=aG p ν C.center C.transverse C.longitudinal
      let V:=c1 p B C h0 hh
      ∃ (c c':ℝ≥0∞),0<c∧c≠∞∧0<c'∧c'≠∞∧
        c'• (al μ h0.val.1 h0.val.2).restrict V=
          c• (al hl hh.val.1 hh.val.2).restrict V:=by
  let P (x:o p):=∀ (h0:B.domain p) (hh:C.domain p),
      B.ay p h0=x→C.ay p hh=x→
      let μ:=aG p ν B.center B.transverse B.longitudinal
      let hl:=aG p ν C.center C.transverse C.longitudinal
      let V:=c1 p B C h0 hh
      ∃ (c c':ℝ≥0∞),0<c∧c≠∞∧0<c'∧c'≠∞∧
        c'• (al μ h0.val.1 h0.val.2).restrict V=
          c• (al hl hh.val.1 hh.val.2).restrict V
  have hP (d: (diagonal p).range):∀ᵐ x∂(ν.restrict (dF p B C d)),P x:=by
    have hE:∀ᵐ q∂(b6 p B C d ν),q∈b0 p B C d:=
      iO ν (cr p B C d).measurableSet
    have ht:∀ᵐ q∂(b6 p B C d ν),P (dC p B C d q):=by
      filter_upwards [jQ p B C d ν,hE] with q hu hq h0 hh h₁ h₂
      let hv:B.domain p:=⟨aW p B C d q,cJ p B C d hq⟩
      let hA:C.domain p:=⟨aZ p B C d (aO p B C d q),hq.2⟩
      have hH:h0=hv:=B.isOpenEmbedding.injective h₁
      have hJ:hh=hA:=C.isOpenEmbedding.injective<| h₂.trans
        (e4 p B.center C.center d q)
      subst h0
      subst hh
      rwa [j9 p B C d hq] at hu
    let j (q:b0 p B C d):=dC p B C d q.val
    let hF:=ν.comap j
    have hr:∀ᵐ q∂hF,P (j q):=
      ae_of_ae_map measurable_subtype_coe.aemeasurable ht
    have hj:MeasurableEmbedding j:=dq p B C d
    have hn:=hj.ae_map_iff.mpr hr
    change ∀ᵐ x∂((ν.comap j).map j),P x at hn
    rwa [hj.map_comap] at hn
  let :Countable ((diagonal p).range):=k9 p
  have hB:=ae_all_iff.2 (fun d: (diagonal p).range=> (ae_restrict_iff' (kq p B C d)).mp (hP d))
  filter_upwards [hB] with x hx h0 hh h₁ h₂
  obtain ⟨d,z,hz,hQ⟩:=fL p B.center C.center
    h0.val hh.val (h₁.trans h₂.symm)
  let q:bd p B C d:=(z,h0.val.2)
  have hL:aW p B C d q=h0.val:=Prod.ext hz rfl
  have hR:aZ p B C d (aO p B C d q)=hh.val:=hQ
  have hq:q∈b0 p B C d:=by
    change aW p B C d q∈B.domain p∧
      aZ p B C d (aO p B C d q)∈C.domain p
    rw [hL,hR]
    exact ⟨h0.property,hh.property⟩
  have hC:x∈dF p B C d:=by
    refine ⟨⟨q,hq⟩,?_⟩
    change ai p B.center (aW p B C d q)=x
    rw [hL]
    exact h₁
  exact hx d hC h0 hh h₁ h₂
end a1
end
section
namespace a1
open af a9
open Filter MeasureTheory Set Topology
open scoped ENNReal
variable (p:ℕ) [Fact p.Prime]
def b2 (B:ab p) (q:B.domain p) (r:ℝ):Prop:=
  Ioo (q.val.2-r) (q.val.2+r)⊆B.longitudinal
theorem iS
    [MeasurableSpace (o p)] [BorelSpace (o p)]
    (ν:ProbabilityMeasure (o p)) (hl:aJ p ν)
    {K:Set (o p)} (hK:IsCompact K) (hu: (ν:Measure (o p)) K=1):
    ∃B:Set (ab p),B.Countable∧
      ∀ᵐ x∂(ν:Measure (o p)),∀n:ℕ,
        ∃V∈B,∃q:V.domain p,V.ay p q=x∧b2 p V q (n+1:ℝ):=by
  let :PolishSpace (o p):=c5 p
  let Q:={i:ab p×ℝ×ℝ//Ioo i.2.1 i.2.2⊆i.1.longitudinal}
  let Part (n:ℕ) (i:Q):Set (i.val.1.domain p):=
    {q | i.val.2.1+(n+1:ℝ)<q.val.2∧q.val.2< i.val.2.2-(n+1:ℝ)}
  let U (n:ℕ) (i:Q):=i.val.1.ay p '' Part n i
  have hU (n:ℕ) (i:Q):IsOpen (U n i):=by
    apply i.val.1.isOpenEmbedding.isOpenMap
    have hc:Continuous (fun q:i.val.1.domain p=>q.val.2):=continuous_snd.comp continuous_subtype_val
    exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
  have h0 (x:o p) (n:ℕ) (hX:c3 p (n+2:ℝ) x):
      x∈⋃i,U n i:=by
    obtain ⟨g,V,I,z,t,hV,hI,hz,ht,hr,hx,hn⟩:=hX
    let B:ab p:=⟨g,V,I,hV,hI,hn⟩
    let i:Q:=⟨(B,t-(n+2:ℝ),t+(n+2:ℝ)),hr⟩
    refine mem_iUnion.mpr ⟨i,⟨⟨(z,t),hz,ht⟩,?_,hx⟩⟩
    change t-(n+2:ℝ)+(n+1:ℝ)<t∧t<t+(n+2:ℝ)-(n+1:ℝ)
    exact ⟨by linarith,by linarith⟩
  have hh (n:ℕ):∃C:Set Q,C.Countable∧ (⋃i,U n i)⊆⋃i∈C,U n i:=
    (HereditarilyLindelofSpace.isLindelof (⋃i,U n i)).elim_countable_subcover (U n) (hU n) subset_rfl
  choose C hC hSub using hh
  let B:Set (ab p):=⋃n,(fun i:Q=>i.val.1) '' C n
  have hB:B.Countable:=Set.countable_iUnion (fun n=> (hC n).image _)
  refine ⟨B,hB,?_⟩
  filter_upwards [gz p ν hl hK hu] with x hx n
  obtain ⟨i,hi,q,hq,hX⟩:=mem_iUnion₂.mp (hSub n (h0 x n (hx (n+2:ℝ))))
  refine ⟨i.val.1,mem_iUnion.mpr ⟨n,⟨i,hi,rfl⟩⟩,q,hX,?_⟩
  intro t ht
  exact i.property ⟨by linarith [hq.1,ht.1],by linarith [hq.2,ht.2]⟩
end a1
end
section
namespace a1
open Filter Function MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal
theorem gd {X:Type*} [TopologicalSpace X] [MeasurableSpace X]
    (I:ℕ→Set X) (hI:∀n,MeasurableSet (I n)) (hA:Monotone I)
    (ht: (⋃n,I n)=univ)
    (hu:∀K:Set X,IsCompact K→∃n,K⊆I n)
    (ν:ℕ→ProbabilityMeasure X)
    (hPos:∀n,(ν n:Measure X) (I 0)≠0)
    (hr:∀n m,n≤ m→
      (ν m:Measure X).restrict (I n)=(ν m:Measure X) (I n)• (ν n:Measure X)):
    ∃! μ:Measure X,IsFiniteMeasureOnCompacts μ∧μ (I 0)=1∧
      ∀n,μ.restrict (I n)=((ν n:Measure X) (I 0))⁻¹• (ν n:Measure X):=by
  let normalized (n:ℕ):Measure X:=((ν n:Measure X) (I 0))⁻¹• (ν n:Measure X)
  have hz (n:ℕ):IsFiniteMeasure (normalized n):=
    (ν n:Measure X).smul_finite (ENNReal.inv_ne_top.mpr (hPos n))
  have hh (n m:ℕ) (h:n≤ m): (normalized m).restrict (I n)=normalized n:=by
    change ((((ν m:Measure X) (I 0))⁻¹)• (ν m:Measure X)).restrict (I n)=_
    rw [Measure.restrict_smul,hr n m h,smul_smul]
    have hl:=congrArg (fun μ:Measure X=>μ (I 0)) (hr n m h)
    change ((ν m:Measure X).restrict (I n)) (I 0)=
      ((ν m:Measure X) (I n)• (ν n:Measure X)) (I 0) at hl
    rw [Measure.restrict_eq_self _ (hA (Nat.zero_le n)),Measure.smul_apply,smul_eq_mul] at hl
    have he: ((ν m:Measure X) (I 0))⁻¹* (ν m:Measure X) (I n)=
        ((ν n:Measure X) (I 0))⁻¹:=by
      apply (ENNReal.mul_left_inj (hPos n) (measure_ne_top (ν n:Measure X) _)).mp
      rw [mul_assoc,←hl,ENNReal.inv_mul_cancel (hPos m) (measure_ne_top (ν m:Measure X) _),
        ENNReal.inv_mul_cancel (hPos n) (measure_ne_top (ν n:Measure X) _)]
    rw [he]
  let D:=disjointed I
  have hD (n:ℕ):MeasurableSet (D n):=MeasurableSet.disjointed hI n
  have hC: (⋃n,D n)=univ:=iUnion_disjointed.trans ht
  let μ:=Measure.sum (fun n=> (normalized n).restrict (D n))
  have h0 (N:ℕ):μ.restrict (I N)=normalized N:=by
    have hE (n:ℕ): ((normalized n).restrict (D n)).restrict (I N)=
        ((normalized N).restrict (D n)).restrict (I N):=by
      rw [Measure.restrict_restrict (hI N),Measure.restrict_restrict (hI N)]
      by_cases h:n≤N
      · have hs:I N∩D n⊆I n:=inter_subset_right.trans (disjointed_subset I n)
        exact (Measure.restrict_congr_mono hs ((hh n N h).trans (hh n n le_rfl).symm)).symm
      · have hs:I N∩D n= ∅ :=by
          change I N∩disjointed I n= ∅
          rw [disjointed_eq_inter_compl]
          apply eq_empty_iff_forall_notMem.2
          intro x hx
          exact (mem_iInter₂.mp hx.2.2 N (lt_of_not_ge h)) hx.1
        rw [hs,Measure.restrict_empty,Measure.restrict_empty]
    change (Measure.sum (fun n=> (normalized n).restrict (D n))).restrict (I N)=normalized N
    rw [Measure.restrict_sum _ (hI N)]
    simp_rw [hE]
    rw [←Measure.restrict_sum _ (hI N),←Measure.restrict_iUnion (disjoint_disjointed I) hD,
      hC,Measure.restrict_univ,hh N N le_rfl]
  have hB:IsFiniteMeasureOnCompacts μ:=by
    constructor
    intro K hK
    obtain ⟨n,hn⟩:=hu K hK
    let :IsFiniteMeasure (normalized n):=hz n
    rw [←Measure.restrict_eq_self μ hn,h0]
    exact measure_lt_top _ _
  have hv:μ (I 0)=1:=by
    rw [←Measure.restrict_eq_self μ (Subset.rfl:I 0⊆I 0),h0]
    change (((ν 0:Measure X) (I 0))⁻¹• (ν 0:Measure X)) (I 0)=1
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel (hPos 0) (measure_ne_top (ν 0:Measure X) _)]
  refine ⟨μ,⟨hB,hv,h0⟩,fun η hη=> ?_⟩
  have h:=Measure.restrict_iUnion_congr.2 (fun n=> (hη.2.2 n).trans (h0 n).symm)
  rwa [ht,Measure.restrict_univ,Measure.restrict_univ] at h
end a1
end
section
namespace a1
open af a9
open Filter Function MeasureTheory MeasureTheory.Measure Set Topology
open scoped ENNReal
variable (p:ℕ) [Fact p.Prime]
variable [MeasurableSpace (o p)] [BorelSpace (o p)]
variable [MeasurableSpace (a4 p)] [BorelSpace (a4 p)]
noncomputable abbrev aH (ν:Measure (o p)) [IsFiniteMeasure ν]
    (B:ab p) (q:B.domain p):Measure ℝ:=
  al (aG p ν B.center B.transverse B.longitudinal)
    q.val.1 q.val.2
theorem el (ν:Measure (o p)) [IsFiniteMeasure ν]
    (B:ab p):
    ∀ᵐ x∂ν,∀q:B.domain p,B.ay p q=x→0∈ (aH p ν B q).support:=by
  let j:B.domain p→ o p:=B.ay p
  have hj:MeasurableEmbedding j:=B.isOpenEmbedding.measurableEmbedding
  let μ:=ν.comap j
  have hl:∀ᵐ q∂μ,0∈ (aH p ν B q).support:=
    ae_of_ae_map measurable_subtype_coe.aemeasurable<|
      fR (aG p ν B.center
        B.transverse B.longitudinal)
  have hh:∀ᵐ q∂μ,∀q':B.domain p,j q'=j q→0∈ (aH p ν B q').support:=by
    filter_upwards [hl] with q hq q' he
    rwa [hj.injective he]
  have h0:∀ᵐ x∂((ν.comap j).map j),∀q:B.domain p,j q=x→
      0∈ (aH p ν B q).support:=hj.ae_map_iff.mpr hh
  rw [hj.map_comap,ae_restrict_iff' hj.measurableSet_range] at h0
  filter_upwards [h0] with x hx q hq
  exact hx ⟨q,hq⟩ q hq
private theorem eH {X:Type*} [MeasurableSpace X] {μ ξ:Measure X}
    [IsFiniteMeasure μ] (E:Set X) (hn:μ E≠0) {a b:ℝ≥0∞}
    (ha:a≠0) (hl:a≠∞) (h:b•μ=a•ξ):
    ξ=ξ E• ((μ E)⁻¹•μ):=by
  have hh:ξ=(a⁻¹*b)•μ:=by
    have H:=congrArg (fun m:Measure X=>a⁻¹•m) h
    change a⁻¹• (b•μ)=a⁻¹• (a•ξ) at H
    rw [smul_smul,smul_smul,ENNReal.inv_mul_cancel ha hl,one_smul] at H
    exact H.symm
  have h0:=congrArg (fun m:Measure X=>m E) hh
  change ξ E=((a⁻¹*b)•μ) E at h0
  rw [Measure.smul_apply,smul_eq_mul] at h0
  rw [h0,smul_smul,mul_assoc,ENNReal.mul_inv_cancel hn (measure_ne_top μ _),mul_one]
  exact hh
private noncomputable def jG {X:Type*} [MeasurableSpace X]
    (μ:Measure X) [IsFiniteMeasure μ] (A:Set X) (hA:μ A≠0):ProbabilityMeasure X:=
  ⟨(μ A)⁻¹•μ.restrict A,⟨by
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel hA (measure_ne_top μ A)]⟩⟩
def ax (A:Set (ab p)) (x:o p):Prop:=
  ∀n:ℕ,∃B∈A,∃q:B.domain p,B.ay p q=x∧b2 p B q (n+1:ℝ)
def ao (ν:Measure (o p)) [IsFiniteMeasure ν]
    (A:Set (ab p)) (x:o p) (law:Measure ℝ):Prop:=
  IsFiniteMeasureOnCompacts law∧law (Ioo (-1:ℝ) 1)=1∧0∈law.support∧
    ∀ (n:ℕ) (B:ab p),B∈A→
      ∀q:B.domain p,B.ay p q=x→b2 p B q (n+1:ℝ)→
        let η:=aH p ν B q
        law.restrict (Ioo (-(n+1:ℝ)) (n+1:ℝ))=
          (η (Ioo (-1:ℝ) 1))⁻¹•η.restrict (Ioo (-(n+1:ℝ)) (n+1:ℝ))
theorem gb
    (ν:Measure (o p)) [IsFiniteMeasure ν]
    (A:Set (ab p)) (hA:A.Countable)
    (lq:∀ᵐ x∂ν,ax p A x):
    ∀ᵐ x∂ν,∃law:Measure ℝ,ao p ν A x law:=by
  classical
  let T:=A
  let :Countable T:=hA.to_subtype
  have hZ:=ae_all_iff.2 (fun i:T=>el p ν i.val)
  have ih:=ae_all_iff.2 (fun (i:T)=>ae_all_iff.2 (fun (j:T)=>
    ec p i.val j.val ν))
  filter_upwards [lq,hZ,ih] with x hx hH hJ
  choose B hB q hq hz using hx
  let I (n:ℕ):=Ioo (-(n+1:ℝ)) (n+1:ℝ)
  have hI (n:ℕ):MeasurableSet (I n):=isOpen_Ioo.measurableSet
  have hl:Monotone I:=by
    intro n m h0
    have he: (n:ℝ)+1≤ (m:ℝ)+1:=by exact_mod_cast Nat.succ_le_succ h0
    exact Ioo_subset_Ioo (neg_le_neg he) he
  have hv (n:ℕ): (0:ℝ)∈I n:=⟨by linarith [Nat.cast_nonneg (α:=ℝ) n],by positivity⟩
  have lf: (⋃n,I n)=univ:=by
    ext t
    simp only [mem_iUnion,mem_univ,iff_true]
    obtain ⟨n,hn⟩:=exists_nat_gt |t|
    refine ⟨n,?_⟩
    exact abs_lt.mp (hn.trans (by linarith))
  have hComp (F:Set ℝ) (hF:IsCompact F):∃n,F⊆I n:=by
    obtain ⟨r,hr⟩:=hF.isBounded.subset_ball (0:ℝ)
    obtain ⟨n,hn⟩:=exists_nat_gt r
    refine ⟨n,fun t ht=> ?_⟩
    have he:=hr ht
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at he
    exact abs_lt.mp (he.trans (hn.trans (by linarith)))
  let L (n:ℕ):=aH p ν (B n) (q n)
  have hN (n:ℕ):0∈ (L n).support:=hH ⟨B n,hB n⟩ (q n) (hq n)
  have hh (m n:ℕ):L m (I n)≠0:=
    ((mem_support_iff_forall 0).mp (hN m) (I n) (isOpen_Ioo.mem_nhds (hv n))).ne'
  let P (n:ℕ):ProbabilityMeasure ℝ:=jG (L n) (I n) (hh n n)
  have hSub (n m:ℕ) (h0:n≤ m):I n⊆c1 p (B n) (B m) (q n) (q m):=by
    intro r hr
    have hX:=hl h0 hr
    exact ⟨hz n ⟨by linarith [hr.1],by linarith [hr.2]⟩,
      hz m ⟨by linarith [hX.1],by linarith [hX.2]⟩⟩
  have hY (n m:ℕ) (h0:n≤ m):
      (P m:Measure ℝ).restrict (I n)=(P m:Measure ℝ) (I n)• (P n:Measure ℝ):=by
    obtain ⟨c,c',hc,hE,hc',lu,hC⟩:=hJ ⟨B n,hB n⟩ ⟨B m,hB m⟩ (q n) (q m) (hq n) (hq m)
    have he:=congrArg (fun η:Measure ℝ=>η.restrict (I n)) hC
    rw [Measure.restrict_smul,Measure.restrict_smul,Measure.restrict_restrict_of_subset (hSub n m h0),
      Measure.restrict_restrict_of_subset (hSub n m h0)] at he
    have hPos: (L n).restrict (I n) univ≠0:=by
      rw [Measure.restrict_apply_univ]
      exact hh n n
    have hT:=eH univ hPos hc.ne' hE he
    rw [Measure.restrict_apply_univ,Measure.restrict_apply_univ] at hT
    change (((L m (I m))⁻¹)• (L m).restrict (I m)).restrict (I n)=
      (((L m (I m))⁻¹)• (L m).restrict (I m)) (I n)• ((L n (I n))⁻¹• (L n).restrict (I n))
    rw [Measure.restrict_smul,Measure.restrict_restrict_of_subset (hl h0),
      Measure.smul_apply,smul_eq_mul,Measure.restrict_eq_self _ (hl h0),hT,smul_smul]
  have hM (n:ℕ): (P n:Measure ℝ) (I 0)≠0:=by
    change ((L n (I n))⁻¹• (L n).restrict (I n)) (I 0)≠0
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_eq_self _ (hl (Nat.zero_le n))]
    exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) (hh n 0)
  obtain ⟨μ,⟨ly,lj,hQ⟩,_⟩:=gd I hI hl lf hComp P hM hY
  have hR:I 0=Ioo (-1:ℝ) 1:=by simp [I]
  refine ⟨μ,ly,hR▸lj,?_,?_⟩
  ·
    apply (mem_support_iff_forall 0).mpr
    intro U hU
    let V:=U∩I 0
    have hV:V∈𝓝 (0:ℝ):=inter_mem hU (isOpen_Ioo.mem_nhds (hv 0))
    have lx:0<L 0 V:=(mem_support_iff_forall 0).mp (hN 0) V hV
    have lv:0<μ V:=by
      rw [←Measure.restrict_eq_self μ (inter_subset_right:V⊆I 0),hQ]
      change 0< (((P 0:Measure ℝ) (I 0))⁻¹• ((L 0 (I 0))⁻¹• (L 0).restrict (I 0))) V
      rw [smul_smul,Measure.smul_apply,smul_eq_mul,Measure.restrict_eq_self _ (inter_subset_right:V⊆I 0)]
      exact ENNReal.mul_pos (mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
        (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))) lx.ne'
    exact lv.trans_le (measure_mono inter_subset_left)
  · intro n V hV z hS ll
    let L':=aH p ν V z
    let R:=I n
    let E:=I 0
    have hu:E⊆R:=hl (Nat.zero_le n)
    have hO:R⊆c1 p (B n) V (q n) z:=by
      intro r hr
      exact ⟨hz n ⟨by linarith [hr.1],by linarith [hr.2]⟩,
        ll ⟨by linarith [hr.1],by linarith [hr.2]⟩⟩
    obtain ⟨c,c',hc,hE,hc',lu,hC⟩:=hJ ⟨B n,hB n⟩ ⟨V,hV⟩ (q n) z (hq n) hS
    have he:=congrArg (fun η:Measure ℝ=>η.restrict R) hC
    rw [Measure.restrict_smul,Measure.restrict_smul,Measure.restrict_restrict_of_subset hO,
      Measure.restrict_restrict_of_subset hO] at he
    have ln:0∈L'.support:=hH ⟨V,hV⟩ z hS
    have lg:L' E≠0:=
      ((mem_support_iff_forall 0).mp ln E (isOpen_Ioo.mem_nhds (hv 0))).ne'
    have lh: ((L n).restrict R) E≠0:=by
      rw [Measure.restrict_eq_self _ hu]
      exact hh n 0
    have hK:=eH E lh hc.ne' hE he
    rw [Measure.restrict_eq_self _ hu,Measure.restrict_eq_self _ hu] at hK
    have lk: (P n:Measure ℝ) E=(L n R)⁻¹*L n E:=by
      change (((L n R)⁻¹)• (L n).restrict R) E=_
      rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_eq_self _ hu]
    have lr: ((P n:Measure ℝ) E)⁻¹* (L n R)⁻¹=(L n E)⁻¹:=by
      apply (ENNReal.mul_left_inj (hh n 0) (measure_ne_top (L n) E)).mp
      rw [mul_assoc,←lk,ENNReal.inv_mul_cancel (hM n) (measure_ne_top (P n:Measure ℝ) E),
        ENNReal.inv_mul_cancel (hh n 0) (measure_ne_top (L n) E)]
    rw [←hR]
    change μ.restrict R=(L' E)⁻¹•L'.restrict R
    rw [hQ n]
    change ((P n:Measure ℝ) E)⁻¹• ((L n R)⁻¹• (L n).restrict R)=_
    rw [smul_smul,lr,hK,smul_smul,ENNReal.inv_mul_cancel lg (measure_ne_top L' E),one_smul]
omit [BorelSpace (o p)] [BorelSpace (a4 p)] in
theorem ao.unique (ν:Measure (o p)) [IsFiniteMeasure ν]
    (A:Set (ab p)) (x:o p)
    (hl:ax p A x) {μ ξ:Measure ℝ}
    (hr:ao p ν A x μ) (ht:ao p ν A x ξ):μ=ξ:=by
  let I (n:ℕ):=Ioo (-(n+1:ℝ)) (n+1:ℝ)
  have hh: (⋃n,I n)=univ:=by
    ext t
    simp only [mem_iUnion,mem_univ,iff_true]
    obtain ⟨n,hn⟩:=exists_nat_gt |t|
    exact ⟨n,abs_lt.mp (hn.trans (by linarith))⟩
  have hR (n:ℕ):μ.restrict (I n)=ξ.restrict (I n):=by
    obtain ⟨B,hB,q,hq,h0⟩:=hl n
    exact (hr.2.2.2 n B hB q hq h0).trans (ht.2.2.2 n B hB q hq h0).symm
  have h:=Measure.restrict_iUnion_congr.2 hR
  rwa [hh,Measure.restrict_univ,Measure.restrict_univ] at h
theorem iB (ν:Measure (o p)) [IsFiniteMeasure ν]
    (A:Set (ab p)) (hA:A.Countable) (law:o p→Measure ℝ)
    (hM:∀ᵐ x∂ν,ax p A x∧ao p ν A x (law x)):
    ∀ᵐ x∂ν,∀ (B:ab p),B∈A→
      ∀q:B.domain p,B.ay p q=x→∀r:ℝ,b2 p B q r→
        ∃d:ℝ≥0∞,0<d∧d≠∞∧
          (law x).restrict (Ioo (-r) r)=
            d• (aH p ν B q).restrict (Ioo (-r) r):=by
  let T:=A
  let :Countable T:=hA.to_subtype
  have hF:=ae_all_iff.2 (fun i:T=>el p ν i.val)
  have hH:=ae_all_iff.2 (fun (i:T)=>ae_all_iff.2 (fun (j:T)=>
    ec p i.val j.val ν))
  filter_upwards [hM,hF,hH] with x hx hN hJ B hB q hq r hO
  obtain ⟨n,hn⟩:=exists_nat_gt r
  obtain ⟨C,hC,z,hz,hr⟩:=hx.1 n
  let R:=Ioo (-r) r
  let I:=Ioo (-(n+1:ℝ)) (n+1:ℝ)
  let η:=aH p ν C z
  let ξ:=aH p ν B q
  let E:=Ioo (-1:ℝ) 1
  have hl:R⊆I:=Ioo_subset_Ioo (by linarith) (by linarith)
  have hv:R⊆c1 p C B z q:=by
    intro t ht
    have hE:=hl ht
    exact ⟨hr ⟨by linarith [hE.1],by linarith [hE.2]⟩,
      hO ⟨by linarith [ht.1],by linarith [ht.2]⟩⟩
  obtain ⟨c,c',hc,hS,hc',hu,hQ⟩:=hJ ⟨C,hC⟩ ⟨B,hB⟩ z q hz hq
  have hR:=congrArg (fun μ:Measure ℝ=>μ.restrict R) hQ
  rw [Measure.restrict_smul,Measure.restrict_smul,Measure.restrict_restrict_of_subset hv,
    Measure.restrict_restrict_of_subset hv] at hR
  have hh:=congrArg (fun μ:Measure ℝ=>c'⁻¹•μ) hR
  change c'⁻¹• (c'•η.restrict R)=c'⁻¹• (c•ξ.restrict R) at hh
  rw [smul_smul,smul_smul,ENNReal.inv_mul_cancel hc'.ne' hu,one_smul] at hh
  have hK:=hx.2.2.2.2 n C hC z hz hr
  have h0:=congrArg (fun μ:Measure ℝ=>μ.restrict R) hK
  change ((law x).restrict I).restrict R=((η E)⁻¹•η.restrict I).restrict R at h0
  rw [Measure.restrict_restrict_of_subset hl,Measure.restrict_smul,
    Measure.restrict_restrict_of_subset hl] at h0
  have hη:η E≠0:=((mem_support_iff_forall 0).mp (hN ⟨C,hC⟩ z hz) E
    (isOpen_Ioo.mem_nhds ⟨by norm_num,by norm_num⟩)).ne'
  let d:=(η E)⁻¹*(c'⁻¹*c)
  have hd:0<d:=ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top η _))
    (mul_ne_zero (ENNReal.inv_ne_zero.mpr hu) hc.ne')
  have hT:d≠∞:=ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hη)
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hc'.ne') hS)
  refine ⟨d,hd,hT,?_⟩
  change (law x).restrict R=d•ξ.restrict R
  rw [h0,hh,smul_smul]
end a1
end
section
namespace a1
open af a9
open Filter Function Matrix MeasureTheory Set Topology
open Matrix.SpecialLinearGroup
open scoped ENNReal MatrixGroups
variable (p:ℕ) [Fact p.Prime]
noncomputable def ab.bH (B:ab p)
    (a:ℝ) (ha:a≠0) (b:SL(2,ℚ_[p])):ab p:=by
  let h:a0 p:=(diag2 a ha,b)
  let F:=br p a ha b
  let L:=Homeomorph.mulLeft₀ (a^2) (pow_ne_zero _ ha)
  let U:=F '' B.transverse
  let I:=L '' B.longitudinal
  let E:=F.prodCongr L
  have he:E '' B.domain p=U×ˢ I:=prodMap_image_prod _ _ _ _
  let e:B.domain p≃ₜ (U×ˢ I:Set (a4 p×ℝ)):=
    (E.image _).trans (Homeomorph.setCongr he)
  refine ⟨h*B.center,U,I,F.isOpenMap _ B.transverse_open,L.isOpenMap _ B.longitudinal_open,?_⟩
  let f (q:U×ˢ I):=h•B.ay p (e.symm q)
  have hf:IsOpenEmbedding f:=(Homeomorph.smul h).isOpenEmbedding.comp
    (B.isOpenEmbedding.comp e.symm.isOpenEmbedding)
  have h0:f=fun q=>ai p (h*B.center) q.val:=by
    funext q
    have heq:E (e.symm q).val=q.val:=congrArg Subtype.val (e.apply_symm_apply q)
    change h•ai p B.center (e.symm q).val=_
    rw [←heq]
    exact ch p a ha b B.center (e.symm q).val.1 (e.symm q).val.2
  rwa [h0] at hf
noncomputable def ab.bO (B:ab p)
    (a:ℝ) (ha:a≠0) (b:SL(2,ℚ_[p])) (q:B.domain p):
    (B.bH p a ha b).domain p:=
  ⟨(br p a ha b q.val.1,a^2*q.val.2),
    ⟨q.val.1,q.property.1,rfl⟩,⟨q.val.2,q.property.2,rfl⟩⟩
theorem ab.jg (B:ab p)
    (a:ℝ) (ha:a≠0) (b:SL(2,ℚ_[p])) (q:B.domain p):
    (B.bH p a ha b).ay p (B.bO p a ha b q)=
      ((diag2 a ha,b):a0 p)•B.ay p q:=
  (ch p a ha b B.center q.val.1 q.val.2).symm
theorem ab.j6 (B:ab p)
    (a:ℝ) (ha:a≠0) (b:SL(2,ℚ_[p])) (q:B.domain p) {r:ℝ}
    (hh:b2 p B q r):
    b2 p (B.bH p a ha b) (B.bO p a ha b q) (a^2*r):=by
  intro t ht
  have h0:0<a^2:=sq_pos_of_ne_zero ha
  have hl:t/a^2∈Ioo (q.val.2-r) (q.val.2+r):=by
    change a^2*q.val.2-a^2*r<t∧t<a^2*q.val.2+a^2*r at ht
    exact ⟨(lt_div_iff₀ h0).2 (by linarith [ht.1]),(div_lt_iff₀ h0).2 (by linarith [ht.2])⟩
  refine ⟨t/a^2,hh hl,?_⟩
  change a^2*(t/a^2)=t
  field_simp
variable [MeasurableSpace (o p)] [BorelSpace (o p)]
variable [MeasurableSpace (a4 p)] [BorelSpace (a4 p)]
theorem gL (ν:Measure (o p)) [IsFiniteMeasure ν]
    (B:ab p) (a:ℝ) (ha:a≠0) (b:SL(2,ℚ_[p]))
    (ht:MeasurePreserving (fun x:o p=> ((diag2 a ha,b):a0 p)•x) ν ν):
    ∀ᵐ x∂ν,∀q:B.domain p,B.ay p q=x→
      aH p ν (B.bH p a ha b) (B.bO p a ha b q)=
        (aH p ν B q).map (fun s:ℝ=>a^2*s):=by
  let B':=B.bH p a ha b
  let F:=br p a ha b
  let L:=Homeomorph.mulLeft₀ (a^2) (pow_ne_zero _ ha)
  have hr: (Prod.map F (fun s:ℝ=>a^2*s))⁻¹' (B'.domain p)=B.domain p:=by
    change (Prod.map F L)⁻¹' ((F '' B.transverse)×ˢ (L '' B.longitudinal))=_
    rw [preimage_prod_map_prod,F.injective.preimage_image,L.injective.preimage_image]
  have hn:=iQ p ν a ha b ht B.center
    B.transverse B'.transverse B.longitudinal B'.longitudinal B.isOpenEmbedding B'.isOpenEmbedding hr
  let j:B.domain p→ o p:=B.ay p
  have hj:MeasurableEmbedding j:=B.isOpenEmbedding.measurableEmbedding
  let μ:=ν.comap j
  have hl:∀ᵐ q∂μ,aH p ν B' (B.bO p a ha b q)=
        (aH p ν B q).map (fun s:ℝ=>a^2*s):=by
    have H:=ae_of_ae_map measurable_subtype_coe.aemeasurable (ae_of_ae_map measurable_fst.aemeasurable hn)
    exact H.mono fun q hq=>hq q.val.2
  have hh:∀ᵐ q∂μ,∀q':B.domain p,j q'=j q→
      aH p ν B' (B.bO p a ha b q')=
        (aH p ν B q').map (fun s:ℝ=>a^2*s):=by
    filter_upwards [hl] with q hq q' he
    rwa [hj.injective he]
  have h0:∀ᵐ x∂((ν.comap j).map j),∀q:B.domain p,j q=x→
      aH p ν B' (B.bO p a ha b q)=
        (aH p ν B q).map (fun s:ℝ=>a^2*s):=hj.ae_map_iff.mpr hh
  rw [hj.map_comap,ae_restrict_iff' hj.measurableSet_range] at h0
  filter_upwards [h0] with x hx q hq
  exact hx ⟨q,hq⟩ q hq
end a1
end
section
namespace a1
open af a9
open Filter Function MeasureTheory MeasureTheory.Measure ProbabilityTheory Set
open scoped ENNReal
theorem dH
    {Z X:Type*} [MeasurableSpace Z] [MeasurableSpace X]
    (ν:Measure (Z×ℝ)) [IsFiniteMeasure ν] (f:X→Z×ℝ) (hf:Measurable f)
    {D:Set (X×ℝ)} (hD:MeasurableSet D):
    Measurable (fun x=>al ν (f x).1 (f x).2 (Prod.mk x⁻¹' D)):=by
  let κ:Kernel X ℝ:=(au ν).comap (Prod.fst∘f) (measurable_fst.comp hf)
  have hM:Measurable (fun q:X×ℝ=> (q.1,q.2-(f q.1).2)):=
    measurable_fst.prodMk (measurable_snd.sub (measurable_snd.comp (hf.comp measurable_fst)))
  have he (x:X):al ν (f x).1 (f x).2 (Prod.mk x⁻¹' D)=
      κ x (Prod.mk x⁻¹' ((fun q:X×ℝ=> (q.1,q.2-(f q.1).2))⁻¹' D)):=
    Measure.map_apply (measurable_id.sub_const (f x).2) (measurable_prodMk_left hD)
  simp_rw [he]
  exact Kernel.measurable_kernel_prodMk_left (hM hD)
theorem g9 {Z:Type*} [MeasurableSpace Z]
    (ν:Measure (Z×ℝ)) [IsFiniteMeasure ν] {D:Set ℝ} (hD:MeasurableSet D):
    Measurable (fun q:Z×ℝ=>al ν q.1 q.2 D):=
  dH ν id measurable_id
    (measurable_snd hD)
variable (p:ℕ) [Fact p.Prime]
private theorem kH (B:ab p) (r:ℝ):
    IsClosed {q:B.domain p | b2 p B q r}:=by
  have he: {q:B.domain p | b2 p B q r}=
      ⋂y: (B.longitudinalᶜ:Set ℝ),{q:B.domain p | r≤ |y.val-q.val.2|}:=by
    ext q
    simp only [mem_ofPred_eq,mem_iInter]
    constructor
    · intro h0 y
      by_contra! hNot
      have hy:y.val∈Ioo (q.val.2-r) (q.val.2+r):=by
        have he:=abs_lt.mp hNot
        exact ⟨by linarith [he.1],by linarith [he.2]⟩
      exact y.property (h0 hy)
    · intro h y hy
      by_contra! hNot
      have hh: |y-q.val.2| <r:=abs_lt.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
      exact (not_lt_of_ge (h ⟨y,hNot⟩)) hh
  rw [he]
  exact isClosed_iInter fun y=>isClosed_le continuous_const
    (continuous_const.sub (continuous_snd.comp continuous_subtype_val)).abs
variable [MeasurableSpace (o p)] [BorelSpace (o p)]
variable [MeasurableSpace (a4 p)] [BorelSpace (a4 p)]
theorem dO (ν:Measure (o p)) [IsFiniteMeasure ν]
    (A:Set (ab p)) (hA:A.Countable) (law:o p→Measure ℝ)
    (hE:∀ᵐ x∂ν,ax p A x∧ao p ν A x (law x))
    {D:Set (o p×ℝ)} (hD:MeasurableSet D):
    AEMeasurable (fun x=>law x (Prod.mk x⁻¹' D)) ν:=by
  let T:={B:ab p | B∈A∧Nonempty (B.domain p)}
  let :Countable T:=(hA.mono (show T⊆A from fun _ h=>h.1)).to_subtype
  let e (i:T):i.val.domain p→ o p:=i.val.ay p
  have he (i:T):MeasurableEmbedding (e i):=i.val.isOpenEmbedding.measurableEmbedding
  let q (i:T):o p→i.val.domain p:=by
    let :Nonempty (i.val.domain p):=i.property.2
    exact (he i).invFun
  have hq (i:T):Measurable (q i):=by
    let :Nonempty (i.val.domain p):=i.property.2
    exact (he i).measurable_invFun
  have ht (i:T):LeftInverse (q i) (e i):=by
    let :Nonempty (i.val.domain p):=i.property.2
    exact (he i).leftInverse_invFun
  have hz (i:T) {x:o p} (hx:x∈range (e i)):e i (q i x)=x:=by
    obtain ⟨z,rfl⟩:=hx
    rw [ht i z]
  let I (n:ℕ):=Ioo (-(n+1:ℝ)) (n+1:ℝ)
  have hN:I 0=Ioo (-1:ℝ) 1:=by simp [I]
  have hI (n:ℕ):MeasurableSet (I n):=isOpen_Ioo.measurableSet
  have hK:Monotone I:=by
    intro n m hl
    have H: (n:ℝ)+1≤ (m:ℝ)+1:=by exact_mod_cast Nat.succ_le_succ hl
    exact Ioo_subset_Ioo (neg_le_neg H) H
  have hC: (⋃n,I n)=univ:=by
    ext t
    simp only [mem_iUnion,mem_univ,iff_true]
    obtain ⟨n,hn⟩:=exists_nat_gt |t|
    exact ⟨n,abs_lt.mp (hn.trans (by linarith))⟩
  let U (n:ℕ) (i:T):=range (e i)∩ (q i)⁻¹'
    {z:i.val.domain p | b2 p i.val z (n+1:ℝ)}
  have hU (n:ℕ) (i:T):MeasurableSet (U n i):=
    (he i).measurableSet_range.inter ((hq i) (kH p i.val (n+1)).measurableSet)
  let η (i:T) (x:o p):=aH p ν i.val (q i x)
  have hη (i:T) {S:Set ℝ} (hS:MeasurableSet S):Measurable (fun x=>η i x S):=
    (g9 _ hS).comp (measurable_subtype_coe.comp (hq i))
  have hv (i:T) {S:Set (o p×ℝ)} (hS:MeasurableSet S):
      Measurable (fun x=>η i x (Prod.mk x⁻¹' S)):=
    dH _ (Subtype.val∘q i)
      (measurable_subtype_coe.comp (hq i)) hS
  let F (n:ℕ) (i:T) (x:o p):=(η i x (I 0))⁻¹*η i x ((Prod.mk x⁻¹' D)∩I n)
  have hInv:Measurable (fun v:ℝ≥0∞=>v⁻¹):=OrderIso.invENNReal.continuous.measurable
  have hF (n:ℕ) (i:T):Measurable (F n i):=
    (hInv.comp (hη i (hI 0))).mul<| hv i (hD.inter (measurable_snd (hI n)))
  have hH (n:ℕ):AEMeasurable (fun x=>law x ((Prod.mk x⁻¹' D)∩I n)) ν:=by
    let g (x:o p):=⨆i:T,(U n i).indicator (F n i) x
    have hg:Measurable g:=Measurable.iSup fun i=> (hF n i).indicator (hU n i)
    refine ⟨g,hg,?_⟩
    filter_upwards [hE] with x hx
    have hr (i:T) (hi:x∈U n i):law x ((Prod.mk x⁻¹' D)∩I n)=F n i x:=by
      have h:=hx.2.2.2.2 n i.val i.property.1 (q i x) (hz i hi.1) hi.2
      let D':=Prod.mk x⁻¹' D
      have hu:MeasurableSet D':=measurable_prodMk_left hD
      have h0:=congrArg (fun m:Measure ℝ=>m D') h
      change ((law x).restrict (I n)) D'=((η i x (Ioo (-1:ℝ) 1))⁻¹• (η i x).restrict (I n)) D' at h0
      rw [Measure.restrict_apply hu,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hu,←hN] at h0
      exact h0
    obtain ⟨B,hB,z,hh,hJ⟩:=hx.1 n
    let i:T:=⟨B,hB,⟨z⟩⟩
    have heq:q i x=z:=by
      change e i z=x at hh
      rw [←hh,ht i z]
    have hi:x∈U n i:=⟨⟨z,hh⟩,by simpa only [mem_preimage,mem_ofPred_eq,heq] using hJ⟩
    change law x ((Prod.mk x⁻¹' D)∩I n)=g x
    refine le_antisymm ?_ (iSup_le fun j=> ?_)
    · rw [hr i hi]
      exact le_iSup_of_le i (by rw [indicator_of_mem hi])
    · by_cases hj:x∈U n j
      · rw [indicator_of_mem hj,←hr j hj]
      · rw [indicator_of_notMem hj]
        exact bot_le
  have h0 (x:o p):law x (Prod.mk x⁻¹' D)=⨆n,law x ((Prod.mk x⁻¹' D)∩I n):=by
    let D':=Prod.mk x⁻¹' D
    have hM: (⋃n,D'∩I n)=D':=by rw [←inter_iUnion,hC,inter_univ]
    calc
      law x D'=law x (⋃n,D'∩I n):=congrArg (law x) hM.symm
      _=_:=Monotone.measure_iUnion (μ:=law x)
        (show Monotone (fun n=>D'∩I n) from fun _ _ hl=>inter_subset_inter_right D' (hK hl))
  simpa only [h0] using AEMeasurable.iSup hH
theorem bZ (ν:Measure (o p)) [IsFiniteMeasure ν]
    (A:Set (ab p)) (hA:A.Countable) (law:o p→Measure ℝ)
    (h0:∀ᵐ x∂ν,ax p A x∧ao p ν A x (law x))
    {D:Set ℝ} (hD:MeasurableSet D):AEMeasurable (fun x=>law x D) ν:=
  dO p ν A hA law h0 (measurable_snd hD)
end a1
end
section
namespace a1
open af a9
open Filter Function Matrix MeasureTheory MeasureTheory.Measure Set Topology
open Matrix.SpecialLinearGroup
open scoped ENNReal MatrixGroups
variable (p:ℕ) [Fact p.Prime]
variable [MeasurableSpace (o p)] [BorelSpace (o p)]
variable [MeasurableSpace (a4 p)] [BorelSpace (a4 p)]
theorem gA (ν:Measure (o p)) [IsFiniteMeasure ν]
    (A:Set (ab p)) (hA:A.Countable) (law:o p→Measure ℝ)
    (hH:∀ᵐ x∂ν,ax p A x∧ao p ν A x (law x))
    (a:ℝ) (ha:a≠0) (b:SL(2,ℚ_[p]))
    (hM:MeasurePreserving (fun x:o p=> ((diag2 a ha,b):a0 p)•x) ν ν)
    (hN:MapsTo (fun B=>B.bH p a ha b) A A):
    ∀ᵐ x∂ν,∃d:ℝ≥0∞,0<d∧d≠∞∧
      law (((diag2 a ha,b):a0 p)•x)=d• (law x).map (fun r:ℝ=>a^2*r):=by
  let T:=A
  let :Countable T:=hA.to_subtype
  have hR:=ae_all_iff.2 (fun i:T=>gL p ν i.val a ha b hM)
  let σ (x:o p):=((diag2 a ha,b):a0 p)•x
  let L:ℝ≃ₜ ℝ:=Homeomorph.mulLeft₀ (a^2) (pow_ne_zero _ ha)
  let e:=L.toMeasurableEquiv
  have hu:0<a^2:=sq_pos_of_ne_zero ha
  let I (n:ℕ):=Ioo (-(n+1:ℝ)) (n+1:ℝ)
  have hl:I 0=Ioo (-1:ℝ) 1:=by simp [I]
  have ih:Monotone I:=by
    intro n m lk
    have H: (n:ℝ)+1≤ (m:ℝ)+1:=by exact_mod_cast Nat.succ_le_succ lk
    exact Ioo_subset_Ioo (neg_le_neg H) H
  have hQ: (⋃n,I n)=univ:=by
    ext t
    simp only [mem_iUnion,mem_univ,iff_true]
    obtain ⟨n,hn⟩:=exists_nat_gt |t|
    exact ⟨n,abs_lt.mp (hn.trans (by linarith))⟩
  filter_upwards [hH,hM.quasiMeasurePreserving.tendsto_ae.eventually hH,hR]
    with x hx ln hO
  let μ:=law x
  let hv:=law (σ x)
  let η:=μ.map e
  let d:=(η (I 0))⁻¹
  let :IsFiniteMeasureOnCompacts μ:=hx.2.1
  have hS (V:Set ℝ) (hV:V∈𝓝 (0:ℝ)):0<μ V:=
    (mem_support_iff_forall 0).mp hx.2.2.2.1 V hV
  have hr:0<η (I 0):=by
    rw [show η (I 0)=μ (e⁻¹' I 0) from e.measurableEmbedding.map_apply _ _]
    have hV:IsOpen (e⁻¹' I 0):=isOpen_Ioo.preimage L.continuous
    have h0: (0:ℝ)∈e⁻¹' I 0:=by
      change a^2*0∈I 0
      rw [mul_zero,hl]
      exact ⟨by norm_num,by norm_num⟩
    exact hS _ (hV.mem_nhds h0)
  have hF:η (I 0)≠∞:=by
    rw [show η (I 0)=μ (e⁻¹' I 0) from e.measurableEmbedding.map_apply _ _]
    have hs:e⁻¹' I 0⊆L.symm '' Icc (-1:ℝ) 1:=by
      intro y hy
      refine ⟨L y,?_,L.symm_apply_apply y⟩
      exact Ioo_subset_Icc_self (hl▸hy)
    exact (lt_of_le_of_lt (measure_mono hs) ((isCompact_Icc.image L.symm.continuous).measure_lt_top)).ne
  refine ⟨d,ENNReal.inv_pos.mpr hF,ENNReal.inv_ne_top.mpr hr.ne',?_⟩
  have hY (n:ℕ):hv.restrict (I n)=(d•η).restrict (I n):=by
    obtain ⟨m,hm⟩:=exists_nat_gt ((n+1:ℝ)/a^2)
    have hJ: (n+1:ℝ)≤a^2*(m+1:ℝ):=by
      have H:=(div_le_iff₀ hu).mp (hm.le.trans (show (m:ℝ)≤ (m:ℝ)+1 by linarith))
      simpa only [mul_comm] using H
    obtain ⟨B,hB,q,hq,hK⟩:=hx.1 m
    let B':=B.bH p a ha b
    let q':=B.bO p a ha b q
    have lg:B'∈A:=hN hB
    have ll:B'.ay p q'=σ x:=by
      change B'.ay p q'=((diag2 a ha,b):a0 p)•x
      rw [B.jg p a ha b q,hq]
    have hX:b2 p B' q' (n+1:ℝ):=
      (Ioo_subset_Ioo (by linarith) (by linarith)).trans
        (B.j6 p a ha b q hK)
    let L₁:=aH p ν B q
    let L₂:=aH p ν B' q'
    have lf:L₂=L₁.map e:=hO ⟨B,hB⟩ q hq
    have hT:=hx.2.2.2.2 m B hB q hq hK
    have ht:=ln.2.2.2.2 n B' lg q' ll hX
    have hZ:e⁻¹' I n⊆I m:=by
      intro s hs
      change a^2*s∈I n at hs
      constructor
      · apply lt_of_mul_lt_mul_left _ hu.le
        calc
          a^2*(-(m+1:ℝ))=-(a^2*(m+1:ℝ)):=mul_neg _ _
          _≤-(n+1:ℝ):=neg_le_neg hJ
          _<a^2*s:=hs.1
      · apply lt_of_mul_lt_mul_left _ hu.le
        exact hs.2.trans_le hJ
    have hC (k:ℕ) (lj:k≤n):
        η.restrict (I k)=(L₁ (I 0))⁻¹•L₂.restrict (I k):=by
      have hs:e⁻¹' I k⊆I m:=(preimage_mono (ih lj)).trans hZ
      have he:=congrArg (fun m:Measure ℝ=>m.restrict (e⁻¹' I k)) hT
      change ((μ.restrict (I m)).restrict (e⁻¹' I k))=
        (((L₁ (Ioo (-1:ℝ) 1))⁻¹•L₁.restrict (I m)).restrict (e⁻¹' I k)) at he
      rw [←hl,Measure.restrict_restrict_of_subset hs,Measure.restrict_smul,
        Measure.restrict_restrict_of_subset hs] at he
      change (μ.map e).restrict (I k)=(L₁ (I 0))⁻¹•L₂.restrict (I k)
      rw [lf,e.restrict_map,e.restrict_map,he,Measure.map_smul]
    have hh:=congrArg (fun m:Measure ℝ=>m univ) (hC 0 (Nat.zero_le n))
    change η.restrict (I 0) univ=((L₁ (I 0))⁻¹•L₂.restrict (I 0)) univ at hh
    rw [Measure.restrict_apply_univ,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ] at hh
    have hE:L₂ (I 0)≠0:=by
      intro hz
      exact hr.ne' (by simp [hh,hz])
    have hU:d*(L₁ (I 0))⁻¹=(L₂ (I 0))⁻¹:=by
      change (η (I 0))⁻¹* (L₁ (I 0))⁻¹=_
      apply (ENNReal.mul_left_inj hE (measure_ne_top L₂ _)).mp
      rw [mul_assoc,←hh,ENNReal.inv_mul_cancel hr.ne' hF,
        ENNReal.inv_mul_cancel hE (measure_ne_top L₂ _)]
    change hv.restrict (I n)=(d•η).restrict (I n)
    change hv.restrict (I n)=(L₂ (Ioo (-1:ℝ) 1))⁻¹•L₂.restrict (I n) at ht
    rw [←hl] at ht
    rw [ht,Measure.restrict_smul,hC n le_rfl,smul_smul,hU]
  have lh:=Measure.restrict_iUnion_congr.2 hY
  rwa [hQ,Measure.restrict_univ,Measure.restrict_univ] at lh
private def du {Q J:Type*} (f:J→Q→Q) (S:Set Q):ℕ→Set Q
  | 0=>S
  | n+1=>du f S n∪⋃j,f j '' du f S n
private theorem jl {Q J:Type*} [Countable J]
    (f:J→Q→Q) {S:Set Q} (hS:S.Countable):
    ∃T:Set Q,T.Countable∧S⊆T∧∀j,MapsTo (f j) T T:=by
  let A:=du f S
  have hA (n:ℕ): (A n).Countable:=by
    induction n with
    | zero=>exact hS
    | succ n ih=>exact ih.union (Set.countable_iUnion fun j=>ih.image (f j))
  refine ⟨⋃n,A n,Set.countable_iUnion hA,subset_iUnion A 0,?_⟩
  intro j x hx
  obtain ⟨n,hn⟩:=mem_iUnion.mp hx
  refine mem_iUnion.mpr ⟨n+1,?_⟩
  change f j x∈A n∪⋃k,f k '' A n
  exact Or.inr (mem_iUnion.mpr ⟨j,⟨x,hn,rfl⟩⟩)
theorem dI
    (ν:ProbabilityMeasure (o p)) (hr:aJ p ν)
    {K:Set (o p)} (hK:IsCompact K) (hv: (ν:Measure (o p)) K=1)
    {hh:Set (ab p)} (hn:hh.Countable)
    {J:Type*} [Countable J] (a:J→ {r:ℝ//r≠0}) (b:J→SL(2,ℚ_[p]))
    (hz:∀j,MeasurePreserving (fun x:o p=>
      ((diag2 (a j).val (a j).property,b j):a0 p)•x) (ν:Measure _) ν):
    ∃ (A:Set (ab p)) (law:o p→Measure ℝ),A.Countable∧hh⊆A∧
      (∀ᵐ x∂(ν:Measure _),ax p A x∧ao p (ν:Measure _) A x (law x))∧
      (∀ᵐ x∂(ν:Measure _),∀j,∃d:ℝ≥0∞,0<d∧d≠∞∧
        law (((diag2 (a j).val (a j).property,b j):a0 p)•x)=
          d• (law x).map (fun r:ℝ=> (a j).val^2*r)):=by
  classical
  let μ:Measure (o p):=ν
  obtain ⟨S,hS,hu⟩:=iS p ν hr hK hv
  let f (j:J) (B:ab p):=B.bH p (a j).val (a j).property (b j)
  obtain ⟨A,hA,hSub,hl⟩:=jl f (hS.union hn)
  have hW:∀ᵐ x∂μ,ax p A x:=by
    filter_upwards [hu] with x hx n
    obtain ⟨B,hB,q,hq,ht⟩:=hx n
    exact ⟨B,hSub (Or.inl hB),q,hq,ht⟩
  let law (x:o p):Measure ℝ:=
    if h:∃η:Measure ℝ,ao p μ A x η then Classical.choose h else 0
  have hL:∀ᵐ x∂μ,ao p μ A x (law x):=by
    filter_upwards [gb p μ A hA hW] with x hx
    simpa only [law,dif_pos hx] using Classical.choose_spec hx
  have h0:=hW.and hL
  refine ⟨A,law,hA,fun _ h=>hSub (Or.inr h),h0,ae_all_iff.2 fun j=> ?_⟩
  exact gA p μ A hA law h0 (a j).val (a j).property (b j)
    (hz j) (hl j)
end a1
end
section
namespace a1
open av af a9
open Filter Function Matrix MeasureTheory Set
open Matrix.SpecialLinearGroup
open scoped ENNReal MatrixGroups
variable (p:ℕ) [Fact p.Prime]
private theorem dA:diag2 (1:ℝ) one_ne_zero=1:=by
  apply Subtype.ext
  rw [diag2_coe',coe_one,inv_one,Matrix.one_fin_two]
private theorem jD (n:ℕ) (x:o p):
    (fun y:o p=> ((1,aw p):a0 p)•y)^[n] x=
      ((1,aw p^n):a0 p)•x:=by
  induction n with
  | zero=>
    rw [Function.iterate_zero,id_eq,pow_zero]
    have h0: ((1,1):a0 p)=(1:a0 p):=rfl
    rw [h0,one_smul]
  | succ n ih=>
    rw [Function.iterate_succ_apply',ih,←mul_smul]
    congr 1
    exact Prod.ext (mul_one _) (pow_succ' _ _).symm
variable [MeasurableSpace (o p)] [BorelSpace (o p)]
variable [MeasurableSpace (a4 p)] [BorelSpace (a4 p)]
theorem gE
    (ν:ProbabilityMeasure (o p)) (h0:aJ p ν)
    {K:Set (o p)} (hK:IsCompact K) (hE: (ν:Measure (o p)) K=1)
    {hr:Set (ab p)} (hv:hr.Countable):
    ∃ (A:Set (ab p)) (law:o p→Measure ℝ),A.Countable∧hr⊆A∧
      (∀ᵐ x∂(ν:Measure _),ax p A x∧ao p (ν:Measure _) A x (law x))∧
      (∀ᵐ x∂(ν:Measure _),
        (∀n:ℕ,∃d:ℝ≥0∞,0<d∧d≠∞∧law (a2 p n•x)=
          d• (law x).map (fun r:ℝ=> ((Real.exp n)⁻¹)^2*r))∧
        ∀n:ℕ,law (((1,aw p^n):a0 p)•x)=law x):=by
  let μ:Measure (o p):=ν
  let a: (ℕ⊕ℕ)→ {r:ℝ//r≠0}:=Sum.elim
    (fun n=> ⟨(Real.exp n)⁻¹,inv_ne_zero (Real.exp_ne_zero _)⟩) (fun _=> ⟨1,one_ne_zero⟩)
  let b: (ℕ⊕ℕ)→SL(2,ℚ_[p]):=Sum.elim (fun _=>1) (fun n=>aw p^n)
  have ht:=cR p μ h0
  have hn (j:ℕ⊕ℕ):MeasurePreserving (fun x:o p=>
      ((diag2 (a j).val (a j).property,b j):a0 p)•x) μ μ:=by
    rcases j with n | n
    · exact bf p ν h0 ⟨(Real.exp n)⁻¹,inv_pos.mpr (Real.exp_pos _)⟩
    · have hz:=ht.iterate n
      have he: (fun y:o p=> ((1,aw p):a0 p)•y)^[n]=
          fun x:o p=> ((1,aw p^n):a0 p)•x:=
        funext (jD p n)
      rw [he] at hz
      change MeasurePreserving (fun x:o p=>
        ((diag2 (1:ℝ) one_ne_zero,aw p^n):a0 p)•x) μ μ
      rwa [dA]
  obtain ⟨A,law,hA,hSub,hh,hB⟩:=
    dI p ν h0 hK hE hv a b hn
  have hF (n:ℕ):=(hn (.inr n)).quasiMeasurePreserving.tendsto_ae.eventually hh
  have hC:∀ᵐ x∂μ,∀n:ℕ,ao p μ A (((1,aw p^n):a0 p)•x)
      (law (((1,aw p^n):a0 p)•x)):=by
    apply ae_all_iff.2
    intro n
    have H:=(hF n).mono fun _ h=>h.2
    simpa only [a,b,Sum.elim_inr,dA] using H
  refine ⟨A,law,hA,hSub,hh,?_⟩
  filter_upwards [hB,hh,hC] with x hx hX hu
  constructor
  · intro n
    exact hx (.inl n)
  · intro n
    obtain ⟨d,hd,hH,he⟩:=hx (.inr n)
    simp only [a,b,Sum.elim_inr,dA,one_pow,one_mul] at he
    change law (((1,aw p^n):a0 p)•x)=d• (law x).map id at he
    rw [Measure.map_id] at he
    have hl:=congrArg (fun m:Measure ℝ=>m (Ioo (-1:ℝ) 1)) he
    change law (((1,aw p^n):a0 p)•x) (Ioo (-1:ℝ) 1)=
      (d•law x) (Ioo (-1:ℝ) 1) at hl
    rw [(hu n).2.1,Measure.smul_apply,smul_eq_mul,hX.2.2.1,mul_one] at hl
    rwa [←hl,one_smul] at he
end a1
end
section
namespace a1
open av af a9
open Filter Function MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal
private theorem jT {R:ℝ} (hR:0<R):
    (fun t:ℝ=>R⁻¹*t)⁻¹' Ioo (-1:ℝ) 1=Ioo (-R) R:=by
  ext t
  change (-1<R⁻¹*t∧R⁻¹*t<1)↔-R<t∧t<R
  rw [←div_eq_inv_mul,lt_div_iff₀ hR,div_lt_iff₀ hR,neg_one_mul,one_mul]
private theorem kv {R:ℝ} (hR:0<R):
    (fun t:ℝ=>R⁻¹*t)⁻¹' ({0}:Set ℝ)={0}:=by
  ext t
  change R⁻¹*t=0↔t=0
  rw [mul_eq_zero,or_iff_right (inv_ne_zero hR.ne')]
theorem iP
    {X:Type*} [MeasurableSpace X] (ν:Measure X) [IsFiniteMeasure ν]
    (law:X→Measure ℝ) (F:ℕ→X→X) (hF:∀n,MeasurePreserving (F n) ν ν)
    (R:ℕ→ℝ) (hR:∀n,1≤R n) (ht:Monotone R)
    (hO: (⋃n,Ioo (-(R n)) (R n))=univ)
    (hh:∀ᵐ x∂ν,law x (Ioo (-1:ℝ) 1)=1)
    (hz:∀ᵐ x∂ν,∀n:ℕ,∃d:ℝ≥0∞,0<d∧d≠∞∧
      law (F n x)=d• (law x).map (fun r:ℝ=> (R n)⁻¹*r))
    (hu:AEMeasurable (fun x=>law x {0}) ν):
    ∀ᵐ x∂ν,law x {0}≠0→law x univ=1:=by
  let W:=Ioo (-1:ℝ) 1
  let I (n:ℕ):=Ioo (-(R n)) (R n)
  let a (x:X):=law x ({0}:Set ℝ)
  let S (n:ℕ) (r:ℝ):=(R n)⁻¹*r
  have hE (n:ℕ):Measurable (S n):=measurable_const.mul measurable_id
  have hC (n:ℕ):0<R n:=zero_lt_one.trans_le (hR n)
  have hT (n:ℕ):W⊆I n:=Ioo_subset_Ioo (neg_le_neg (hR n)) (hR n)
  have hK: ({0}:Set ℝ)⊆W:=singleton_subset_iff.mpr ⟨neg_one_lt_zero,zero_lt_one⟩
  have hr:∀ᵐ x∂ν,a x≤1:=
    hh.mono fun x hx=> (measure_mono hK).trans_eq hx
  have hn:∀ᵐ x∂ν,∀n,law (F n x) W=1:=ae_all_iff.2
    fun n=> (hF n).quasiMeasurePreserving.tendsto_ae.eventually hh
  have hv (x:X) (n:ℕ) (d:ℝ≥0∞)
      (hd:law (F n x)=d• (law x).map (S n)):
      law (F n x) W=d*law x (I n)∧a (F n x)=d*a x:=by
    constructor
    · rw [hd,Measure.smul_apply,smul_eq_mul,Measure.map_apply (hE n) measurableSet_Ioo,
        jT (hC n)]
    · change law (F n x) ({0}:Set ℝ)=d*law x {0}
      rw [hd,Measure.smul_apply,smul_eq_mul,Measure.map_apply (hE n) (measurableSet_singleton 0),
        kv (hC n)]
  have hX (n:ℕ):a∘F n≤ᵐ[ν] a:=by
    filter_upwards [hz,hh,hn] with x hx hA hB
    obtain ⟨d,_,_,hd⟩:=hx n
    obtain ⟨hW,h0⟩:=hv x n d hd
    have hY:1≤law x (I n):=hA.symm.trans_le (measure_mono (hT n))
    have hl:d≤1:=calc
      d=d*1:=(mul_one d).symm
      _≤d*law x (I n):=by gcongr
      _=1:=hW.symm.trans (hB n)
    change a (F n x)≤a x
    rw [h0]
    exact mul_le_of_le_one_left' hl
  have hN (n:ℕ):a∘F n=ᵐ[ν] a:=by
    have hComp:lintegral ν (a∘F n)=∫⁻ x,a x∂ν:=by
      have hA:AEMeasurable a (ν.map (F n)):=(hF n).map_eq.symm▸hu
      simpa only [(hF n).map_eq] using lintegral_comp' hA (hF n).measurable.aemeasurable
    apply ae_eq_of_ae_le_of_lintegral_le (hX n) _ hu hComp.symm.le
    rw [hComp]
    exact ((lintegral_mono_ae hr).trans_lt (lintegral_const_lt_top ENNReal.one_ne_top)).ne
  have hJ:∀ᵐ x∂ν,∀n,a (F n x)=a x:=ae_all_iff.2 hN
  filter_upwards [hz,hn,hJ,hr] with x hx hB hV hM
  intro ha
  have hU:a x≠∞:=ne_top_of_le_ne_top ENNReal.one_ne_top hM
  have hl (n:ℕ):law x (I n)=1:=by
    obtain ⟨d,_,_,hd⟩:=hx n
    obtain ⟨hW,h0⟩:=hv x n d hd
    have hS:d*a x=1*a x:=by rw [←h0,hV n,one_mul]
    have hD:d=1:=(ENNReal.mul_left_inj ha hU).mp hS
    rwa [hD,one_mul,hB n,eq_comm] at hW
  have hQ:Monotone I:=fun m n hH=>
    Ioo_subset_Ioo (neg_le_neg (ht hH)) (ht hH)
  rw [←hO,hQ.measure_iUnion]
  simp only [hl,iSup_const]
variable (p:ℕ) [Fact p.Prime]
variable [MeasurableSpace (o p)] [BorelSpace (o p)]
variable [MeasurableSpace (a4 p)] [BorelSpace (a4 p)]
theorem gB
    (ν:ProbabilityMeasure (o p)) (hv:aJ p ν)
    (A:Set (ab p)) (hA:A.Countable)
    (law:o p→Measure ℝ)
    (hh:∀ᵐ x∂(ν:Measure (o p)),ax p A x∧
      ao p (ν:Measure (o p)) A x (law x))
    (hC:∀ᵐ x∂(ν:Measure (o p)),∀n:ℕ,∃d:ℝ≥0∞,0<d∧d≠∞∧
      law (a2 p n•x)=d• (law x).map (fun r:ℝ=> ((Real.exp n)⁻¹)^2*r)):
    ∀ᵐ x∂(ν:Measure (o p)),law x univ=∞→law x {0}=0:=by
  let μ:Measure (o p):=ν
  let F (n:ℕ) (x:o p):=a2 p n•x
  let R (n:ℕ):=(Real.exp n)^2
  have hR (n:ℕ):1≤R n:=by
    have h0:1≤Real.exp (n:ℝ):=(Real.one_le_exp_iff).mpr (Nat.cast_nonneg n)
    calc
      1≤Real.exp (n:ℝ):=h0
      _≤R n:=le_self_pow₀ h0 (by decide)
  have hr:Monotone R:=by
    intro m n hH
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (Nat.cast_le.mpr hH)) _
  have hl: (⋃n,Ioo (-(R n)) (R n))=univ:=by
    rw [iUnion_eq_univ_iff]
    intro t
    obtain ⟨n,hn⟩:=exists_nat_ge |t|
    have h0:1≤Real.exp (n:ℝ):=(Real.one_le_exp_iff).mpr (Nat.cast_nonneg n)
    have ht: |t| <R n:=calc
      |t| ≤ (n:ℝ):=hn
      _< (n:ℝ)+1:=lt_add_one _
      _≤Real.exp (n:ℝ):=Real.add_one_le_exp _
      _≤R n:=le_self_pow₀ h0 (by decide)
    exact ⟨n,lt_of_lt_of_le (neg_lt_neg ht) (neg_abs_le t),(le_abs_self t).trans_lt ht⟩
  have hF (n:ℕ):MeasurePreserving (F n) μ μ:=
    bf p ν hv
      ⟨(Real.exp n)⁻¹,inv_pos.mpr (Real.exp_pos _)⟩
  have hB:∀ᵐ x∂μ,law x (Ioo (-1:ℝ) 1)=1:=
    hh.mono fun _ hx=>hx.2.2.1
  have hu:AEMeasurable (fun x=>law x {0}) μ:=
    bZ p μ A hA law hh
    (measurableSet_singleton (0:ℝ))
  have hz:∀ᵐ x∂μ,∀n:ℕ,∃d:ℝ≥0∞,0<d∧d≠∞∧
      law (F n x)=d• (law x).map (fun r:ℝ=> (R n)⁻¹*r):=by
    simpa only [F,R,←inv_pow] using hC
  have H:=iP μ law F hF R hR hr hl hB hz hu
  refine H.mono (fun x hx hE=>by_contra fun ha=> ?_)
  exact ENNReal.top_ne_one (hE.symm.trans (hx ha))
end a1
end
section
namespace a1
open af a9
open Filter Function MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal
noncomputable def bP (n:ℕ):ℝ:=((n:ℝ)+2)⁻¹
theorem cy (n:ℕ):0<bP n:=by
  have :0≤ (n:ℝ):=Nat.cast_nonneg n
  exact inv_pos.mpr (by positivity)
private theorem kP (n:ℕ):bP n<1:=by
  have :0≤ (n:ℝ):=Nat.cast_nonneg n
  exact inv_lt_one_of_one_lt₀ (by linarith)
private theorem fb:Antitone bP:=by
  intro i j hij
  have h0: (i:ℝ)≤ (j:ℝ):=Nat.cast_le.mpr hij
  have hi:0≤ (i:ℝ):=Nat.cast_nonneg i
  have hj:0≤ (j:ℝ):=hi.trans h0
  exact (inv_le_inv₀ (by positivity :0< (j:ℝ)+2) (by positivity :0< (i:ℝ)+2)).mpr
    (by linarith)
noncomputable def cp (n:ℕ):Set ℝ:=
  Icc (-bP n) (bP n)
theorem d0:Antitone cp:=
  fun _ _ h=>Icc_subset_Icc (neg_le_neg (fb h)) (fb h)
theorem ew: (⋂n,cp n)=({0}:Set ℝ):=by
  ext t
  constructor
  · intro ht
    change t=0
    by_contra h0
    obtain ⟨n,hn,hr⟩:=Real.exists_nat_pos_inv_lt (abs_pos.mpr h0)
    have hl:0< (n:ℝ):=Nat.cast_pos.mpr hn
    have hh:bP n< |t| :=
      ((inv_le_inv₀ (by positivity :0< (n:ℝ)+2) hl).mpr
        (by linarith : (n:ℝ)≤ (n:ℝ)+2)).trans_lt hr
    have hIn:=mem_iInter.mp ht n
    exact (not_le_of_gt hh) (abs_le.mpr hIn)
  · rintro rfl
    exact mem_iInter.mpr fun n=> ⟨neg_nonpos.mpr (cy n).le,
      (cy n).le⟩
theorem ix
    {X:Type*} [MeasurableSpace X] (ν:Measure X) [IsFiniteMeasure ν]
    (law:X→Measure ℝ)
    (hu:∀s:Set ℝ,MeasurableSet s→AEMeasurable (fun x=>law x s) ν)
    (hA:∀ᵐ x∂ν,IsFiniteMeasureOnCompacts (law x)∧law x ({0}:Set ℝ)=0)
    {b ε:ℝ≥0∞} (hb:0<b) (hε:0<ε):
    ∃r:ℝ,0<r∧r<1∧ν {x | b≤law x (Icc (-r) r)}<ε:=by
  let B (n:ℕ):={x | b≤law x (cp n)}
  have hB (n:ℕ):NullMeasurableSet (B n) ν:=
    (hu _ measurableSet_Icc).nullMeasurableSet_preimage measurableSet_Ici
  have ht:Antitone B:=fun i j hij _ h=>
    h.trans (measure_mono (d0 hij))
  have hl:ν (⋂n,B n)=0:=by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hA] with x hx
    have hC:IsFiniteMeasureOnCompacts (law x):=hx.1
    have hh:=(d0.measure_iInter
      (μ:=law x) (fun _=>measurableSet_Icc.nullMeasurableSet)
      ⟨0,isCompact_Icc.measure_lt_top.ne⟩)
    rw [ew,hx.2] at hh
    intro hz
    have hr:∀n:ℕ,x∈B n:=mem_iInter.mp hz
    have h0:b≤⨅n,law x (cp n):=le_iInf fun n=>hr n
    exact (not_le_of_gt hb) (hh▸h0)
  rw [ht.measure_iInter hB ⟨0,measure_ne_top ν _⟩] at hl
  have hv:∃n,ν (B n)<ε:=by
    by_contra! hContra
    have h0:ε≤⨅n,ν (B n):=le_iInf hContra
    exact (not_le_of_gt hε) (hl▸h0)
  obtain ⟨n,hn⟩:=hv
  exact ⟨bP n,cy n,kP n,hn⟩
theorem h5
    {X:Type*} [MeasurableSpace X] (ν:Measure X) [IsFiniteMeasure ν]
    (law:X→Measure ℝ)
    (hn:∀s:Set ℝ,MeasurableSet s→AEMeasurable (fun x=>law x s) ν)
    (h0:∀ᵐ x∂ν,IsFiniteMeasureOnCompacts (law x)∧
      law x ({0}:Set ℝ)=0∧law x (Ioo (-1:ℝ) 1)=1)
    {ε:ℝ≥0∞} (hε:0<ε):
    ∃r:ℝ,0<r∧r<1∧ν {x | law x (Icc (-1:ℝ) 1)≤2*law x (Icc (-r) r)}<ε:=by
  obtain ⟨r,hr,hu,hl⟩:=
    ix ν law hn (h0.mono fun _ hx=> ⟨hx.1,hx.2.1⟩)
      (ENNReal.half_pos (a:=1) one_ne_zero) hε
  refine ⟨r,hr,hu,lt_of_le_of_lt (measure_mono_ae ?_) hl⟩
  filter_upwards [h0] with x hx hv
  change 1/2≤law x (Icc (-r) r)
  have ht:1≤law x (Icc (-1:ℝ) 1):=
    hx.2.2.symm.trans_le (measure_mono Ioo_subset_Icc_self)
  have hh: (1:ℝ≥0∞)≤2*law x (Icc (-r) r):=ht.trans hv
  rw [mul_comm] at hh
  exact (ENNReal.div_le_iff (by norm_num) (by norm_num)).2 hh
end a1
end
section
namespace a1
open af a9
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal
private theorem jb {X:Type*} [MeasurableSpace X]
    (I:ℕ→Set X) (hI:Monotone I) (hr: (⋃n,I n)=univ)
    {μ ξ:Measure X} (ht:ξ (I 0)=1)
    (hl:∀n:ℕ,∃d:ℝ≥0∞,0<d∧d≠∞∧ξ.restrict (I n)=d•μ.restrict (I n)):
    ∃d:ℝ≥0∞,0<d∧d≠∞∧ξ=d•μ:=by
  have hh (n:ℕ) {d:ℝ≥0∞} (heq:ξ.restrict (I n)=d•μ.restrict (I n)):
      d=(μ (I 0))⁻¹:=by
    have H:=congrArg (fun m:Measure X=>m (I 0)) heq
    change (ξ.restrict (I n)) (I 0)=(d•μ.restrict (I n)) (I 0) at H
    rw [Measure.restrict_eq_self _ (hI (Nat.zero_le n)),ht,
      Measure.smul_apply,smul_eq_mul,Measure.restrict_eq_self _ (hI (Nat.zero_le n))] at H
    exact ENNReal.eq_inv_of_mul_eq_one_left H.symm
  obtain ⟨d,hd,hv,h0⟩:=hl 0
  let r:=(μ (I 0))⁻¹
  have hn:d=r:=hh 0 h0
  refine ⟨r,hn▸hd,hn▸hv,?_⟩
  have hu:ξ.restrict (⋃n,I n)=(r•μ).restrict (⋃n,I n):=by
    apply Measure.restrict_iUnion_congr.2
    intro n
    obtain ⟨c,_,_,hc⟩:=hl n
    rw [Measure.restrict_smul]
    change ξ.restrict (I n)=(μ (I 0))⁻¹•μ.restrict (I n)
    rw [←hh n hc]
    exact hc
  rwa [hr,Measure.restrict_univ,Measure.restrict_univ] at hu
private theorem e7 {X:Type*} [MeasurableSpace X]
    {μ η:Measure X} {E I:Set X} (hE:E⊆I) (hh:μ E=1)
    (h0:μ.restrict I=(η E)⁻¹•η.restrict I):η E≠0:=by
  intro hl
  have h:=congrArg (fun m:Measure X=>m E) h0
  change (μ.restrict I) E=((η E)⁻¹•η.restrict I) E at h
  rw [Measure.restrict_eq_self _ hE,hh,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_eq_self _ hE,hl,mul_zero] at h
  exact one_ne_zero h
variable (p:ℕ) [Fact p.Prime]
variable [MeasurableSpace (o p)]
variable [MeasurableSpace (a4 p)]
theorem en (ν:Measure (o p)) [IsFiniteMeasure ν]
    (A:Set (ab p)) {x:o p} (s:ℝ)
    (hQ:ax p A x) {μ ξ:Measure ℝ}
    (hC:ao p ν A x μ)
    (hh:ao p ν A (a5 p s•x) ξ):
    ∃d:ℝ≥0∞,0<d∧d≠∞∧ξ=d•μ.map (fun t:ℝ=>t-s):=by
  let I (n:ℕ):=Ioo (-(n+1:ℝ)) (n+1:ℝ)
  let E:=Ioo (-1:ℝ) 1
  have hz:I 0=E:=by simp [I,E]
  have hv:Monotone I:=by
    intro n m hT
    have H: (n:ℝ)+1≤ (m:ℝ)+1:=by exact_mod_cast Nat.succ_le_succ hT
    exact Ioo_subset_Ioo (neg_le_neg H) H
  have hH: (⋃n,I n)=univ:=by
    ext t
    simp only [mem_iUnion,mem_univ,iff_true]
    obtain ⟨n,hn⟩:=exists_nat_gt |t|
    exact ⟨n,abs_lt.mp (hn.trans (by linarith))⟩
  let e:=(Homeomorph.subRight s).toMeasurableEquiv
  have hO:ξ (I 0)=1:=hz.symm▸hh.2.1
  apply jb I hv hH hO
  intro n
  obtain ⟨m,hm⟩:=exists_nat_gt ((n+1:ℝ)+|s|)
  obtain ⟨B,hB,q,hq,h0⟩:=hQ m
  have hU: (n+1:ℝ)≤ (m+1:ℝ):=by linarith [abs_nonneg s]
  have hN:q.val.2+s∈B.longitudinal:=h0
    ⟨by linarith [neg_abs_le s],by linarith [le_abs_self s]⟩
  let q':B.domain p:=⟨(q.val.1,q.val.2+s),q.property.1,hN⟩
  have hK:B.ay p q'=a5 p s•x:=by
    rw [←hq]
    exact (cW p B.center q.val.1 q.val.2 s).symm
  have hM:b2 p B q' (n+1:ℝ):=by
    intro t ht
    have hL:q.val.2+s-(n+1:ℝ)<t:=ht.1
    have hR:t<q.val.2+s+(n+1:ℝ):=ht.2
    exact h0 ⟨by linarith [neg_abs_le s],by linarith [le_abs_self s]⟩
  let L:=aH p ν B q
  let L':=aH p ν B q'
  have hJ:L'=L.map e:=gX
    (aG p ν B.center B.transverse B.longitudinal) q.val.1 q.val.2 s
  have hl:μ.restrict (I m)=(L E)⁻¹•L.restrict (I m):=hC.2.2.2 m B hB q hq h0
  have hr:ξ.restrict (I n)=(L' E)⁻¹•L'.restrict (I n):=hh.2.2.2 n B hB q' hK hM
  have hE (k:ℕ):E⊆I k:=by rw [←hz];exact hv (Nat.zero_le k)
  have hA:=e7 (hE m) hC.2.1 hl
  have hS:=e7 (hE n) hh.2.1 hr
  have hu:e⁻¹' I n⊆I m:=by
    intro t ht
    change t-s∈I n at ht
    exact ⟨by linarith [ht.1,neg_abs_le s],by linarith [ht.2,le_abs_self s]⟩
  have hF: (μ.map e).restrict (I n)=(L E)⁻¹•L'.restrict (I n):=by
    have he:=congrArg (fun η:Measure ℝ=>η.restrict (e⁻¹' I n)) hl
    rw [Measure.restrict_restrict_of_subset hu,Measure.restrict_smul,
      Measure.restrict_restrict_of_subset hu] at he
    rw [hJ,e.restrict_map,e.restrict_map,he,Measure.map_smul]
  let c:=(L' E)⁻¹*L E
  refine ⟨c,ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) hA,
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hS) (measure_ne_top _ _),?_⟩
  change ξ.restrict (I n)=c• (μ.map e).restrict (I n)
  rw [hr,hF,smul_smul]
  have hc:c*(L E)⁻¹=(L' E)⁻¹:=by
    change ((L' E)⁻¹*L E)* (L E)⁻¹=_
    rw [mul_assoc,ENNReal.mul_inv_cancel hA (measure_ne_top _ _),mul_one]
  rw [hc]
end a1
end
section
namespace a1
open av af a9
open Filter Function MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal
private theorem jE {R:ℝ} (hR:0<R) (r:ℝ):
    (fun s:ℝ=>R⁻¹*s)⁻¹' Icc (-r) r=Icc (-(R*r)) (R*r):=by
  ext t
  change (-r≤R⁻¹*t∧R⁻¹*t≤r)↔-(R*r)≤t∧t≤R*r
  rw [←div_eq_inv_mul,le_div_iff₀ hR,div_le_iff₀ hR,neg_mul]
  rw [mul_comm r R]
private theorem h9
    {X:Type*} [MeasurableSpace X] (ν:Measure X) [IsFiniteMeasure ν]
    (law:X→Measure ℝ) (F:ℕ→X→X) (hF:∀n,MeasurePreserving (F n) ν ν)
    (R:ℕ→ℝ) (hR:∀n,1≤R n) (ht:Monotone R)
    (hM: (⋃n,Ioo (-(R n)) (R n))=univ)
    (hT:∀ᵐ x∂ν,law x (Ioo (-1:ℝ) 1)=1)
    (hB:∀ᵐ x∂ν,∀n:ℕ,∃d:ℝ≥0∞,0<d∧d≠∞∧
      law (F n x)=d• (law x).map (fun r:ℝ=> (R n)⁻¹*r))
    (hu:∀s:Set ℝ,MeasurableSet s→AEMeasurable (fun x=>law x s) ν)
    {r:ℝ} (hr:0<r):
    ∀ᵐ x∂ν,law x univ≠∞→law x (Icc (-r) r)=law x univ:=by
  let W:=Icc (-r) r
  let I (n:ℕ):=Icc (-(R n*r)) (R n*r)
  let a (x:X):=law x W/law x univ
  let S (n:ℕ) (s:ℝ):=(R n)⁻¹*s
  have hC (n:ℕ):Measurable (S n):=measurable_const.mul measurable_id
  have lf (n:ℕ):0<R n:=zero_lt_one.trans_le (hR n)
  have hZ (n:ℕ):W⊆I n:=by
    have hl:=mul_le_mul_of_nonneg_right (hR n) hr.le
    rw [one_mul] at hl
    exact Icc_subset_Icc (neg_le_neg hl) hl
  have hK (x:X):a x≤1:=
    (ENNReal.div_le_div_right (measure_mono (subset_univ W)) _).trans ENNReal.div_self_le_one
  have hz:AEMeasurable a ν:=(hu W measurableSet_Icc).div (hu _ MeasurableSet.univ)
  have hv (x:X) (n:ℕ) (d:ℝ≥0∞) (h0:d≠0) (hh:d≠∞)
      (hd:law (F n x)=d• (law x).map (S n)):
      a (F n x)=law x (I n)/law x univ:=by
    have hW:law (F n x) W=d*law x (I n):=by
      rw [hd,Measure.smul_apply,smul_eq_mul,Measure.map_apply (hC n) measurableSet_Icc,
        jE (lf n)]
    have hO:law (F n x) univ=d*law x univ:=by
      rw [hd,Measure.smul_apply,smul_eq_mul,Measure.map_apply (hC n) MeasurableSet.univ,preimage_univ]
    change law (F n x) W/law (F n x) univ=_
    rw [hW,hO,ENNReal.mul_div_mul_left _ _ h0 hh]
  have ih (n:ℕ):a≤ᵐ[ν] a∘F n:=by
    filter_upwards [hB] with x hx
    obtain ⟨d,h0,hh,hd⟩:=hx n
    change a x≤a (F n x)
    rw [hv x n d h0.ne' hh hd]
    exact ENNReal.div_le_div_right (measure_mono (hZ n)) _
  have hJ (n:ℕ):a=ᵐ[ν] a∘F n:=by
    have hComp:lintegral ν (a∘F n)=∫⁻ x,a x∂ν:=by
      have hA:AEMeasurable a (ν.map (F n)):=(hF n).map_eq.symm▸hz
      simpa only [(hF n).map_eq] using lintegral_comp' hA (hF n).measurable.aemeasurable
    apply ae_eq_of_ae_le_of_lintegral_le (ih n) _
      (hz.comp_quasiMeasurePreserving (hF n).quasiMeasurePreserving) hComp.le
    exact ((lintegral_mono hK).trans_lt (lintegral_const_lt_top ENNReal.one_ne_top)).ne
  have hH:∀ᵐ x∂ν,∀n,a x=a (F n x):=ae_all_iff.2 hJ
  filter_upwards [hB,hT,hH] with x hx hX hN
  intro hV
  have hPos:law x univ≠0:=by
    have H:1≤law x univ:=hX.symm.trans_le (measure_mono (subset_univ _))
    exact (zero_lt_one.trans_le H).ne'
  have hQ (n:ℕ):law x (I n)=law x W:=by
    obtain ⟨d,h0,hh,hd⟩:=hx n
    have h:=(hv x n d h0.ne' hh hd).symm.trans (hN n).symm
    exact (ENNReal.mul_left_inj (ENNReal.inv_ne_zero.mpr hV) (ENNReal.inv_ne_top.mpr hPos)).mp h
  have hS:Monotone I:=fun m n hE=>
    Icc_subset_Icc (neg_le_neg (mul_le_mul_of_nonneg_right (ht hE) hr.le))
      (mul_le_mul_of_nonneg_right (ht hE) hr.le)
  have hY: (⋃n,I n)=univ:=by
    rw [iUnion_eq_univ_iff]
    intro t
    obtain ⟨n,hn⟩:=iUnion_eq_univ_iff.mp hM (t/r)
    have hL:-(R n)<t/r:=hn.1
    have hU:t/r<R n:=hn.2
    refine ⟨n,?_,((div_lt_iff₀ hr).mp hU).le⟩
    simpa only [neg_mul] using ((lt_div_iff₀ hr).mp hL).le
  change law x W=law x univ
  rw [←hY,hS.measure_iUnion]
  simp only [hQ,iSup_const]
theorem fT
    {X:Type*} [MeasurableSpace X] (ν:Measure X) [IsFiniteMeasure ν]
    (law:X→Measure ℝ) (F:ℕ→X→X) (hF:∀n,MeasurePreserving (F n) ν ν)
    (R:ℕ→ℝ) (hR:∀n,1≤R n) (hv:Monotone R)
    (hu: (⋃n,Ioo (-(R n)) (R n))=univ)
    (hr:∀ᵐ x∂ν,law x (Ioo (-1:ℝ) 1)=1)
    (hH:∀ᵐ x∂ν,∀n:ℕ,∃d:ℝ≥0∞,0<d∧d≠∞∧
      law (F n x)=d• (law x).map (fun r:ℝ=> (R n)⁻¹*r))
    (hC:∀s:Set ℝ,MeasurableSet s→AEMeasurable (fun x=>law x s) ν):
    ∀ᵐ x∂ν,law x univ≠∞→law x=Measure.dirac 0:=by
  have hz:∀ᵐ x∂ν,∀n:ℕ,law x univ≠∞→
      law x (cp n)=law x univ:=by
    apply ae_all_iff.2
    intro n
    exact h9 ν law F hF R hR hv hu hr hH hC
      (cy n)
  filter_upwards [hr,hz] with x hx ht
  intro h0
  have hn:=(d0.measure_iInter (μ:=law x)
    (fun _=>measurableSet_Icc.nullMeasurableSet) ⟨0,ht 0 h0▸h0⟩)
  rw [ew] at hn
  have hh:law x ({0}:Set ℝ)=law x univ:=by
    simpa only [fun n=>ht n h0,iInf_const] using hn
  have hJ:law x ({0}:Set ℝ)=1:=by
    have hA:=measure_mono (μ:=law x) (show ({0}:Set ℝ)⊆Ioo (-1:ℝ) 1 by
      exact singleton_subset_iff.mpr ⟨neg_one_lt_zero,zero_lt_one⟩)
    have hB:=measure_mono (μ:=law x) (subset_univ (Ioo (-1:ℝ) 1))
    exact (hA.trans_eq hx).antisymm (hx.symm.trans_le (hB.trans_eq hh.symm))
  have hE:law x ({0}:Set ℝ)ᶜ=0:=by
    rw [measure_compl (measurableSet_singleton _) (hh.symm▸h0),hh,tsub_self]
  have hl: (law x).restrict ({0}:Set ℝ)=law x:=
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hE)
  rw [Measure.restrict_singleton,hJ,one_smul] at hl
  exact hl.symm
variable (p:ℕ) [Fact p.Prime]
variable [MeasurableSpace (o p)] [BorelSpace (o p)]
variable [MeasurableSpace (a4 p)] [BorelSpace (a4 p)]
theorem ib
    (ν:ProbabilityMeasure (o p)) (hu:aJ p ν)
    (A:Set (ab p)) (hA:A.Countable)
    (law:o p→Measure ℝ)
    (hh:∀ᵐ x∂(ν:Measure (o p)),ax p A x∧
      ao p (ν:Measure (o p)) A x (law x))
    (hB:∀ᵐ x∂(ν:Measure (o p)),∀n:ℕ,∃d:ℝ≥0∞,0<d∧d≠∞∧
      law (a2 p n•x)=d• (law x).map (fun r:ℝ=> ((Real.exp n)⁻¹)^2*r)):
    ∀ᵐ x∂(ν:Measure (o p)),law x univ≠∞→law x=Measure.dirac 0:=by
  let μ:Measure (o p):=ν
  let F (n:ℕ) (x:o p):=a2 p n•x
  let R (n:ℕ):=(Real.exp n)^2
  have hR (n:ℕ):1≤R n:=by
    have h0:1≤Real.exp (n:ℝ):=Real.one_le_exp_iff.mpr (Nat.cast_nonneg n)
    exact h0.trans (le_self_pow₀ h0 (by decide))
  have hr:Monotone R:=by
    intro m n hC
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (Nat.cast_le.mpr hC)) _
  have hl: (⋃n,Ioo (-(R n)) (R n))=univ:=by
    rw [iUnion_eq_univ_iff]
    intro t
    obtain ⟨n,hn⟩:=exists_nat_ge |t|
    have h0:1≤Real.exp (n:ℝ):=Real.one_le_exp_iff.mpr (Nat.cast_nonneg n)
    have ht: |t| <R n:=calc
      |t| ≤ (n:ℝ):=hn
      _< (n:ℝ)+1:=lt_add_one _
      _≤Real.exp (n:ℝ):=Real.add_one_le_exp _
      _≤R n:=le_self_pow₀ h0 (by decide)
    exact ⟨n,lt_of_lt_of_le (neg_lt_neg ht) (neg_abs_le t),(le_abs_self t).trans_lt ht⟩
  have hF (n:ℕ):MeasurePreserving (F n) μ μ:=
    bf p ν hu
      ⟨(Real.exp n)⁻¹,inv_pos.mpr (Real.exp_pos _)⟩
  have hz:∀ᵐ x∂μ,law x (Ioo (-1:ℝ) 1)=1:=hh.mono fun _ hx=>hx.2.2.1
  have hv:∀ᵐ x∂μ,∀n:ℕ,∃d:ℝ≥0∞,0<d∧d≠∞∧
      law (F n x)=d• (law x).map (fun r:ℝ=> (R n)⁻¹*r):=by
    simpa only [F,R,←inv_pow] using hB
  exact fT μ law F hF R hR hr hl hz hv
    (fun _ hs=>bZ p μ A hA law hh hs)
omit [BorelSpace (o p)] [BorelSpace (a4 p)] in
theorem ij
    (ν:Measure (o p)) [IsFiniteMeasure ν] (A:Set (ab p))
    (x:o p) (s:ℝ) (hn:ax p A x)
    (hx:ao p ν A x (.dirac 0))
    (hy:ao p ν A (a5 p s•x) (.dirac 0)):
    s=0:=by
  obtain ⟨d,hr,ht,he⟩:=en p ν A s hn hx hy
  have h0:Measurable (fun t:ℝ=>t-s):=measurable_id.sub_const _
  have hh: (Measure.dirac (0:ℝ)).map (fun t:ℝ=>t-s)=Measure.dirac (-s):=by
    simpa only [zero_sub] using Measure.map_dirac' h0 (0:ℝ)
  rw [hh] at he
  by_contra hs
  have H:=congrArg (fun μ:Measure ℝ=>μ ({0}:Set ℝ)) he
  change Measure.dirac (0:ℝ) {0}=(d•Measure.dirac (-s)) {0} at H
  rw [Measure.smul_apply,smul_eq_mul] at H
  have hl:-s∉ ({0}:Set ℝ):=by simp [hs]
  rw [Measure.dirac_apply' _ (measurableSet_singleton _),Measure.dirac_apply' _ (measurableSet_singleton _),
    indicator_of_mem (mem_singleton _),indicator_of_notMem hl,mul_zero] at H
  exact one_ne_zero H
end a1
end
section
namespace a1
open af a9
open Matrix MeasureTheory Set Topology
open Matrix.SpecialLinearGroup
open scoped Matrix MatrixGroups ENNReal
variable (p:ℕ) [Fact p.Prime]
def bg (g:a0 p):ℝ×ℝ×SL(2,ℚ_[p]):=
  (g.1 1 0,g.1 1 1,g.2)
theorem dW:Continuous (bg p):=by
  have h0:Continuous (fun g:a0 p=>g.1.val):=
    continuous_subtype_val.comp continuous_fst
  exact ((_root_.continuous_apply (0:Fin 2)).comp ((_root_.continuous_apply (1:Fin 2)).comp h0)).prodMk
    (((_root_.continuous_apply (1:Fin 2)).comp ((_root_.continuous_apply (1:Fin 2)).comp h0)).prodMk continuous_snd)
theorem dG
    {g:a0 p} (hg:bg p g=(0,1,1)):
    g=a5 p (g.1 0 1):=by
  have h0:g.1 1 0=0:=congrArg Prod.fst hg
  have hh:g.1 1 1=1:=congrArg (Prod.fst∘Prod.snd) hg
  have hP:g.2=1:=congrArg (Prod.snd∘Prod.snd) hg
  have hl:g.1 0 0=1:=by
    have h:=g.1.prop
    rw [Matrix.det_fin_two] at h
    simpa only [h0,hh,mul_one,mul_zero,sub_zero] using h
  apply Prod.ext
  · apply Subtype.ext
    change g.1.val=Matrix.transvection (0:Fin 2) 1 (g.1 0 1)
    ext i j
    fin_cases i<;>fin_cases j<;>simp [Matrix.transvection,Matrix.single,hl,h0,hh]
  · exact hP
variable [MeasurableSpace (o p)]
variable [MeasurableSpace (a4 p)]
theorem g8
    (ν:Measure (o p)) [IsFiniteMeasure ν] (A:Set (ab p))
    {L:Set (o p)} (hL:IsCompact L)
    (h0:∀x∈L,ax p A x∧ao p ν A x (.dirac 0))
    {H U:Set (a0 p)} (hH:IsCompact H) (hU:IsOpen U) (hz:1∈U):
    ∃V:Set (ℝ×ℝ×SL(2,ℚ_[p])),IsOpen V∧ (0,1,1)∈V∧
      ∀x∈L,∀g∈H,g•x∈L→bg p g∈V→ g∈U:=by
  have :T2Space (o p):=sliceQuotient_t2SpaceHH2 p
  let C:Set (o p×a0 p):=
    (L×ˢ H)∩ {z | z.2∉U∧z.2•z.1∈L}
  have hC:IsCompact C:=
    (hL.prod hH).inter_right
      ((hU.isClosed_compl.preimage continuous_snd).inter
        (hL.isClosed.preimage (continuous_snd.smul continuous_fst)))
  let F (z:o p×a0 p):=bg p z.2
  have hF:Continuous F:=(dW p).comp continuous_snd
  have hr:IsClosed (F '' C):=(hC.image hF).isClosed
  have hv: (0,1,1)∉F '' C:=by
    rintro ⟨⟨x,g⟩,⟨⟨hx,hg⟩,hA,hh⟩,he⟩
    have hl:g=a5 p (g.1 0 1):=
      dG p he
    have hY:=(h0 (g•x) hh).2
    rw [hl] at hY
    have ht:=ij p ν A x (g.1 0 1)
      (h0 x hx).1 (h0 x hx).2 hY
    have hId:g=(1:a0 p):=by
      rw [hl,ht]
      have hn: ((1,1):a0 p)=(1:a0 p):=rfl
      simp [a5,hn]
    exact hA (hId.symm▸hz)
  refine ⟨(F '' C)ᶜ,hr.isOpen_compl,hv,?_⟩
  intro x hx g hg hh hu
  by_contra hB
  exact hu ⟨(x,g),⟨⟨hx,hg⟩,hB,hh⟩,rfl⟩
theorem gv
    (ν:Measure (o p)) [IsFiniteMeasure ν] (A:Set (ab p))
    {L:Set (o p)} (hL:IsCompact L)
    (hl:∀x∈L,ax p A x∧ao p ν A x (.dirac 0))
    {H U:Set (a0 p)} (hH:IsCompact H) (hU:IsOpen U) (hK:1∈U):
    ∃ (δ:ℝ) (V:Set ℝ) (W:Set SL(2,ℚ_[p])),
      0<δ∧IsOpen V∧1∈V∧IsOpen W∧1∈W∧
      ∀x∈L,∀g∈H,g•x∈L→ |g.1 1 0| <δ→ g.1 1 1∈V→ g.2∈W→ g∈U:=by
  obtain ⟨D,hD,hz,hn⟩:=g8 p ν A hL hl hH hU hK
  have hDₙ:=hD.mem_nhds hz
  rw [nhds_prod_eq,Filter.mem_prod_iff] at hDₙ
  obtain ⟨hO,hu,hQ,h0,hh⟩:=hDₙ
  rw [nhds_prod_eq,Filter.mem_prod_iff] at h0
  obtain ⟨hR,hC,hS,hF,hr⟩:=h0
  obtain ⟨δ,hN,hv⟩:=Metric.mem_nhds_iff.mp hu
  obtain ⟨V,hA,hV,hE⟩:=mem_nhds_iff.mp hC
  obtain ⟨W,hWsub,hW,hJ⟩:=mem_nhds_iff.mp hF
  refine ⟨δ,V,W,hN,hV,hE,hW,hJ,?_⟩
  intro x hx g hg hM ht h₂ h₃
  have hB:g.1 1 0∈Metric.ball (0:ℝ) δ:=by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact ht
  exact hn x hx g hg hM (hh ⟨hv hB,hr ⟨hA h₂,hWsub h₃⟩⟩)
end a1
end
section
namespace a1
open av af a9
open Matrix Set
open scoped MatrixGroups
theorem fQ
    (p:ℕ) [Fact p.Prime] (g:a0 p)
    {δ:ℝ} {V:Set ℝ} {W:Set SL(2,ℚ_[p])}
    (hn: |g.1 1 0| <δ) (hr:g.1 1 1∈V) (hp:g.2∈W) (n:ℕ):
    let a:=(a2 p 1)⁻¹
    let w:=a^n*g* (a^n)⁻¹
    |w.1 1 0| <δ∧w.1 1 1∈V∧w.2∈W:=by
  let d:=a2 p n
  let u:=d⁻¹*g*d
  have hh:d*u*d⁻¹=g:=by dsimp [u];group
  have hR:=cA p n u
  have hP:=d6 p n u
  change (↑((d*u*d⁻¹).1):Matrix (Fin 2) (Fin 2) ℝ)=_ at hR
  change (d*u*d⁻¹).2=u.2 at hP
  rw [hh] at hR hP
  have hE:g.1 1 0=Real.exp (2*(n:ℝ))*u.1 1 0:=by
    simpa [aU] using
      congrArg (fun M:Matrix (Fin 2) (Fin 2) ℝ=>M 1 0) hR
  have hD:g.1 1 1=u.1 1 1:=by
    simpa [aU] using
      congrArg (fun M:Matrix (Fin 2) (Fin 2) ℝ=>M 1 1) hR
  have hl:1≤Real.exp (2*(n:ℝ)):=Real.one_le_exp_iff.mpr (by positivity)
  have h0: |u.1 1 0| ≤ |g.1 1 0| :=by
    rw [hE,abs_mul,abs_of_pos (Real.exp_pos _)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hl (abs_nonneg (u.1 1 0))
  have hU: |u.1 1 0| <δ∧u.1 1 1∈V∧u.2∈W:=
    ⟨h0.trans_lt hn,hD▸hr,hP▸hp⟩
  simpa only [inv_pow,bT,inv_inv,d,u] using hU
end a1
end
section
namespace a1
open Filter Function MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal
theorem gg
    {X Y:Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ:Measure X) [IsFiniteMeasure μ] [InnerRegularCompactLTTop μ]
    {f:X→Y} (hf:AEMeasurable f μ) {P:X→Prop} (hP:∀ᵐ x∂μ,P x)
    {ε:ℝ≥0∞} (hε:ε≠0):
    ∃K:Set X,IsCompact K∧μ Kᶜ<ε∧ContinuousOn f K∧∀x∈K,P x:=by
  let g:=hf.mk f
  have hg:Measurable g:=hf.measurable_mk
  have he:∀ᵐ x∂μ,f x=g x∧P x:=hf.ae_eq_mk.and hP
  obtain ⟨N,hN,hM,hE⟩:=exists_measurable_superset_of_null (ae_iff.mp he)
  have hA {x:X} (hx:x∈Nᶜ):f x=g x∧P x:=by
    by_contra hb
    exact hx (hN hb)
  obtain ⟨B,hF,_,hB⟩:=TopologicalSpace.exists_countable_basis Y
  have :Countable B:=hF.to_subtype
  let ι:=Option (B⊕B)
  let E:ι→Set X
    | none=>Nᶜ
    | some (.inl b)=>g⁻¹' b.val
    | some (.inr b)=> (g⁻¹' b.val)ᶜ
  have hH (i:ι):MeasurableSet (E i):=by
    cases i with
    | none=>exact hM.compl
    | some i=>
      cases i with
      | inl b=>exact hg ((hB.isOpen b.property).measurableSet)
      | inr b=>exact (hg ((hB.isOpen b.property).measurableSet)).compl
  obtain ⟨δ,hQ,hv⟩:=ENNReal.exists_pos_sum_of_countable' hε ι
  choose D hl h0 hz using
    fun i:ι=> (hH i).exists_isCompact_sdiff_lt (measure_ne_top μ _) (hQ i).ne'
  let K:=D none∩⋂b:B,D (some (.inl b))∪D (some (.inr b))
  have hK:∀b:B,K⊆D (some (.inl b))∪D (some (.inr b)):=
    fun b=>inter_subset_right.trans (iInter_subset _ b)
  have hr {x:X} (hx:x∈K):f x=g x∧P x:=hA (hl none hx.1)
  have hJ:IsCompact K:=
    (h0 none).inter_right (isClosed_iInter fun b=> (h0 _).isClosed.union (h0 _).isClosed)
  have hu:Kᶜ⊆N∪⋃i,E i\D i:=by
    intro x hx
    by_contra ht
    have hh (i:ι) (hi:x∈E i):x∈D i:=by
      by_contra hO
      exact ht (Or.inr (mem_iUnion.mpr ⟨i,hi,hO⟩))
    refine hx ⟨hh none (fun hn=>ht (Or.inl hn)),mem_iInter.mpr fun b=> ?_⟩
    by_cases h:x∈g⁻¹' b.val
    · exact Or.inl (hh (some (.inl b)) h)
    · exact Or.inr (hh (some (.inr b)) h)
  have hC:μ Kᶜ<ε:=calc
    μ Kᶜ≤μ (N∪⋃i,E i\D i):=measure_mono hu
    _≤μ N+μ (⋃i,E i\D i):=measure_union_le _ _
    _=μ (⋃i,E i\D i):=by rw [hE,zero_add]
    _≤∑' i,μ (E i\D i):=measure_iUnion_le _
    _≤∑' i,δ i:=ENNReal.tsum_le_tsum fun i=> (hz i).le
    _<ε:=hv
  refine ⟨K,hJ,hC,?_,fun x hx=> (hr hx).2⟩
  refine (hB.continuousOn_iff.mpr fun b hb=> ?_).congr (fun _ hx=> (hr hx).1)
  let j:B:=⟨b,hb⟩
  refine ⟨(D (some (.inr j)))ᶜ,(h0 _).isClosed.isOpen_compl,?_⟩
  ext x
  constructor
  · intro hx
    exact ⟨fun h=>hl (some (.inr j)) h hx.1,hx.2⟩
  · intro hx
    rcases hK j hx.2 with h | h
    · exact ⟨hl (some (.inl j)) h,hx.2⟩
    · exact (hx.1 h).elim
end a1
end
section
namespace a1
open af a9
open Filter Function MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal
noncomputable def bw (μ:Measure ℝ) (i:ℕ×ℚ):ℝ≥0∞:=
  μ (Iic (i.2:ℝ)∩Icc (-(i.1:ℝ)) i.1)
theorem kC {μ ξ:Measure ℝ}
    [IsFiniteMeasureOnCompacts μ] (h0:bw μ=bw ξ):μ=ξ:=by
  let I (n:ℕ):=Icc (-(n:ℝ)) n
  have hl: (⋃n,I n)=univ:=by
    rw [iUnion_eq_univ_iff]
    intro x
    obtain ⟨n,hn⟩:=exists_nat_ge |x|
    exact ⟨n,le_trans (neg_le_neg hn) (neg_abs_le x),(le_abs_self x).trans hn⟩
  have hh (n:ℕ):μ.restrict (I n)=ξ.restrict (I n):=by
    have :IsFiniteMeasure (μ.restrict (I n)):=
      isFiniteMeasure_restrict.mpr (isCompact_Icc.measure_lt_top).ne
    refine ext_of_generate_finite _ Real.borel_eq_generateFrom_Iic_rat
      Real.isPiSystem_Iic_rat ?_ ?_
    · intro s hs
      obtain ⟨q,hq⟩:=mem_iUnion.mp hs
      obtain rfl:=mem_singleton_iff.mp hq
      rw [Measure.restrict_apply measurableSet_Iic,Measure.restrict_apply measurableSet_Iic]
      exact congrFun h0 (n,q)
    · rw [Measure.restrict_apply_univ,Measure.restrict_apply_univ]
      have h:=congrFun h0 (n,(n:ℚ))
      change μ (Iic (((n:ℚ):ℝ))∩I n)=ξ (Iic (((n:ℚ):ℝ))∩I n) at h
      rwa [Rat.cast_natCast,inter_eq_right.mpr (fun _ hx=>hx.2)] at h
  have H:=Measure.restrict_iUnion_congr.2 hh
  rwa [hl,Measure.restrict_univ,Measure.restrict_univ] at H
variable (p:ℕ) [Fact p.Prime]
variable [MeasurableSpace (o p)] [BorelSpace (o p)]
variable [MeasurableSpace (a4 p)] [BorelSpace (a4 p)]
theorem g7
    (ν:Measure (o p)) [IsFiniteMeasure ν]
    (A:Set (ab p)) (hA:A.Countable)
    (law:o p→Measure ℝ)
    (h0:∀ᵐ x∂ν,ax p A x∧ao p ν A x (law x))
    {P:o p→Prop} (hP:∀ᵐ x∂ν,P x)
    {ε:ℝ≥0∞} (hε:ε≠0):
    ∃K:Set (o p),IsCompact K∧ν Kᶜ<ε∧
      ContinuousOn (fun x=>bw (law x)) K∧
      ∀x∈K,ax p A x∧ao p ν A x (law x)∧P x:=by
  have :PolishSpace (o p):=c5 p
  have hl:AEMeasurable (fun x=>bw (law x)) ν:=by
    apply aemeasurable_pi_lambda
    intro i
    exact bZ p ν A hA law h0
      (measurableSet_Iic.inter measurableSet_Icc)
  have hh:∀ᵐ x∂ν,
      ax p A x∧ao p ν A x (law x)∧P x:=by
    filter_upwards [h0,hP] with x hx hn
    exact ⟨hx.1,hx.2,hn⟩
  exact gg ν hl hh hε
end a1
end
section
namespace a1
open Set MeasureTheory Filter Function
open scoped CompactlySupported ENNReal Topology
private def translate (t:ℝ) (x:ℝ):ℝ:=x+t
private theorem f7 (t:ℝ):Continuous (translate t):=continuous_add_const t
private theorem fh (μ:Measure ℝ):μ.map (translate 0)=μ:=by
  rw [show translate 0=id from funext fun x=>add_zero x,Measure.map_id]
private theorem fl (μ:Measure ℝ) (s t:ℝ):
    μ.map (translate (s+t))=(μ.map (translate s)).map (translate t):=by
  rw [Measure.map_map (f7 t).measurable (f7 s).measurable]
  congr 1
  funext x
  exact (add_assoc x s t).symm
def c0 (μ:Measure ℝ):AddSubgroup ℝ where
  carrier:={t | ∃c:ℝ≥0∞,c≠0∧c≠∞∧μ.map (translate t)=c•μ}
  zero_mem':=⟨1,one_ne_zero,ENNReal.one_ne_top,by rw [fh,one_smul]⟩
  add_mem':=by
    rintro s t ⟨a,ha,h0,hs⟩ ⟨b,hb,hh,ht⟩
    refine ⟨a*b,mul_ne_zero ha hb,ENNReal.mul_ne_top h0 hh,?_⟩
    rw [fl,hs,Measure.map_smul,ht,smul_smul]
  neg_mem':=by
    rintro s ⟨a,ha,h0,hs⟩
    refine ⟨a⁻¹,ENNReal.inv_ne_zero.mpr h0,ENNReal.inv_ne_top.mpr ha,?_⟩
    have h:=congrArg (Measure.map (translate (-s))) hs
    rw [←fl,add_neg_cancel,Measure.map_smul] at h
    rw [fh] at h
    have he:μ=a•μ.map (translate (-s)):=h
    have hf:=congrArg (fun m:Measure ℝ=>a⁻¹•m) he.symm
    simpa only [smul_smul,ENNReal.inv_mul_cancel ha h0,one_smul] using hf
end a1
end
section
namespace a1
open af a9
open Filter Function MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Topology
theorem gr
    {G X S M:Type*} [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace S]
    [TopologicalSpace M] [T2Space X] [T2Space M] [Monoid G] [MulAction G X] [ContinuousSMul G X]
    {K:Set X} (hK:IsCompact K) {A:Set S} (hA:IsCompact A)
    {N:X×S→X} (hN:Continuous N) {L:X→M} (hL:ContinuousOn L K)
    (hh:∀O:Set G,IsOpen O→ (1:G)∈O→
      ∃x∈K,∃y∈K,∃s∈A,∃g∈O,y=g•N (x,s)∧L x=L y):
    ∃x∈K,∃y∈K,∃s∈A,y=N (x,s)∧L x=L y:=by
  have :CompactSpace K:=isCompact_iff_compactSpace.mp hK
  have :CompactSpace A:=isCompact_iff_compactSpace.mp hA
  let Z:=G×K×K×A
  let x (z:Z):K:=z.2.1
  let y (z:Z):K:=z.2.2.1
  let s (z:Z):A:=z.2.2.2
  let E:Set Z:={z | ((y z:K):X)=z.1•N ((x z:K),s z)∧L (x z)=L (y z)}
  have hx:Continuous x:=continuous_fst.comp continuous_snd
  have hy:Continuous y:=continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hs:Continuous s:=continuous_snd.comp (continuous_snd.comp continuous_snd)
  have h0:Continuous (fun z:K=>L z):=continuousOn_iff_continuous_domRestrict.mp hL
  have hF:Continuous (fun z:Z=>N ((x z:K),s z)):=
    hN.comp ((continuous_subtype_val.comp hx).prodMk (continuous_subtype_val.comp hs))
  have hB:IsClosed E:=
    (isClosed_eq (continuous_subtype_val.comp hy) (continuous_fst.smul hF)).inter
      (isClosed_eq (h0.comp hx) (h0.comp hy))
  let C:=(Prod.fst:Z→G) '' E
  have hC:IsClosed C:=isClosedMap_fst_of_compactSpace E hB
  have ht: (1:G)∈C:=by
    by_contra hl
    obtain ⟨u,hu,v,hv,a,ha,g,hg,hE,hr⟩:=hh Cᶜ hC.isOpen_compl hl
    exact hg ⟨(g,⟨u,hu⟩,⟨v,hv⟩,⟨a,ha⟩),⟨hE,hr⟩,rfl⟩
  obtain ⟨z,hz,hn⟩:=ht
  change ((y z:K):X)=z.1•N ((x z:K),s z)∧L (x z)=L (y z) at hz
  refine ⟨x z,(x z).property,y z,(y z).property,s z,(s z).property,?_,hz.2⟩
  rw [hn,one_smul] at hz
  exact hz.1
variable (p:ℕ) [Fact p.Prime]
variable [MeasurableSpace (o p)]
variable [MeasurableSpace (a4 p)]
theorem fC
    (ν:Measure (o p)) [IsFiniteMeasure ν]
    (A:Set (ab p)) (law:o p→Measure ℝ)
    {K:Set (o p)} (hK:IsCompact K) {S:Set ℝ} (hS:IsCompact S) (hB:0∉S)
    (hz:ContinuousOn (fun x=>bw (law x)) K)
    (hn:∀x∈K,ax p A x∧ao p ν A x (law x))
    (hv:∀O:Set (a0 p),IsOpen O→ (1:a0 p)∈O→
      ∃x∈K,∃y∈K,∃s∈S,∃g∈O,
        y=g• (a5 p s•x)∧law x=law y):
    ∃x∈K,∃t∈c0 (law x),0<t:=by
  have :PolishSpace (o p):=c5 p
  let N (u:o p×ℝ):o p:=a5 p u.2•u.1
  have hN:Continuous N:=cj p
  have ht:∀O:Set (a0 p),IsOpen O→ (1:a0 p)∈O→
      ∃x∈K,∃y∈K,∃s∈S,∃g∈O,
        y=g•N (x,s)∧bw (law x)=bw (law y):=by
    intro O hO hC
    obtain ⟨x,hx,y,hy,s,hs,g,hg,he,hl⟩:=hv O hO hC
    exact ⟨x,hx,y,hy,s,hs,g,hg,he,congrArg bw hl⟩
  obtain ⟨x,hx,y,hy,s,hs,h0,hH⟩:=
    gr hK hS hN hz ht
  have hX:=hn x hx
  have hY:=hn y hy
  have :IsFiniteMeasureOnCompacts (law x):=hX.2.1
  have hA:law x=law y:=kC hH
  change y=a5 p s•x at h0
  rw [h0] at hY
  obtain ⟨d,hd,hr,hJ⟩:=en p ν A s hX.1 hX.2 hY.2
  have hh:-s∈c0 (law x):=by
    refine ⟨d⁻¹,ENNReal.inv_ne_zero.mpr hr,ENNReal.inv_ne_top.mpr hd.ne',?_⟩
    have H:=congrArg (fun m:Measure ℝ=>d⁻¹•m) hJ
    rw [smul_smul,ENNReal.inv_mul_cancel hd.ne' hr,one_smul,←h0,←hA] at H
    change (law x).map (fun t=>t+-s)=_
    simpa only [sub_eq_add_neg] using H.symm
  have hu:s≠0:=fun h=>hB (h▸hs)
  rcases hu.lt_or_gt with hE | hF
  · exact ⟨x,hx,-s,hh,neg_pos.mpr hE⟩
  · exact ⟨x,hx,s,neg_neg s▸ (c0 (law x)).neg_mem hh,hF⟩
end a1
end
section
namespace a1
open af a9
open Filter Function MeasureTheory MeasureTheory.Measure ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
variable (p:ℕ) [Fact p.Prime]
variable [MeasurableSpace (o p)] [BorelSpace (o p)]
variable [MeasurableSpace (a4 p)] [BorelSpace (a4 p)]
private theorem gW
    (ν:Measure (o p)) [IsFiniteMeasure ν]
    {S:Set (o p)} (hS:IsClosed S) (hz:ν Sᶜ=0)
    (B:ab p):
    ∀ᵐ x∂ν,∀q:B.domain p,B.ay p q=x→
      aH p ν B q ((fun t:ℝ=>a5 p t•x)⁻¹' Sᶜ)=0:=by
  let e:=B.ay p
  let f:=ai p B.center
  let μ:=aG p ν B.center B.transverse B.longitudinal
  let κ:=au μ
  let D:=f⁻¹' Sᶜ
  let ω:=ν.comap e
  have he:MeasurableEmbedding e:=B.isOpenEmbedding.measurableEmbedding
  have hf:Continuous f:=cV p B.center
  have hh:MeasurableSet D:=hf.measurable hS.measurableSet.compl
  have hB:μ D=0:=by
    have H:=ez p ν B.center B.transverse B.longitudinal B.isOpenEmbedding
    change μ.map f=ν.restrict (range e) at H
    rw [←Measure.map_apply hf.measurable hS.measurableSet.compl,H]
    exact le_antisymm ((Measure.le_iff'.mp Measure.restrict_le_self Sᶜ).trans_eq hz) bot_le
  have hu:∫⁻ z,κ z (Prod.mk z⁻¹' D)∂(μ.map Prod.fst)=0:=by
    rwa [←Measure.compProd_apply hh,bq]
  have ht:∀ᵐ z∂(μ.map Prod.fst),κ z (Prod.mk z⁻¹' D)=0:=
    (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hh)).mp hu
  have hl:=ae_of_ae_map measurable_fst.aemeasurable ht
  have hn:∀ᵐ q∂ω,κ q.val.1 (Prod.mk q.val.1⁻¹' D)=0:=
    ae_of_ae_map measurable_subtype_coe.aemeasurable hl
  have hA:∀ᵐ q∂ω,∀q':B.domain p,e q'=e q→
      κ q'.val.1 (Prod.mk q'.val.1⁻¹' D)=0:=by
    filter_upwards [hn] with q hq q' heq
    rwa [he.injective heq]
  have h0:∀ᵐ x∂(ω.map e),∀q:B.domain p,e q=x→
      κ q.val.1 (Prod.mk q.val.1⁻¹' D)=0:=he.ae_map_iff.mpr hA
  rw [show ω.map e=ν.restrict (range e) from he.map_comap ν,
    ae_restrict_iff' he.measurableSet_range] at h0
  filter_upwards [h0] with x hx q hq
  let F (t:ℝ):=a5 p t•x
  have hF:Continuous F:=
    (cC p).smul continuous_const
  have hv: (fun t:ℝ=>t-q.val.2)⁻¹' (F⁻¹' Sᶜ)=Prod.mk q.val.1⁻¹' D:=by
    ext t
    change a5 p (t-q.val.2)•x∈Sᶜ↔f (q.val.1,t)∈Sᶜ
    rw [←hq,cW]
    simp only [add_sub_cancel]
    rfl
  change (κ q.val.1).map (fun t:ℝ=>t-q.val.2) (F⁻¹' Sᶜ)=0
  have hr:Measurable (fun t:ℝ=>t-q.val.2):=measurable_id.sub_const _
  rw [Measure.map_apply hr (hF.measurable hS.measurableSet.compl),hv]
  exact hx ⟨q,hq⟩ q hq
theorem fS
    (ν:Measure (o p)) [IsFiniteMeasure ν]
    {S:Set (o p)} (hS:IsClosed S) (hK:ν Sᶜ=0)
    (A:Set (ab p)) (hA:A.Countable)
    (law:o p→Measure ℝ)
    (hz:∀ᵐ x∂ν,ax p A x∧ao p ν A x (law x)):
    ∀ᵐ x∂ν,∀t∈ (law x).support,a5 p t•x∈S:=by
  have :Countable A:=hA.to_subtype
  have hJ:=ae_all_iff.2 (fun B:A=>gW p ν hS hK B.val)
  filter_upwards [hz,hJ] with x hx hC
  let I (n:ℕ):=Ioo (-(n+1:ℝ)) (n+1:ℝ)
  let F (t:ℝ):=a5 p t•x
  let D:=F⁻¹' Sᶜ
  have hF:Continuous F:=(cC p).smul continuous_const
  have h0:MeasurableSet D:=hF.measurable hS.measurableSet.compl
  have hv (n:ℕ):law x (D∩I n)=0:=by
    obtain ⟨B,hB,q,hq,hH⟩:=hx.1 n
    let η:=aH p ν B q
    have hu:=hC ⟨B,hB⟩ q hq
    have hh:=hx.2.2.2.2 n B hB q hq hH
    change (law x).restrict (I n)=(η (Ioo (-1:ℝ) 1))⁻¹•η.restrict (I n) at hh
    rw [←Measure.restrict_apply h0,hh,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply h0,
      measure_mono_null inter_subset_left hu,mul_zero]
  have hr: (⋃n,I n)=univ:=by
    ext t
    simp only [mem_iUnion,mem_univ,iff_true]
    obtain ⟨n,hn⟩:=exists_nat_gt |t|
    exact ⟨n,abs_lt.mp (hn.trans (by linarith))⟩
  have hl: (⋃n,D∩I n)=D:=by rw [←inter_iUnion,hr,inter_univ]
  have hE:law x D=0:=by
    rw [←hl]
    exact measure_iUnion_null hv
  have hM:F⁻¹' S∈ae (law x):=mem_ae_iff.mpr hE
  exact fun t ht=>support_subset_of_isClosed (hS.preimage hF) hM ht
end a1
end
section
namespace a1
open af a9
open Filter Function Matrix MeasureTheory MeasureTheory.Measure Set
open Matrix.SpecialLinearGroup
open scoped ENNReal MatrixGroups Topology
private theorem ji {μ:Measure ℝ} {a:ℝ}
    (ha:a∈c0 μ):
    MapsTo (fun t:ℝ=>t+a) μ.support μ.support:=by
  obtain ⟨d,_,_,hd⟩:=ha
  change μ.map (fun t:ℝ=>t+a)=d•μ at hd
  intro t ht
  apply (mem_support_iff_forall _).mpr
  intro U hU
  obtain ⟨V,hl,h0,hV⟩:=mem_nhds_iff.mp hU
  let F (u:ℝ):=u+a
  have hF:Continuous F:=continuous_add_const _
  have hn:=(h0.preimage hF).mem_nhds hV
  have hPos:=(mem_support_iff_forall _).mp ht _ hn
  rw [←Measure.map_apply hF.measurable h0.measurableSet,hd,Measure.smul_apply,smul_eq_mul] at hPos
  have hh:0<μ V:=by
    by_contra! h
    rw [show μ V=0 from h.antisymm bot_le,mul_zero] at hPos
    exact (lt_irrefl 0 hPos)
  exact hh.trans_le (measure_mono hl)
private theorem kn (p:ℕ) [Fact p.Prime] (a:ℝ) (ha:a≠0) (s:ℝ):
    ((diag2 a ha,1):a0 p)*a5 p s=
      a5 p (a^2*s)* ((diag2 a ha,1):a0 p):=by
  apply Prod.ext
  · apply Subtype.ext
    change (diag2 a ha*Matrix.SpecialLinearGroup.transvection
      (i:=(0:Fin 2)) (j:=1) zero_ne_one s).val=
      (Matrix.SpecialLinearGroup.transvection (i:=(0:Fin 2)) (j:=1)
        zero_ne_one (a^2*s)*diag2 a ha).val
    rw [coe_mul,coe_mul,diag2_coe']
    ext i j
    fin_cases i<;>fin_cases j<;>
      simp [transvection_coe,Matrix.single,Matrix.mul_apply,Fin.sum_univ_two]
    all_goals field_simp [ha]
  · rfl
private theorem k6 {w:ℕ→ℝ} (hw:∀n,0<w n)
    (hl:Tendsto w atTop (𝓝 0)) (s:ℝ):
    Tendsto (fun n=> (⌊s/w n⌋:ℝ)*w n) atTop (𝓝 s):=by
  have h0 (n:ℕ):s-w n≤ (⌊s/w n⌋:ℝ)*w n:=by
    have h:=(div_lt_iff₀ (hw n)).mp (Int.lt_floor_add_one (s/w n))
    linarith [show ((⌊s/w n⌋:ℝ)+1)*w n=(⌊s/w n⌋:ℝ)*w n+w n by ring]
  have hh (n:ℕ): (⌊s/w n⌋:ℝ)*w n≤ s:=
    (le_div_iff₀ (hw n)).mp (Int.floor_le (s/w n))
  exact (by simpa only [sub_zero] using tendsto_const_nhds.sub hl:Tendsto
    (fun n=>s-w n) atTop (𝓝 s)).squeeze tendsto_const_nhds h0 hh
variable (p:ℕ) [Fact p.Prime]
theorem g4
    {S:Set (o p)} (hS:IsCompact S)
    (h0:∀r: {s:ℝ//0<s},MapsTo (bc p r) S S)
    (x:o p) {t:ℝ} (ht:0<t)
    (hl:∀k:ℤ,a5 p ((k:ℝ)*t)•x∈S):False:=by
  have :T2Space (o p):=sliceQuotient_t2SpaceHH2 p
  let a (n:ℕ):ℝ:=((1:ℝ)/2)^n
  have ha (n:ℕ):0<a n:=pow_pos (by norm_num) _
  let w (n:ℕ):=(a n)^2*t
  have hw (n:ℕ):0<w n:=mul_pos (pow_pos (ha n) _) ht
  have hv:Tendsto a atTop (𝓝 0):=tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num) (by norm_num)
  have hz:Tendsto w atTop (𝓝 0):=by
    simpa only [zero_pow (by decide : (2:ℕ)≠0),zero_mul] using (hv.pow 2).mul_const t
  let y (n:ℕ):=bc p ⟨a n,ha n⟩ x
  have hu:x∈S:=by
    have H:=hl 0
    have hF: ((1,1):a0 p)=(1:a0 p):=rfl
    simpa [a5,hF] using H
  have hy (n:ℕ):y n∈S:=h0 _ hu
  have hn (n:ℕ) (k:ℤ):a5 p ((k:ℝ)*w n)•y n∈S:=by
    have H:=h0 ⟨a n,ha n⟩ (hl k)
    change (((diag2 (a n) (ha n).ne',1):a0 p)•
      (a5 p ((k:ℝ)*t)•x))∈S at H
    rw [←mul_smul,kn,mul_smul] at H
    have hJ: (a n)^2*((k:ℝ)*t)=(k:ℝ)*w n:=by dsimp [w];ring
    rwa [hJ] at H
  have hE:map y atTop≤𝓟 S:=by
    rw [le_principal_iff]
    change y⁻¹' S∈ (atTop:Filter ℕ)
    exact Eventually.of_forall hy
  obtain ⟨hh,hK,hH⟩:=hS.exists_mapClusterPt (u:=y) (f:=atTop) hE
  obtain ⟨U,hU,hC⟩:=mapClusterPt_iff_ultrafilter.mp hH
  have hr (s:ℝ):a5 p s•hh∈S:=by
    let b (n:ℕ):=(⌊s/w n⌋:ℝ)*w n
    have hb:Tendsto b U (𝓝 s):=(k6 hw hz s).mono_left hU
    have hB (n:ℕ):a5 p (b n)•y n∈S:=hn n ⌊s/w n⌋
    have hA:Tendsto (fun n=>a5 p (b n)•y n) U
        (𝓝 (a5 p s•hh)):=
      ((cC p).continuousAt.tendsto.comp hb).smul hC
    exact hS.isClosed.mem_of_tendsto hA (Eventually.of_forall hB)
  obtain ⟨r,s,hs⟩:=iq p hS hh
  exact hs (h0 r (hr s))
theorem fA
    {S:Set (o p)} (hS:IsCompact S)
    (hl:∀r: {s:ℝ//0<s},MapsTo (bc p r) S S)
    (x:o p) (law:Measure ℝ) (hn:0∈law.support)
    (h0:∀u∈law.support,a5 p u•x∈S)
    {t:ℝ} (ht:0<t) (hh:t∈c0 law):False:=by
  apply g4 p hS hl x ht
  intro k
  have hK:=(c0 law).zsmul_mem hh k
  rw [zsmul_eq_mul] at hK
  apply h0
  simpa only [zero_add] using ji hK hn
variable [MeasurableSpace (o p)] [BorelSpace (o p)]
variable [MeasurableSpace (a4 p)] [BorelSpace (a4 p)]
theorem dM
    (ν:ProbabilityMeasure (o p)) (hl:aJ p ν)
    {K:Set (o p)} (hK:IsCompact K) (hv: (ν:Measure (o p)) K=1)
    (A:Set (ab p)) (hA:A.Countable)
    (law:o p→Measure ℝ)
    (hr:∀ᵐ x∂(ν:Measure (o p)),ax p A x∧
      ao p (ν:Measure (o p)) A x (law x)):
    let S:=(ν:Measure (o p)).support
    IsCompact S∧ (∀r: {s:ℝ//0<s},MapsTo (bc p r) S S)∧
      ∀ᵐ x∂(ν:Measure (o p)),∀u∈ (law x).support,
        a5 p u•x∈S:=by
  have :PolishSpace (o p):=c5 p
  let μ:Measure (o p):=ν
  let S:=μ.support
  have h0:IsClosed S:=isClosed_support
  have hu:K∈ae μ:=by
    apply mem_ae_iff.mpr
    rw [measure_compl hK.isClosed.measurableSet (measure_ne_top μ _),measure_univ,hv,tsub_self]
  have hz:IsCompact S:=hK.of_isClosed_subset h0 (support_subset_of_isClosed hK.isClosed hu)
  have hh:S∈ae μ:=support_mem_ae
  have hD (r: {s:ℝ//0<s}):MapsTo (bc p r) S S:=by
    have hn:Continuous (bc p r):=continuous_const_smul _
    have ht:=bf p ν hl r
    exact support_subset_of_isClosed (h0.preimage hn) (ht.quasiMeasurePreserving.ae hh)
  exact ⟨hz,hD,fS p μ h0 (mem_ae_iff.mp hh)
    A hA law hr⟩
omit [BorelSpace (o p)] [BorelSpace (a4 p)] in
theorem fK
    (ν:Measure (o p)) [IsFiniteMeasure ν]
    (A:Set (ab p)) (law:o p→Measure ℝ)
    {S:Set (o p)} (hS:IsCompact S)
    (hr:∀r: {s:ℝ//0<s},MapsTo (bc p r) S S)
    {L:Set (o p)} (hL:IsCompact L)
    {T:Set ℝ} (hT:IsCompact T) (hu:0∉T)
    (hn:ContinuousOn (fun x=>bw (law x)) L)
    (h0:∀x∈L,ax p A x∧ao p ν A x (law x))
    (hh:∀x∈L,∀u∈ (law x).support,a5 p u•x∈S)
    (hl:∀O:Set (a0 p),IsOpen O→ (1:a0 p)∈O→
      ∃x∈L,∃y∈L,∃s∈T,∃g∈O,
        y=g• (a5 p s•x)∧law x=law y):False:=by
  obtain ⟨x,hx,t,ht,hv⟩:=
    fC p ν A law hL hT hu hn h0 hl
  exact fA p hS hr x (law x)
    (h0 x hx).2.2.2.1 (hh x hx) hv ht
end a1
end
section
namespace a1
open Function MeasureTheory Set
open scoped ENNReal
variable {X ι:Type*} [MeasurableSpace X]
private def dD (n:ℕ):Equiv.Perm (Fin n→ι) where
  toFun w t:=w t.rev
  invFun w t:=w t.rev
  left_inv w:=funext fun t=>by simp
  right_inv w:=funext fun t=>by simp
private theorem jo (e:X≃ᵐ X) (n:ℕ) (t:Fin (n+1)) (x:X):
    ((e.symm:X→X)^[t.val]) (((e:X→X)^[n]) x)=(((e:X→X)^[t.rev.val]) x):=by
  have hsum:t.val+t.rev.val=n:=by
    change t.val+ (n+1-(t.val+1))=n
    have ht:=t.isLt
    omega
  have hinv:LeftInverse (e.symm:X→X) (e:X→X):=e.symm_apply_apply
  have h:=congrArg (fun m:ℕ=> ((e:X→X)^[m]) x) hsum.symm
  change (((e:X→X)^[n]) x)=(((e:X→X)^[t.val+t.rev.val]) x) at h
  rw [h,iterate_add_apply]
  exact hinv.iterate t.val _
private theorem je (e:X≃ᵐ X) (P:ι→Set X) (n:ℕ)
    (w:Fin (n+1)→ι):
    ((e:X→X)^[n])⁻¹' a6 (e.symm:X→X) P w=
      a6 (e:X→X) P (dD (n+1) w):=by
  ext x
  simp only [a6,mem_preimage,mem_iInter,jo]
  constructor
  · intro h t
    change (((e:X→X)^[t.val]) x)∈P (w t.rev)
    simpa only [Fin.rev_rev] using h t.rev
  · intro h t
    have h':=h t.rev
    change (((e:X→X)^[t.rev.val]) x)∈P (w t.rev.rev) at h'
    rwa [Fin.rev_rev] at h'
private theorem i8 [Fintype ι]
    (e:X≃ᵐ X) (ν:ProbabilityMeasure X) (he:MeasurePreserving e (ν:Measure X) ν)
    (P:ι→Set X) (hm:∀i,MeasurableSet (P i)) (n:ℕ):
    a3 (a6 (e.symm:X→X) P (n:=n+1)) ν=
      a3 (a6 (e:X→X) P (n:=n+1)) ν:=by
  unfold a3
  calc
    (∑w:Fin (n+1)→ι,Real.negMulLog
        (((ν:Measure X) (a6 (e.symm:X→X) P w)).toReal))=
        ∑w:Fin (n+1)→ι,Real.negMulLog
          (((ν:Measure X) (a6 (e:X→X) P ((dD (n+1)) w))).toReal):=by
      apply Finset.sum_congr rfl
      intro w _
      have h:=(he.iterate n).measure_preimage
        (aT (e.symm:X→X) e.symm.measurable P hm w).nullMeasurableSet
      rw [je e P n w] at h
      rw [h]
    _=_:=Equiv.sum_comp (dD (n+1)) (fun w:Fin (n+1)→ι=>
      Real.negMulLog (((ν:Measure X) (a6 (e:X→X) P w)).toReal))
theorem j5 [Fintype ι]
    (e:X≃ᵐ X) (ν:ProbabilityMeasure X) (he:MeasurePreserving e (ν:Measure X) ν)
    (P:ι→Set X) (hm:∀i,MeasurableSet (P i)):
    an (e.symm:X→X) P ν=an (e:X→X) P ν:=by
  unfold an
  simp only [i8 e ν he P hm]
theorem k1
    (e:X≃ᵐ X) (ν:ProbabilityMeasure X) (he:MeasurePreserving e (ν:Measure X) ν):
    a8 (e.symm:X→X) ν=a8 (e:X→X) ν:=by
  unfold a8
  exact iSup_congr fun k=>iSup_congr fun P=>iSup_congr fun hP=>iSup_congr fun hm=>
    j5 e ν he P hm
end a1
end
section
namespace a1
open Finset MeasureTheory Set
open scoped ENNReal
variable {X J:Type*} [MeasurableSpace X]
end a1
end
section
namespace a1
open Finset Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
variable {X Y J:Type*} [MeasurableSpace X] [MeasurableSpace Y]
open scoped BoundedContinuousFunction NNReal Topology
variable [TopologicalSpace Y] [BorelSpace Y]
end a1
end
section
namespace a1
open Finset Filter MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology ProbabilityTheory
variable {X Y J:Type*} [MeasurableSpace X] [MeasurableSpace Y]
end a1
end
section
namespace a1
open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal
variable {X Y Z:Type*} [MeasurableSpace X] [MeasurableSpace Y]
omit [MeasurableSpace X] in
theorem iI [MeasurableSpace Z]
    (j:Z→Y) (hj:MeasurableEmbedding j) (f:Z→Z) (hf:Measurable f)
    (T:Y→Y) (h:Semiconj j f T) (ρ:ProbabilityMeasure Z)
    (h0:MeasurePreserving T (ρ.map hj.measurable.aemeasurable:Measure Y)
      (ρ.map hj.measurable.aemeasurable:Measure Y)):
    MeasurePreserving f (ρ:Measure Z) ρ:=by
  refine ⟨hf,hj.map_injective ?_⟩
  rw [Measure.map_map hj.measurable hf,h.comp_eq,←Measure.map_map h0.measurable hj.measurable]
  exact h0.map_eq
end a1
end
section
namespace a1
open av af a9
open Filter Function Matrix MeasureTheory MeasureTheory.Measure Set Topology TopologicalSpace
open Matrix.SpecialLinearGroup
open scoped ENNReal MatrixGroups
variable (p:ℕ) [Fact p.Prime]
variable [MeasurableSpace (o p)] [BorelSpace (o p)]
variable [MeasurableSpace (a4 p)] [BorelSpace (a4 p)]
theorem g5
    (ν:ProbabilityMeasure (o p)) (hh:aJ p ν)
    {K:Set (o p)} (hK:IsCompact K) (lv: (ν:Measure (o p)) K=1)
    (A:Set (ab p)) (hA:A.Countable)
    (ht:∀ᵐ x∂(ν:Measure (o p)),ax p A x∧
      ao p (ν:Measure (o p)) A x (.dirac 0)):
    a8 (aK p) ν=0:=by
  let :PolishSpace (o p):=c5 p
  let μ:Measure (o p):=ν
  let S:=μ.support
  obtain ⟨hS,hInv,_⟩:=dM p ν hh hK lv A hA
    (fun _=> .dirac 0) ht
  have hJ:MeasurableSet S:=hS.isClosed.measurableSet
  have hC:∀ᵐ x∂μ,x∈S:=support_mem_ae
  have hT:μ S=1:=by
    have h:=measure_add_measure_compl (μ:=μ) hJ
    have hO:μ Sᶜ=0:=mem_ae_iff.mp (show S∈ae μ from hC)
    rwa [hO,add_zero,measure_univ] at h
  let a:=(a2 p 1)⁻¹
  let b: {r:ℝ//0<r}:=⟨Real.exp 1,Real.exp_pos _⟩
  have ha (x:o p):a•x=bc p b x:=by
    have he:a=((diag2 b.val b.property.ne',1):a0 p):=by
      apply Prod.ext
      · simp [a,a2,b,diag2_inv]
      · simp [a,a2]
    exact congrArg (· •x) he
  have lB:MapsTo (fun x=>a•x) S S:=by
    intro x hx
    change a•x∈S
    rw [ha]
    exact hInv b hx
  have hX:Measurable (fun x:o p=>a•x):=
    (continuous_const_smul a).measurable
  have hZ:MeasurePreserving (fun x:o p=>a•x) μ μ:=by
    rw [funext ha]
    exact bf p ν hh b
  let j:S→ o p:=Subtype.val
  have hj:MeasurableEmbedding j:=MeasurableEmbedding.subtype_coe hJ
  let h0:ProbabilityMeasure S:=⟨μ.comap j,⟨by
    rw [hj.comap_apply μ univ,image_univ]
    simpa only [j,Subtype.range_coe] using hT⟩⟩
  have hE: (h0:Measure S).map j=μ:=by
    rw [show (h0:Measure S)=μ.comap j from rfl,hj.map_comap]
    rw [show range j=S from Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem hC
  have hz:h0.map hj.measurable.aemeasurable=ν:=
    ProbabilityMeasure.toMeasure_injective hE
  let f:C(S,S):=
    ⟨fun x=> ⟨a•x.val,lB x.property⟩,
      ((continuous_const_smul a).comp continuous_subtype_val).subtype_mk _⟩
  have hu:Semiconj j f (fun x=>a•x):=fun _=>rfl
  have hf:MeasurePreserving f (h0:Measure S) h0:=
    iI j hj f f.continuous.measurable _ hu h0 (hz.symm▸hZ)
  have lj (n:ℕ) (x:S): ((f^[n]) x).val=a^n•x.val:=by
    induction n with
    | zero=>simp
    | succ n ih=>
      rw [Function.iterate_succ_apply',pow_succ',mul_smul]
      change a• (((f^[n]) x).val)=_
      rw [ih]
  let :MetrizableSpace S:=inferInstance
  let D:MetricSpace S:=TopologicalSpace.metrizableSpaceMetric S
  have hD:D.toUniformSpace.toTopologicalSpace=(inferInstance:TopologicalSpace S):=rfl
  let P (x:o p):=ax p A x∧
    ao p μ A x (.dirac 0)
  have hQ (τ:ℝ) (lC:0<τ):∃L:Set (o p),IsCompact L∧
      (∀x∈L,P x)∧ (h0:Measure S) (Subtype.val⁻¹' L)ᶜ<ENNReal.ofReal τ:=by
    obtain ⟨B,hB,lx,lg⟩:=exists_measurable_superset_of_null (ae_iff.1 ht)
    let M:=Bᶜ
    have lA:MeasurableSet M:=lx.compl
    have hM:∀ᵐ x∂μ,x∈M:=measure_eq_zero_iff_ae_notMem.1 lg
    obtain ⟨L,lz,hF,lD⟩:=lA.exists_isCompact_sdiff_lt
      (μ:=μ) (measure_ne_top μ _) (ENNReal.ofReal_pos.mpr lC).ne'
    have ly (x:o p) (hx:x∈L):P x:=by
      by_contra hn
      exact (lz hx) (hB hn)
    refine ⟨L,hF,ly,?_⟩
    change (h0:Measure S) (j⁻¹' Lᶜ)<ENNReal.ofReal τ
    rw [←Measure.map_apply hj.measurable hF.isClosed.measurableSet.compl,hE]
    have he:μ (M\L)=μ Lᶜ:=measure_inter_eq_of_ae hM
    rwa [←he]
  have lu:a8 f h0=0:=by
    apply fM p hS D hD a f h0 hf lj P hQ
    intro L hL lh H V hH hV lq
    obtain ⟨r,R,W,hr,hR,ll,hW,lr,lf⟩:=
      gv p μ A hL lh hH hV lq
    let U:=bg p⁻¹' (Metric.ball (0:ℝ) r×ˢ (R×ˢ W))
    have hU:IsOpen U:=(Metric.isOpen_ball.prod (hR.prod hW)).preimage
      (dW p)
    have ln: (1:a0 p)∈U:=by
      change bg p 1∈Metric.ball (0:ℝ) r×ˢ (R×ˢ W)
      have he:bg p 1=(0,1,1):=by
        simp [bg]
      rw [he]
      exact ⟨Metric.mem_ball_self hr,ll,lr⟩
    refine ⟨U,hU,ln,fun v hv n x hx hY hw=> ?_⟩
    change bg p v∈Metric.ball (0:ℝ) r×ˢ (R×ˢ W) at hv
    have hl:=hv.1
    change v.1 1 0∈Metric.ball (0:ℝ) r at hl
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hl
    obtain ⟨h₁,h₂,h₃⟩:=fQ p v hl hv.2.1 hv.2.2 n
    exact lf x hx _ hw hY h₁ h₂ h₃
  have hN:a8 (fun x:o p=>a•x) ν=0:=by
    rw [←hz,cY h0 j hj f _ hX hu]
    exact lu
  let :MeasurableConstSMul (a0 p) (o p):=
    ⟨fun g=> (continuous_const_smul g).measurable⟩
  let e:o p≃ᵐ o p:=MeasurableEquiv.smul (a2 p 1)
  have lk:MeasurePreserving e μ μ:=by
    let c: {r:ℝ//0<r}:=⟨(Real.exp 1)⁻¹,inv_pos.mpr (Real.exp_pos _)⟩
    have h:=bf p ν hh c
    change MeasurePreserving (fun x:o p=>
      ((diag2 c.val c.property.ne',1):a0 p)•x) μ μ at h
    change MeasurePreserving (fun x:o p=>a2 p 1•x) μ μ
    simpa only [c,a2,Nat.cast_one] using h
  exact (k1 e ν lk).symm.trans hN
end a1
end
section
namespace a1
open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology
theorem jw (μ ρ:Measure ℝ) [IsFiniteMeasureOnCompacts μ]
    (x R:ℝ) (level:ℝ≥0∞) (hv:level≠∞)
    (h:∃r:ℝ,0<r∧r<R∧level*μ (closedBall x r)<ρ (closedBall x r)):
    ∃q:ℚ,0< (q:ℝ)∧ (q:ℝ)<R∧
      level*μ (closedBall x (q:ℝ))<ρ (closedBall x (q:ℝ)):=by
  obtain ⟨r,hr,hR,hu⟩:=h
  obtain ⟨q,hz,h0,hq⟩:=Real.exists_seq_rat_strictAnti_tendsto r
  let S (n:ℕ):=closedBall x (q n:ℝ)
  have hS:Antitone S:=fun n m hC=>closedBall_subset_closedBall
    (by exact_mod_cast hz.antitone hC)
  have ht: (⋂n,S n)=closedBall x r:=by
    ext y
    simp only [Set.mem_iInter,S,mem_closedBall]
    exact ⟨fun hy=>ge_of_tendsto' hq hy,fun hy n=>hy.trans (h0 n).le⟩
  have hl:μ (S 0)≠∞:=(isCompact_closedBall _ _).measure_ne_top
  have hh:=tendsto_measure_iInter_atTop (μ:=μ) (fun n=>
    (isClosed_closedBall.measurableSet:MeasurableSet (S n)).nullMeasurableSet) hS ⟨0,hl⟩
  rw [ht] at hh
  have hA:Tendsto (fun n=>level*μ (S n)) atTop (𝓝 (level*μ (closedBall x r))):=
    (ENNReal.continuous_const_mul hv).continuousAt.tendsto.comp hh
  obtain ⟨n,hB,hn⟩:=((hq.eventually (Iio_mem_nhds hR)).and
    (hA.eventually (Iio_mem_nhds hu))).exists
  exact ⟨q n,hr.trans (h0 n),hB,hn.trans_le (measure_mono (closedBall_subset_closedBall (h0 n).le))⟩
def b8 {X:Type*} (h0 restricted:X→Measure ℝ)
    (level:ℝ≥0∞) (R:ℝ):Set X:=
  {x | ∃r:ℝ,0<r∧r<R∧
    level*h0 x (closedBall 0 r)<restricted x (closedBall 0 r)}
theorem iU {X:Type*} [MeasurableSpace X] (ξ:Measure X)
    (h0 restricted:X→Measure ℝ) [∀x,IsFiniteMeasureOnCompacts (h0 x)]
    (level:ℝ≥0∞) (hl:level≠∞) (R:ℝ)
    (hL:∀q:ℚ,AEMeasurable (fun x=>h0 x (closedBall 0 (q:ℝ))) ξ)
    (hN:∀q:ℚ,AEMeasurable (fun x=>restricted x (closedBall 0 (q:ℝ))) ξ):
    NullMeasurableSet (b8 h0 restricted level R) ξ:=by
  let E (q:ℚ):Set X:=if (0:ℝ)<q∧ (q:ℝ)<R then
    {x | level*h0 x (closedBall 0 (q:ℝ))<restricted x (closedBall 0 (q:ℝ))} else ∅
  have hE (q:ℚ):NullMeasurableSet (E q) ξ:=by
    dsimp only [E]
    split_ifs
    · exact nullMeasurableSet_lt
        ((ENNReal.continuous_const_mul hl).measurable.comp_aemeasurable (hL q)) (hN q)
    · exact MeasurableSet.empty.nullMeasurableSet
  have he:b8 h0 restricted level R=⋃q:ℚ,E q:=by
    ext x
    constructor
    · intro hx
      obtain ⟨q,hq,hR,ht⟩:=jw (h0 x) (restricted x) 0 R level hl hx
      refine Set.mem_iUnion.mpr ⟨q,?_⟩
      change x∈if (0:ℝ)<q∧ (q:ℝ)<R then _ else ∅
      rwa [if_pos ⟨hq,hR⟩]
    · intro hx
      obtain ⟨q,hh⟩:=Set.mem_iUnion.mp hx
      dsimp only [E] at hh
      split_ifs at hh with hq
      · exact ⟨q,hq.1,hq.2,hh⟩
      · exact hh.elim
  rw [he]
  exact NullMeasurableSet.iUnion hE
end a1
end
section
namespace a1
open af a9
open Filter Function MeasureTheory Metric Set
open scoped ENNReal
def aR {X:Type*} (τ:X×ℝ→X) (B:Set X) (x:X):Set ℝ:=
  Prod.mk x⁻¹' (τ⁻¹' B)
theorem cT
    (p:ℕ) [Fact p.Prime] [MeasurableSpace (o p)] [BorelSpace (o p)]
    [MeasurableSpace (a4 p)] [BorelSpace (a4 p)]
    (ν:Measure (o p)) [IsFiniteMeasure ν]
    (A:Set (ab p)) (hA:A.Countable)
    (law:o p→Measure ℝ) [∀x,IsFiniteMeasureOnCompacts (law x)]
    (h0:∀ᵐ x∂ν,ax p A x∧ao p ν A x (law x))
    (τ:o p×ℝ→ o p) (hl:Measurable τ)
    {B:Set (o p)} (hB:MeasurableSet B)
    {level:ℝ≥0∞} (hh:level≠∞) (R:ℝ):
    NullMeasurableSet (b8 law (fun x=> (law x).restrict (aR τ B x))
      level R) ν:=by
  have hR (q:ℚ):MeasurableSet (closedBall (0:ℝ) (q:ℝ)):=
    isClosed_closedBall.measurableSet
  apply iU _ _ _ _ hh
  · intro q
    exact bZ p ν A hA law h0 (hR q)
  · intro q
    simp only [Measure.restrict_apply (hR q)]
    exact dO p ν A hA law h0
      ((measurable_snd (hR q)).inter (hl hB))
theorem iW {X:Type*} [MeasurableSpace X] (ν:Measure X)
    (law:X→Measure ℝ) (τ:X×ℝ→X)
    (F:X→X) {a:ℝ} (ha:0<a)
    (hn:∀x t,τ (F x,a*t)=F (τ (x,t)))
    (hr:∀ᵐ x∂ν,∃d:ℝ≥0∞,0<d∧d≠∞∧
      law (F x)=d• (law x).map (fun r:ℝ=>a*r))
    (B:Set X) (level:ℝ≥0∞) (R:ℝ):
    F⁻¹' b8 law (fun x=> (law x).restrict (aR τ B x)) level R=ᵐ[ν]
      b8 law (fun x=> (law x).restrict (aR τ (F⁻¹' B) x)) level (R/a):=by
  filter_upwards [hr] with x hx
  obtain ⟨d,hd,hv,hx⟩:=hx
  let e:=(Homeomorph.mulLeft₀ a ha.ne').toMeasurableEquiv
  have hS (r:ℝ):e⁻¹' closedBall 0 (a*r)=closedBall 0 r:=by
    ext t
    change (a*t∈closedBall 0 (a*r))↔t∈closedBall 0 r
    simp only [mem_closedBall,Real.dist_eq,sub_zero,abs_mul,abs_of_pos ha]
    exact mul_le_mul_iff_right₀ ha
  have hu:e⁻¹' aR τ B (F x)=aR τ (F⁻¹' B) x:=by
    ext t
    change τ (F x,a*t)∈B↔F (τ (x,t))∈B
    rw [hn]
  have hl (r:ℝ):
      (level*law (F x) (closedBall 0 (a*r))<
          ((law (F x)).restrict (aR τ B (F x))) (closedBall 0 (a*r)))↔
        (level*law x (closedBall 0 r)<
          ((law x).restrict (aR τ (F⁻¹' B) x)) (closedBall 0 r)):=by
    rw [Measure.restrict_apply isClosed_closedBall.measurableSet,
      Measure.restrict_apply isClosed_closedBall.measurableSet,hx,
      Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
    change level* (d* (law x).map e (closedBall 0 (a*r)))<
        d* (law x).map e (closedBall 0 (a*r)∩aR τ B (F x))↔_
    rw [e.measurableEmbedding.map_apply,e.measurableEmbedding.map_apply,
      preimage_inter,hS,hu,←mul_left_comm d level]
    exact ENNReal.mul_lt_mul_iff_right hd.ne' hv
  apply propext
  change (∃r:ℝ,0<r∧r<R∧_)↔ (∃r:ℝ,0<r∧r<R/a∧_)
  constructor
  · rintro ⟨s,hs,h0,hh⟩
    refine ⟨s/a,div_pos hs ha,(div_lt_div_iff_of_pos_right ha).2 h0,(hl (s/a)).1 ?_⟩
    have ht:a*(s/a)=s:=by field_simp
    rwa [ht]
  · rintro ⟨s,hs,h0,hh⟩
    exact ⟨a*s,mul_pos ha hs,by rw [mul_comm];exact (lt_div_iff₀ ha).1 h0,(hl s).2 hh⟩
end a1
end
section
namespace a1
open Filter Function MeasureTheory Metric Set ProbabilityTheory
open scoped ENNReal
theorem iJ
    {X:Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [HasBesicovitchCovering X]:
    ∃C:ℕ,∀ (μ ρ:Measure X) (A:Set X) (R:ℝ) (level:ℝ≥0∞),
      (∀x∈A,∃r:ℝ,0<r∧r≤R∧level*μ (closedBall x r)≤ρ (closedBall x r))→
      level*μ A≤ (C:ℝ≥0∞)*ρ univ:=by
  classical
  obtain ⟨C,τ,hE,hC⟩:=HasBesicovitchCovering.no_satelliteConfig (α:=X)
  refine ⟨C,fun μ ρ A R level hn=> ?_⟩
  have hr (x:A):=hn x.val x.property
  choose r h0 hB hl using hr
  let q:Besicovitch.BallPackage A X:=⟨Subtype.val,r,h0,R,hB⟩
  obtain ⟨S,hh,hu⟩:=Besicovitch.exist_disjoint_covering_families hE hC q
  let D (x:A):=closedBall (x:X) (r x)
  let U (i:Fin C):=⋃x:S i,D x.val
  have ht (i:Fin C): (S i).Countable:=
    (hh i).countable_of_nonempty_interior fun x _=>
      (nonempty_ball.2 (h0 x)).mono ball_subset_interior_closedBall
  have hF:A⊆⋃i,U i:=by
    intro x hx
    have h:=hu ⟨⟨x,hx⟩,rfl⟩
    obtain ⟨i,x₀,hz,hm⟩:=mem_iUnion.mp h |>.imp fun _ h=>mem_iUnion₂.mp h
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨⟨x₀,hz⟩,ball_subset_closedBall hm⟩⟩
  have hA (i:Fin C):level*μ (U i)≤ρ univ:=by
    let :Countable (S i):=(ht i).to_subtype
    have hv:Pairwise (Disjoint on (fun j:S i=>D j.val)):=by
      intro a b hab
      exact hh i a.property b.property (fun h=>hab (Subtype.ext h))
    calc
      level*μ (U i)≤level*∑' x:S i,μ (D x.val):=
        by gcongr;exact measure_iUnion_le _
      _=∑' x:S i,level*μ (D x.val):=ENNReal.tsum_mul_left.symm
      _≤∑' x:S i,ρ (D x.val):=ENNReal.tsum_le_tsum fun x=>hl x.val
      _=ρ (U i):=(measure_iUnion hv fun _=>isClosed_closedBall.measurableSet).symm
      _≤ρ univ:=measure_mono (subset_univ _)
  calc
    level*μ A≤level*μ (⋃i,U i):=by gcongr
    _≤level*∑' i:Fin C,μ (U i):=by gcongr;exact measure_iUnion_le _
    _=∑' i:Fin C,level*μ (U i):=ENNReal.tsum_mul_left.symm
    _≤∑' _i:Fin C,ρ univ:=ENNReal.tsum_le_tsum hA
    _=(C:ℝ≥0∞)*ρ univ:=by
      rw [tsum_fintype]
      simp [Finset.sum_const,nsmul_eq_mul]
theorem gx
    {T X:Type*} [MeasurableSpace T] [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [HasBesicovitchCovering X]:
    ∃C:ℕ,∀ (ξ:Measure T) (μ ρ:T→Measure X) (A:T→Set X) (R:ℝ) (level:ℝ≥0∞),
      Measurable (fun u=>μ u (A u))→Measurable (fun u=>ρ u univ)→
      (∀ᵐ u∂ξ,∀x∈A u,∃r:ℝ,0<r∧r≤R∧
        level*μ u (closedBall x r)≤ρ u (closedBall x r))→
      level* (∫⁻ u,μ u (A u)∂ξ)≤ (C:ℝ≥0∞)*∫⁻ u,ρ u univ∂ξ:=by
  obtain ⟨C,hC⟩:=iJ (X:=X)
  refine ⟨C,fun ξ μ ρ A R level hh hl h0=> ?_⟩
  rw [←lintegral_const_mul level hh,←lintegral_const_mul _ hl]
  exact lintegral_mono_ae (h0.mono fun u h=>hC (μ u) (ρ u) (A u) R level h)
theorem gq
    {T X:Type*} [MeasurableSpace T] [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [HasBesicovitchCovering X]:
    ∃C:ℕ,∀ (ξ:Measure T) [SFinite ξ] (κ:Kernel T X) [IsSFiniteKernel κ]
      (A B:Set (T×X)) (_hA:MeasurableSet A) (_hB:MeasurableSet B) (R:ℝ) (level:ℝ≥0∞),
      (∀ᵐ u∂ξ,∀x,(u,x)∈A→∃r:ℝ,0<r∧r≤R∧
        level*κ u (closedBall x r)≤κ u (closedBall x r∩Prod.mk u⁻¹' B))→
      level* (ξ⊗ₘ κ) A≤ (C:ℝ≥0∞)* (ξ⊗ₘ κ) B:=by
  obtain ⟨C,hC⟩:=gx (T:=T) (X:=X)
  refine ⟨C,fun ξ _ κ _ A B hA hB R level hv=> ?_⟩
  let h0 (u:T):=Prod.mk u⁻¹' A
  let hh (u:T):=Prod.mk u⁻¹' B
  let ρ (u:T):=(κ u).restrict (hh u)
  have hl (u:T):ρ u univ=κ u (hh u):=Measure.restrict_apply_univ _
  have hn:Measurable (fun u=>κ u (h0 u)):=Kernel.measurable_kernel_prodMk_left hA
  have ht:Measurable (fun u=>ρ u univ):=by
    simp only [hl]
    exact Kernel.measurable_kernel_prodMk_left hB
  have hz:∀ᵐ u∂ξ,∀x∈h0 u,∃r:ℝ,0<r∧r≤R∧
      level*κ u (closedBall x r)≤ρ u (closedBall x r):=by
    filter_upwards [hv] with u hu x hx
    obtain ⟨r,hr,hR,hE⟩:=hu x hx
    refine ⟨r,hr,hR,?_⟩
    change level*κ u (closedBall x r)≤ (κ u).restrict (hh u) (closedBall x r)
    rw [Measure.restrict_apply isClosed_closedBall.measurableSet]
    exact hE
  rw [Measure.compProd_apply hA,Measure.compProd_apply hB]
  simpa only [hl] using hC ξ (fun u=>κ u) ρ h0 R level hn ht hz
theorem g6
    {T X:Type*} [MeasurableSpace T] [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [HasBesicovitchCovering X]:
    ∃C:ℕ,∀ (ξ:Measure T) [SFinite ξ] (κ:Kernel T X) [IsSFiniteKernel κ]
      (A B:Set (T×X)) (_hA:NullMeasurableSet A (ξ⊗ₘ κ)) (_hB:MeasurableSet B)
      (R:ℝ) (level:ℝ≥0∞),
      (∀ᵐ q∂(ξ⊗ₘ κ),q∈A→∃r:ℝ,0<r∧r≤R∧
        level*κ q.1 (closedBall q.2 r)≤κ q.1 (closedBall q.2 r∩Prod.mk q.1⁻¹' B))→
      level* (ξ⊗ₘ κ) A≤ (C:ℝ≥0∞)* (ξ⊗ₘ κ) B:=by
  obtain ⟨C,hC⟩:=gq (T:=T) (X:=X)
  refine ⟨C,fun ξ _ κ _ A B hA hB R level hl=> ?_⟩
  obtain ⟨h0,hu,hr,hh⟩:=hA.exists_measurable_subset_ae_eq
  obtain ⟨N,hN,hz,ht⟩:=exists_measurable_superset_of_null (ae_iff.1 hl)
  let D:=h0\N
  have hD:MeasurableSet D:=hr.diff hz
  have hv:D=ᵐ[ξ⊗ₘ κ] A:=by
    filter_upwards [hh,measure_eq_zero_iff_ae_notMem.1 ht] with q hq hE
    change (q∈h0)=(q∈A) at hq
    change (q∈h0∧q∉N)=(q∈A)
    rw [hq]
    exact propext (and_iff_left hE)
  rw [←measure_congr hv]
  apply hC ξ κ D B hD hB R level
  filter_upwards [] with u x hx
  by_contra hn
  exact hx.2 (hN (fun h=>hn (h (hu hx.1))))
end a1
end
section
namespace a1
open af a9
open Filter Function MeasureTheory MeasureTheory.Measure Metric ProbabilityTheory Set Topology
open scoped ENNReal ProbabilityTheory
variable (p:ℕ) [Fact p.Prime]
variable [MeasurableSpace (o p)] [BorelSpace (o p)]
variable [MeasurableSpace (a4 p)] [BorelSpace (a4 p)]
noncomputable abbrev aI:o p×ℝ→ o p:=
  fun q=>a5 p q.2•q.1
theorem i7:
    ∃C:ℕ,∀ (ν:Measure (o p)) [IsFiniteMeasure ν]
      (A:Set (ab p)) (_hA:A.Countable)
      (law:o p→Measure ℝ) [∀x,IsFiniteMeasureOnCompacts (law x)]
      (_hGood:∀ᵐ x∂ν,ax p A x∧ao p ν A x (law x))
      (B:ab p) (_hB:B∈A)
      (V D:Set (o p)) (_hV:MeasurableSet V) (_hD:MeasurableSet D)
      (R:ℝ) (level:ℝ≥0∞) (_hlevel:level≠∞)
      (_hVfit:∀x∈V,∃q:B.domain p,B.ay p q=x∧b2 p B q R),
        level*ν ((b8 law (fun x=>
          (law x).restrict (aR (aI p) D x)) level R)∩V)≤
            (C:ℝ≥0∞)*ν (D∩range (B.ay p)):=by
  obtain ⟨C,hC⟩:=g6
    (T:=a4 p) (X:=ℝ)
  refine ⟨C,fun ν _ A hA law _ hz B hB V D hV hD R level hZ hJ=> ?_⟩
  let φ:=ai p B.center
  have hl:Measurable φ:=(cV p B.center).measurable
  let μ:=aG p ν B.center B.transverse B.longitudinal
  let ξ:=μ.map Prod.fst
  let κ:=au μ
  have hu:ξ⊗ₘ κ=μ:=bq μ
  let U:=range (B.ay p)
  have lk:MeasurableSet U:=B.isOpenEmbedding.isOpen_range.measurableSet
  have hn:μ.map φ=ν.restrict U:=
    ez p ν B.center B.transverse B.longitudinal B.isOpenEmbedding
  have hQ:QuasiMeasurePreserving φ μ ν:=
    ⟨hl,hn▸Measure.absolutelyContinuous_restrict⟩
  let H:=b8 law (fun x=> (law x).restrict (aR (aI p) D x))
    level R
  have hH:NullMeasurableSet H ν:=
    cT p ν A hA law hz (aI p)
      (cj p).measurable hD hZ R
  have hK:NullMeasurableSet (H∩V) ν:=hH.inter hV.nullMeasurableSet
  have hSub:H∩V⊆U:=fun x hx=>by
    obtain ⟨q,hq,_⟩:=hJ x hx.2
    exact ⟨q,hq⟩
  have hX:μ (φ⁻¹' (H∩V))=ν (H∩V):=by
    have h:=hK.mono_ac (show μ.map φ≪ν from hQ.absolutelyContinuous)
    rw [←Measure.map_apply₀ hl.aemeasurable h,hn,Measure.restrict_apply' lk,
      inter_eq_left.mpr hSub]
  have hU:μ (φ⁻¹' D)=ν (D∩U):=by
    rw [←Measure.map_apply hl hD,hn,Measure.restrict_apply hD]
  rw [←hX,←hU,←hu]
  apply hC ξ κ _ _ (hu.symm▸hK.preimage hQ) (hl hD) R level
  rw [hu]
  have lf:∀ᵐ q∂μ,q∈B.domain p:=by
    change ∀ᵐ q∂((ν.comap (B.ay p)).map Subtype.val),q∈B.domain p
    exact (ae_map_iff measurable_subtype_coe.aemeasurable (B.cP p).measurableSet).2
      (Eventually.of_forall Subtype.property)
  have hT:=iB p ν A hA law hz
  filter_upwards [lf,hQ.tendsto_ae.eventually hT] with q hq hO hN
  obtain ⟨q',heq,lg⟩:=hJ (φ q) hN.2
  let y:B.domain p:=⟨q,hq⟩
  have he:B.ay p y=φ q:=rfl
  have hy:q'=y:=B.isOpenEmbedding.injective (heq.trans he.symm)
  obtain ⟨c,hc,ll,lh⟩:=hO B hB y he R (hy▸lg)
  obtain ⟨r,hr,hR,h0⟩:=hN.1
  let S:=closedBall (0:ℝ) r
  let W:=aR (aI p) D (φ q)
  let I:=Ioo (-R) R
  have hS:MeasurableSet S:=isClosed_closedBall.measurableSet
  have hW:MeasurableSet W:=measurable_prodMk_left
    ((cj p).measurable hD)
  have hM:S⊆I:=by
    intro t ht
    change |t-0| ≤r at ht
    have hb:=abs_lt.mp ((by simpa only [sub_zero] using ht: |t| ≤r).trans_lt hR)
    exact ⟨hb.1,hb.2⟩
  let η:=aH p ν B y
  let hh:=law (φ q)
  have hF (E:Set ℝ) (hE:MeasurableSet E) (lj:E⊆I):hh E=c*η E:=by
    have h:=congrArg (fun m:Measure ℝ=>m E) lh
    change hh.restrict I E=(c•η.restrict I) E at h
    rw [Measure.restrict_apply hE,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hE,
      inter_eq_left.mpr lj] at h
    exact h
  change level*hh S<hh.restrict W S at h0
  rw [Measure.restrict_apply hS,hF S hS hM,
    hF (S∩W) (hS.inter hW) (inter_subset_left.trans hM),←mul_left_comm c level,
    ENNReal.mul_lt_mul_iff_right hc.ne' ll] at h0
  have ih: (fun t:ℝ=>t-q.2)⁻¹' S=closedBall q.2 r:=by
    ext t
    simp only [mem_preimage,S,mem_closedBall,Real.dist_eq,sub_zero]
  have hY: (fun t:ℝ=>t-q.2)⁻¹' W=Prod.mk q.1⁻¹' (φ⁻¹' D):=by
    ext t
    change a5 p (t-q.2)•φ q∈D↔φ (q.1,t)∈D
    obtain ⟨u,s⟩:=q
    dsimp [φ]
    rw [cW,add_sub_cancel]
  change level* ((κ q.1).map (fun t=>t-q.2)) S<
    ((κ q.1).map (fun t=>t-q.2)) (S∩W) at h0
  have hv:Measurable (fun t:ℝ=>t-q.2):=measurable_id.sub_const _
  rw [Measure.map_apply hv hS,Measure.map_apply hv (hS.inter hW),
    preimage_inter,ih,hY] at h0
  exact ⟨r,hr,hR.le,h0.le⟩
end a1
end
section
namespace a1
open Filter Function MeasureTheory Set Finset
open scoped ENNReal Topology
theorem iT {X ι:Type*} [MeasurableSpace X] [Fintype ι]
    (μ:Measure X) (A B:Set X) (V U:ι→Set X) (h0:A⊆⋃i,V i)
    (level C:ℝ≥0∞) (hh:∀i,level*μ (A∩V i)≤C*μ (B∩U i)):
    level*μ A≤ ((Fintype.card ι:ℝ≥0∞)*C)*μ B:=by
  have hl:A⊆⋃i,A∩V i:=by
    intro x hx
    obtain ⟨i,hi⟩:=Set.mem_iUnion.mp (h0 hx)
    exact Set.mem_iUnion.mpr ⟨i,hx,hi⟩
  calc
    level*μ A≤level*∑i,μ (A∩V i):=by
      gcongr
      exact (measure_mono hl).trans (measure_iUnion_fintype_le _ _)
    _=∑i,level*μ (A∩V i):=Finset.mul_sum _ _ _
    _≤∑_i:ι,C*μ B:=
      Finset.sum_le_sum fun i _=> (hh i).trans (by gcongr;exact Set.inter_subset_left)
    _=_:=by simp [Finset.sum_const,nsmul_eq_mul,mul_assoc]
theorem g2 {X:Type*} [MeasurableSpace X]
    (μ:Measure X) {F:X→X} (hF:MeasurePreserving F μ μ)
    (H:Set X→ℝ→Set X) (hl:∀B,Monotone (H B))
    (hH:∀B R,MeasurableSet B→NullMeasurableSet (H B R) μ)
    {a h0:ℝ} (ha:0<a) (hz:a<1) (hv:0<h0)
    (hu:∀B R,MeasurableSet B→F⁻¹' H B R=ᵐ[μ] H (F⁻¹' B) (a*R))
    (level C:ℝ≥0∞) (ht:∀B,MeasurableSet B→level*μ (H B h0)≤C*μ B)
    (B:Set X) (hB:MeasurableSet B):
    level*μ (⋃n:ℕ,H B (n+1))≤C*μ B:=by
  let D (n:ℕ):=((F^[n])⁻¹' B)
  have hh (n:ℕ):MeasurableSet (D n):=(hF.measurable.iterate n) hB
  have hr (n:ℕ):μ (D n)=μ B:=(hF.iterate n).measure_preimage hB.nullMeasurableSet
  have hn (n:ℕ) (R:ℝ):μ (H B R)=μ (H (D n) (a^n*R)):=by
    induction n with
    | zero=>simp [D]
    | succ n ih=>
      rw [ih]
      have h:=hF.measure_preimage (hH (D n) (a^n*R) (hh n))
      rw [←h,measure_congr (hu (D n) (a^n*R) (hh n))]
      have hD:F⁻¹' D n=D (n+1):=by
        change F⁻¹' ((F^[n])⁻¹' B)=(F^[n+1])⁻¹' B
        rw [iterate_succ,←preimage_comp]
      rw [hD,pow_succ',mul_assoc]
  have hbound (R:ℝ):level*μ (H B R)≤C*μ B:=by
    have hA:Tendsto (fun n:ℕ=>a^n*R) atTop (𝓝 0):=by
      simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one ha.le hz).mul_const R
    obtain ⟨n,hC⟩:=(hA.eventually (Iio_mem_nhds hv)).exists
    rw [hn n R,←hr n]
    refine _root_.le_trans ?_ (ht _ (hh n))
    gcongr
    exact hl _ (show a^n*R≤h0 from hC.le)
  have hm:Monotone (fun n:ℕ=>H B (n+1)):=by
    intro n m hE
    exact hl B (by exact_mod_cast Nat.succ_le_succ hE)
  rw [hm.measure_iUnion,ENNReal.mul_iSup]
  exact iSup_le fun n=>hbound _
end a1
end
section
namespace a1
open af a9
open Filter Function MeasureTheory MeasureTheory.Measure Metric Set Topology
open scoped ENNReal
variable (p:ℕ) [Fact p.Prime]
theorem jm {K:Set (o p)} (hK:IsCompact K):
    ∃ (R:ℝ) (N:ℕ) (B:Fin N→ab p)
      (V:Fin N→Set (o p)),
      0<R∧K⊆⋃j,V j∧∀j,IsOpen (V j)∧
        ∀x∈V j,∃q: (B j).domain p,(B j).ay p q=x∧b2 p (B j) q R:=by
  classical
  obtain ⟨r,hr,ht⟩:=e6 p hK
  have hv (x:K):=ht x.val x.property
  choose g U I z t hU hI hz _ hh hu hl using hv
  let B (x:K):ab p:=⟨g x,U x,I x,hU x,hI x,hl x⟩
  let J (x:K):=Ioo (t x-r/2) (t x+r/2)
  let V (x:K):=range (fun q:U x×ˢ J x=>ai p (g x) q.val)
  have hn (x:K):J x⊆I x:=fun s hs=>hh x ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hV (x:K):IsOpen (V x):=by
    have hA:U x×ˢ J x⊆U x×ˢ I x:=fun q hq=> ⟨hq.1,hn x hq.2⟩
    exact ((hl x).comp (Topology.IsOpenEmbedding.inclusion hA
      (((hU x).prod isOpen_Ioo).preimage continuous_subtype_val))).isOpen_range
  have hB (x:K):x.val∈V x:=
    ⟨⟨(z x,t x),hz x,by exact ⟨by dsimp [J];linarith,by dsimp [J];linarith⟩⟩,hu x⟩
  obtain ⟨F,hF⟩:=hK.elim_finite_subcover V hV
    (fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,hB ⟨x,hx⟩⟩)
  let e:=Fintype.equivFin (↑F:Type _)
  let σ (j:Fin (Fintype.card (↑F:Type _))):K:=(e.symm j).val
  refine ⟨r/2,_,B∘σ,V∘σ,by positivity,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,hC⟩:=mem_iUnion₂.mp (hF hx)
    exact mem_iUnion.mpr ⟨e ⟨i,hi⟩,by simpa only [comp_apply,σ,Equiv.symm_apply_apply] using hC⟩
  · intro j
    refine ⟨hV _,fun x hx=> ?_⟩
    obtain ⟨q,hq⟩:=hx
    refine ⟨⟨q.val,q.property.1,hn _ q.property.2⟩,hq,?_⟩
    intro s hs
    have h0:=q.property.2
    change q.val.2∈Ioo (t (σ j)-r/2) (t (σ j)+r/2) at h0
    exact hh (σ j) ⟨by linarith [h0.1,hs.1],by linarith [h0.2,hs.2]⟩
variable [MeasurableSpace (o p)] [BorelSpace (o p)]
variable [MeasurableSpace (a4 p)] [BorelSpace (a4 p)]
theorem i2
    (ν:Measure (o p)) [IsFiniteMeasure ν]
    (A:Set (ab p)) (hA:A.Countable)
    (law:o p→Measure ℝ) [∀x,IsFiniteMeasureOnCompacts (law x)]
    (hh:∀ᵐ x∂ν,ax p A x∧ao p ν A x (law x))
    (F:o p→ o p) (hF:MeasurePreserving F ν ν)
    {a:ℝ} (ha:1<a)
    (hz:∀x t,aI p (F x,a*t)=F (aI p (x,t)))
    (hM:∀ᵐ x∂ν,∃d:ℝ≥0∞,0<d∧d≠∞∧
      law (F x)=d• (law x).map (fun r:ℝ=>a*r))
    {K:Set (o p)} (hK:∀ᵐ x∂ν,x∈K)
    {h0:ℝ} (hH:0<h0) {N:ℕ} (B:Fin N→ab p)
    (V:Fin N→Set (o p)) (hB:∀j,B j∈A)
    (hV:∀j,IsOpen (V j)) (ht:K⊆⋃j,V j)
    (hn:∀j x,x∈V j→∃q: (B j).domain p,
      (B j).ay p q=x∧b2 p (B j) q h0):
    ∃C:ℕ,∀ {D:Set (o p)},MeasurableSet D→
      ∀level:ℝ≥0∞,level≠∞→
        level*ν (⋃n:ℕ,b8 law (fun x=> (law x).restrict
          (aR (aI p) D x)) level (n+1))≤ (C:ℝ≥0∞)*ν D:=by
  obtain ⟨C,hC⟩:=i7 p
  refine ⟨N*C,fun {D} hD level hlevel=> ?_⟩
  let H (D:Set (o p)) (R:ℝ):=
    b8 law (fun x=> (law x).restrict (aR (aI p) D x)) level R
  have hS (D:Set (o p)) (R:ℝ) (hN:MeasurableSet D):
      NullMeasurableSet (H D R) ν:=
    cT p ν A hA law hh (aI p)
      (cj p).measurable hN hlevel R
  have hE (D:Set (o p)):Monotone (H D):=by
    intro r s hO x hx
    obtain ⟨ρ,hQ,hr,hJ⟩:=hx
    exact ⟨ρ,hQ,hr.trans_le hO,hJ⟩
  have hv (D:Set (o p)) (R:ℝ) (_hD:MeasurableSet D):
      F⁻¹' H D R=ᵐ[ν] H (F⁻¹' D) (a⁻¹*R):=by
    rw [mul_comm,←div_eq_mul_inv]
    exact iW ν law (aI p) F
      (zero_lt_one.trans ha) hz hM D level R
  have hu (D:Set (o p)) (hD:MeasurableSet D):
      level*ν (H D h0)≤ (↑(N*C):ℝ≥0∞)*ν D:=by
    rw [←measure_inter_eq_of_ae hK (s:=H D h0),inter_comm K]
    have hSub:H D h0∩K⊆⋃i,V i:=inter_subset_right.trans ht
    have hl (j:Fin N):level*ν ((H D h0∩K)∩V j)≤
        (C:ℝ≥0∞)*ν (D∩range ((B j).ay p)):=by
      calc
        _≤level*ν (H D h0∩V j):=by
          gcongr
          exact inter_subset_left
        _≤_:=hC ν A hA law hh (B j) (hB j) (V j) D (hV j).measurableSet hD
          h0 level hlevel (hn j)
    simpa only [Fintype.card_fin,Nat.cast_mul] using
      iT ν (H D h0∩K) D V (fun j=>range ((B j).ay p))
        hSub level (C:ℝ≥0∞) hl
  exact g2 ν hF H hE hS
    (inv_pos.mpr (zero_lt_one.trans ha)) (inv_lt_one_of_one_lt₀ ha) hH hv level _ hu D hD
end a1
end
section
namespace a1
open af a9
open Filter Function Matrix MeasureTheory MeasureTheory.Measure Set
open Matrix.SpecialLinearGroup
open scoped ENNReal MatrixGroups
variable (p:ℕ) [Fact p.Prime]
variable [MeasurableSpace (o p)] [BorelSpace (o p)]
variable [MeasurableSpace (a4 p)] [BorelSpace (a4 p)]
theorem dJ
    (ν:ProbabilityMeasure (o p)) (hz:aJ p ν)
    {K:Set (o p)} (hK:IsCompact K) (hN: (ν:Measure (o p)) K=1)
    (A:Set (ab p)) (hA:A.Countable)
    (law:o p→Measure ℝ)
    (hE:∀ᵐ x∂(ν:Measure (o p)),ax p A x∧
      ao p (ν:Measure (o p)) A x (law x))
    (a:ℝ) (ha:a≠0) (b:SL(2,ℚ_[p]))
    (hn:MeasurePreserving (fun x:o p=> ((diag2 a ha,b):a0 p)•x)
      (ν:Measure (o p)) ν):
    ∀ᵐ x∂(ν:Measure (o p)),∃d:ℝ≥0∞,0<d∧d≠∞∧
      law (((diag2 a ha,b):a0 p)•x)=d• (law x).map (fun r:ℝ=>a^2*r):=by
  let μ:Measure (o p):=ν
  obtain ⟨A',hh,_,hSub,hv,hC⟩:=
    dI p ν hz hK hN hA
      (fun _:Unit=> ⟨a,ha⟩) (fun _=>b) (fun _=>hn)
  have hl:law=ᵐ[μ] hh:=by
    filter_upwards [hE,hv] with x hx h0
    have ht:ao p μ A x (hh x):=by
      refine ⟨h0.2.1,h0.2.2.1,h0.2.2.2.1,?_⟩
      intro n B hB q hq hM
      exact h0.2.2.2.2 n B (hSub hB) q hq hM
    exact ao.unique p μ A x hx.1 hx.2 ht
  have hu:=hn.quasiMeasurePreserving.tendsto_ae.eventually hl
  filter_upwards [hl,hu,hC] with x hx hr hJ
  obtain ⟨d,hF,hH,hd⟩:=hJ ()
  refine ⟨d,hF,hH,?_⟩
  change law (((diag2 a ha,b):a0 p)•x)=hh (((diag2 a ha,b):a0 p)•x) at hr
  exact hr.trans (hd.trans (congrArg (fun m:Measure ℝ=>d•m.map (fun r:ℝ=>a^2*r)) hx.symm))
theorem fG
    (ν:ProbabilityMeasure (o p)) (hh:aJ p ν)
    (hr:b5 (aP p) ν)
    {K:Set (o p)} (hK:IsCompact K) (hN: (ν:Measure (o p)) K=1)
    (A:Set (ab p)) (hA:A.Countable)
    (law:o p→Measure ℝ)
    (hn:∀ᵐ x∂(ν:Measure (o p)),ax p A x∧
      ao p (ν:Measure (o p)) A x (law x)):
    (∀ᵐ x∂(ν:Measure (o p)),law x univ≠∞)∨
      (∀ᵐ x∂(ν:Measure (o p)),law x univ=∞):=by
  let μ:Measure (o p):=ν
  let B:Set (o p):={x | law x univ≠∞}
  have hB:NullMeasurableSet B μ:=by
    have H:=bZ p μ A hA law hn MeasurableSet.univ
    exact H.nullMeasurableSet_preimage (measurableSet_singleton (∞:ℝ≥0∞)).compl
  have hInv (c:aQ):aP p c⁻¹' B=ᵐ[μ] B:=by
    let a:ℝ:=((c.2:ℝ)* (p:ℝ)^c.1)⁻¹
    have ha:a≠0:=
      inv_ne_zero (mul_ne_zero (zero_lt_one.trans_le c.2.property).ne'
        (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out (p:=p.Prime)).ne_zero)))
    let b:=(ar p c.1 c.2 c.2.property).2
    have hF:=dJ p ν hh hK hN A hA law hn
      a ha b (hh c)
    filter_upwards [hF] with x hx
    obtain ⟨d,hC,hE,hd⟩:=hx
    have H:=congrArg (fun m:Measure ℝ=>m univ) hd
    have ht:Measurable (fun r:ℝ=>a^2*r):=measurable_const.mul measurable_id
    change (law (aP p c x)) univ=(d• (law x).map (fun r:ℝ=>a^2*r)) univ at H
    rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply ht MeasurableSet.univ,preimage_univ] at H
    change ((law (aP p c x)) univ≠∞)=((law x) univ≠∞)
    rw [H]
    exact propext (not_congr (by simp [ENNReal.mul_eq_top,hC.ne',hE]))
  obtain ⟨D,_,hD,h0⟩:=hB.exists_measurable_superset_ae_eq
  have hu (c:aQ):aP p c⁻¹' D=ᵐ[μ] D:=by
    have hv:aP p c⁻¹' D=ᵐ[μ] aP p c⁻¹' B:=
      (hh c).quasiMeasurePreserving.tendsto_ae.eventually h0
    exact hv.trans ((hInv c).trans h0.symm)
  rcases hr D hD hu with hz | hM
  · right
    have hl:μ B=0:=(measure_congr h0.symm).trans hz
    have hJ:∀ᵐ x∂μ,x∉B:=measure_eq_zero_iff_ae_notMem.mp hl
    exact hJ.mono fun _ hx=>not_not.mp hx
  · left
    have hl:μ Dᶜ=0:=by
      rw [measure_compl hD (measure_ne_top μ _),measure_univ,hM,tsub_self]
    have hH:∀ᵐ x∂μ,x∈D:=mem_ae_iff.mpr hl
    filter_upwards [hH,h0] with x hx hO
    change x∈B
    exact hO.mp hx
end a1
end
section
namespace a1
open af a9
open Filter Function Matrix MeasureTheory Set Topology
open Matrix.SpecialLinearGroup
open scoped ENNReal MatrixGroups
variable (p:ℕ) [Fact p.Prime]
theorem j3 (a:ℝ) (ha:a≠0)
    (x:o p) (t:ℝ):
    aI p (((diag2 a ha,1):a0 p)•x,a^2*t)=
      ((diag2 a ha,1):a0 p)•aI p (x,t):=by
  let g:a0 p:=(diag2 a ha,1)
  change a5 p (a^2*t)• (g•x)=g• (a5 p t•x)
  rw [←mul_smul,←mul_smul]
  congr 1
  apply Prod.ext
  · apply Subtype.ext
    change (transvection (i:=(0:Fin 2)) (j:=1) zero_ne_one (a^2*t)*diag2 a ha).val=
      (diag2 a ha*transvection (i:=(0:Fin 2)) (j:=1) zero_ne_one t).val
    rw [coe_mul,coe_mul,diag2_coe']
    ext i j
    fin_cases i<;>fin_cases j<;>
      simp [transvection_coe,Matrix.single,Matrix.mul_apply,Fin.sum_univ_two]
    all_goals field_simp [ha]
  · rfl
variable [MeasurableSpace (o p)] [BorelSpace (o p)]
variable [MeasurableSpace (a4 p)] [BorelSpace (a4 p)]
theorem gI
    (ν:ProbabilityMeasure (o p)) (h0:aJ p ν)
    {K:Set (o p)} (hK:IsCompact K) (hn: (ν:Measure (o p)) K=1)
    (A:Set (ab p)) (hA:A.Countable)
    (law:o p→Measure ℝ) [∀x,IsFiniteMeasureOnCompacts (law x)]
    (hh:∀ᵐ x∂(ν:Measure (o p)),ax p A x∧
      ao p (ν:Measure (o p)) A x (law x))
    {hl:ℝ} (hu:0<hl) {N:ℕ} (B:Fin N→ab p)
    (V:Fin N→Set (o p)) (hB:∀j,B j∈A)
    (hV:∀j,IsOpen (V j)) (ht:K⊆⋃j,V j)
    (hr:∀j x,x∈V j→∃q: (B j).domain p,
      (B j).ay p q=x∧b2 p (B j) q hl):
    ∃C:ℕ,∀ {D:Set (o p)},MeasurableSet D→
      ∀level:ℝ≥0∞,level≠∞→
        level* (ν:Measure (o p)) (⋃n:ℕ,b8 law (fun x=>
          (law x).restrict (aR (aI p) D x)) level (n+1))≤
            (C:ℝ≥0∞)* (ν:Measure (o p)) D:=by
  let :T2Space (o p):=sliceQuotient_t2SpaceHH2 p
  let μ:Measure (o p):=ν
  let a: {r:ℝ//0<r}:=⟨2,by norm_num⟩
  let F (x:o p):=((diag2 a.val a.property.ne',1):a0 p)•x
  have hF:MeasurePreserving F μ μ:=
    bf p ν h0 a
  have hv:=dJ p ν h0 hK hn A hA law
    hh a.val a.property.ne' 1 hF
  have hz:∀ᵐ x∂μ,x∈K:=by
    apply mem_ae_iff.mpr
    change μ Kᶜ=0
    rw [measure_compl hK.isClosed.measurableSet (measure_ne_top μ _),measure_univ,hn,tsub_self]
  exact i2 p μ A hA law hh F hF
    (show 1<a.val^2 by norm_num [a]) (j3 p a.val a.property.ne')
    hv hz hu B V hB hV ht hr
end a1
end
section
namespace a1
open av af a9
open Filter Function MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal
def ba (μ:Measure ℝ) (ρ r:ℝ):Prop:=
  2*μ (Icc (-(ρ*r)) (ρ*r))<μ (Icc (-r) r)
theorem iG
    (μ:Measure ℝ) {a:ℝ} (ha:0<a) {d:ℝ≥0∞} (hh:d≠0) (hl:d≠∞)
    (ρ r:ℝ):
    ba (d•μ.map (fun x:ℝ=>a*x)) ρ (a*r)↔
      ba μ ρ r:=by
  have hM:Measurable (fun x:ℝ=>a*x):=measurable_const.mul measurable_id
  have hn (s:ℝ): (fun x:ℝ=>a*x)⁻¹' Icc (-(a*s)) (a*s)=Icc (-s) s:=by
    ext t
    change (-(a*s)≤a*t∧a*t≤a*s)↔-s≤t∧t≤ s
    rw [←mul_neg,mul_le_mul_iff_right₀ ha,mul_le_mul_iff_right₀ ha]
  have h0 (s:ℝ):
      (d•μ.map (fun x:ℝ=>a*x)) (Icc (-(a*s)) (a*s))=d*μ (Icc (-s) s):=by
    rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply hM measurableSet_Icc,hn]
  unfold ba
  rw [show ρ*(a*r)=a*(ρ*r) by ring,h0,h0,←mul_left_comm d 2]
  exact ENNReal.mul_lt_mul_iff_right hh hl
variable (p:ℕ) [Fact p.Prime]
theorem gm
    (law:o p→Measure ℝ) (x:o p) (n k:ℕ) (ρ:ℝ)
    (ht:∃d:ℝ≥0∞,0<d∧d≠∞∧law (a2 p k• (a2 p n•x))=
      d• (law (a2 p n•x)).map (fun r:ℝ=> ((Real.exp k)⁻¹)^2*r))
    (h0:ba (law (a2 p (n+k)•x)) ρ 1):
    ba (law (a2 p n•x)) ρ (Real.exp (2*(k:ℝ))):=by
  have hh:a2 p k• (a2 p n•x)=a2 p (n+k)•x:=by
    rw [←mul_smul,←bT p k,←bT p n,←pow_add,
      Nat.add_comm k n,bT]
  obtain ⟨d,hl,hn,hd⟩:=ht
  rw [←hh,hd] at h0
  let a:=((Real.exp k)⁻¹)^2
  have ha:0<a:=pow_pos (inv_pos.mpr (Real.exp_pos _)) _
  have hr:a*Real.exp (2*(k:ℝ))=1:=by
    dsimp [a]
    rw [two_mul,Real.exp_add,←pow_two,←mul_pow,inv_mul_cancel₀ (Real.exp_ne_zero _),one_pow]
  rw [←hr] at h0
  exact (iG (law (a2 p n•x)) ha hl.ne' hn ρ
    (Real.exp (2*(k:ℝ)))).mp h0
theorem gk {m i:ℕ} (hi:i≤ m):
    Real.exp (2*((m-i:ℕ):ℝ))=Real.exp (-(2*(i:ℝ)))*Real.exp (2*(m:ℝ)):=by
  rw [Nat.cast_sub hi,←Real.exp_add]
  congr 1
  ring
end a1
end
section
namespace a1
open af a9
open Filter Function MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal
def bm {X:Type*} (law:X→Measure ℝ) (τ:X×ℝ→X)
    (L:Set X) (x:X):Prop:=
  ∀r:ℝ,0<r→
    law x (closedBall 0 r∩aR τ Lᶜ x)≤ (1/16:ℝ≥0∞)*law x (closedBall 0 r)
theorem jO {X:Type*} (law:X→Measure ℝ) (τ:X×ℝ→X)
    (L:Set X):
    {x | bm law τ L x}ᶜ=⋃n:ℕ,
      b8 law (fun x=> (law x).restrict (aR τ Lᶜ x)) (1/16) (n+1):=by
  ext x
  simp only [Set.mem_compl_iff,Set.mem_ofPred_eq,Set.mem_iUnion,bm]
  push Not
  constructor
  · rintro ⟨r,hr,h0⟩
    obtain ⟨n,hn⟩:=exists_nat_gt r
    refine ⟨n,r,hr,hn.trans (by linarith),?_⟩
    rw [Measure.restrict_apply isClosed_closedBall.measurableSet]
    exact h0
  · rintro ⟨n,r,hr,_,h0⟩
    rw [Measure.restrict_apply isClosed_closedBall.measurableSet] at h0
    exact ⟨r,hr,h0⟩
theorem jz
    (p:ℕ) [Fact p.Prime] [MeasurableSpace (o p)] [BorelSpace (o p)]
    [MeasurableSpace (a4 p)] [BorelSpace (a4 p)]
    (ν:Measure (o p)) [IsFiniteMeasure ν]
    (A:Set (ab p)) (hA:A.Countable)
    (law:o p→Measure ℝ) [∀x,IsFiniteMeasureOnCompacts (law x)]
    (hh:∀ᵐ x∂ν,ax p A x∧ao p ν A x (law x))
    (C:ℕ)
    (hl:∀ {D:Set (o p)},MeasurableSet D→
      ∀level:ℝ≥0∞,level≠∞→
        level*ν (⋃n:ℕ,b8 law (fun x=> (law x).restrict
          (aR (aI p) D x)) level (n+1))≤ (C:ℝ≥0∞)*ν D)
    {L:Set (o p)} (hL:MeasurableSet L):
    let G:={x | bm law (aI p) L x}
    NullMeasurableSet G ν∧ν Gᶜ≤ (16:ℝ≥0∞)* (C:ℝ≥0∞)*ν Lᶜ:=by
  let G:={x | bm law (aI p) L x}
  have h0:=jO law (aI p) L
  have hc: (1/16:ℝ≥0∞)≠∞:=by
    norm_num
  have hm:NullMeasurableSet Gᶜ ν:=by
    rw [h0]
    exact NullMeasurableSet.iUnion fun n=>
      cT p ν A hA law hh (aI p)
        (cj p).measurable hL.compl hc (n+1)
  refine ⟨by simpa only [compl_compl] using hm.compl,?_⟩
  have h:=hl hL.compl (1/16) hc
  rw [←h0] at h
  change ν Gᶜ≤ (16:ℝ≥0∞)* (C:ℝ≥0∞)*ν Lᶜ
  have hId: (16:ℝ≥0∞)* (1/16)=1:=by
    rw [one_div]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  calc
    ν Gᶜ=16* ((1/16)*ν Gᶜ):=by rw [←mul_assoc,hId,one_mul]
    _≤_:=by rw [mul_assoc];gcongr
theorem g0 {X:Type*}
    (law:X→Measure ℝ) (τ:X×ℝ→X) (L:Set X)
    (x y:X) [IsFiniteMeasureOnCompacts (law x)] (heq:law x=law y)
    (hx:bm law τ L x) (hy:bm law τ L y)
    {ρ r:ℝ} (hr:0<r)
    (hz:ba (law x) ρ r):
    ∃t:ℝ,ρ*r< |t| ∧ |t| ≤r∧τ (x,t)∈L∧τ (y,t)∈L:=by
  let μ:=law x
  let S:=closedBall (0:ℝ) r
  let I:=closedBall (0:ℝ) (ρ*r)
  let X₁:=S∩aR τ Lᶜ x
  let X₂:=S∩aR τ Lᶜ y
  have hA (s:ℝ):closedBall (0:ℝ) s=Icc (-s) s:=by
    ext t
    simp only [mem_closedBall,Real.dist_eq,sub_zero,abs_le,mem_Icc]
  have hD:2*μ I<μ S:=by simpa only [μ,S,I,hA,ba] using hz
  have h0:μ S≠∞:=(isCompact_closedBall _ _).measure_ne_top
  have hl:μ I≠∞:=(isCompact_closedBall _ _).measure_ne_top
  have hh:μ X₁≠∞:=((measure_mono inter_subset_left).trans_lt (lt_top_iff_ne_top.mpr h0)).ne
  have hu:μ X₂≠∞:=((measure_mono inter_subset_left).trans_lt (lt_top_iff_ne_top.mpr h0)).ne
  have hC:μ X₁≤ (1/16:ℝ≥0∞)*μ S:=hx r hr
  have hE:μ X₂≤ (1/16:ℝ≥0∞)*μ S:=by rw [show μ=law y from heq];exact hy r hr
  by_contra hJ
  have hSub:S⊆I∪ (X₁∪X₂):=by
    intro t ht
    by_cases hi:t∈I
    · exact Or.inl hi
    · right
      have hM: |t| ≤r:=by simpa [S,mem_closedBall,Real.dist_eq] using ht
      have hK:ρ*r< |t| :=by
        by_contra hn
        exact hi (by simpa [I,mem_closedBall,Real.dist_eq] using le_of_not_gt hn)
      by_cases hv:τ (x,t)∈L
      · right
        exact ⟨ht,fun hN=>hJ ⟨t,hK,hM,hv,hN⟩⟩
      · exact Or.inl ⟨ht,hv⟩
  have hF:μ S≤μ I+μ X₁+μ X₂:=
    (measure_mono hSub).trans ((measure_union_le _ _).trans (by
      rw [add_assoc]
      gcongr
      exact measure_union_le _ _))
  have hH:=ENNReal.toReal_strict_mono h0 hD
  have h₁:=ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) h0) hC
  have h₂:=ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) h0) hE
  have hB:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨ENNReal.add_ne_top.mpr ⟨hl,hh⟩,hu⟩) hF
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hl,hh⟩) hu,
    ENNReal.toReal_add hl hh] at hB
  simp only [ENNReal.toReal_mul,ENNReal.toReal_div,ENNReal.toReal_one,
    ENNReal.toReal_ofNat] at hH h₁ h₂
  linarith [ENNReal.toReal_nonneg (a:=μ I)]
end a1
end
section
namespace a1
theorem eA
    {z θ:ℝ} (hz:0<z) (hv:0<θ) (N:ℕ)
    (hN:Real.exp (2*(N:ℝ))*z≤θ):
    ∃m:ℕ,N≤ m∧Real.exp (2*(m:ℝ))*z≤θ∧θ<Real.exp (2*((m+1:ℕ):ℝ))*z:=by
  let t:=Real.log (θ/z)/2
  have h0:0<θ/z:=div_pos hv hz
  have hLog: (2*(N:ℝ))≤Real.log (θ/z):=by
    have h:=Real.log_le_log (Real.exp_pos (2*(N:ℝ))) ((le_div_iff₀ hz).2 hN)
    rwa [Real.log_exp] at h
  have hh: (N:ℝ)≤t:=(le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    (by simpa only [mul_comm] using hLog)
  let m:=⌊t⌋₊
  have ht:0≤t:=(Nat.cast_nonneg N).trans hh
  have hr: (m:ℝ)≤t:=Nat.floor_le ht
  have hu:t< (m:ℝ)+1:=Nat.lt_floor_add_one t
  refine ⟨m,Nat.le_floor hh,?_,?_⟩
  · have hl:2*(m:ℝ)≤Real.log (θ/z):=by dsimp [t] at hr;linarith
    have H:=Real.exp_le_exp.mpr hl
    rw [Real.exp_log h0] at H
    exact (le_div_iff₀ hz).1 H
  · have hn:Real.log (θ/z)<2*((m+1:ℕ):ℝ):=by
      rw [Nat.cast_succ]
      dsimp [t] at hu
      linarith
    have H:=Real.exp_lt_exp.mpr hn
    rw [Real.exp_log h0] at H
    exact (div_lt_iff₀ hz).1 H
private theorem fv (m:ℕ):
    Real.exp (2*((m+1:ℕ):ℝ))=Real.exp 2*Real.exp (2*(m:ℝ)):=by
  rw [Nat.cast_succ,←Real.exp_add]
  congr 1
  ring
private theorem jx {m n:ℕ} (ht: (n:ℝ)< (m:ℝ)/100):
    Real.exp (20*(n:ℝ))≤Real.exp (2*(m:ℝ)):=Real.exp_le_exp.mpr (by
  have h: (0:ℝ)≤ m:=Nat.cast_nonneg m
  linarith)
private theorem dw {x:ℝ} (j:ℕ): (Real.exp x)^j=Real.exp (j*x):=by
  rw [Real.exp_nat_mul]
private theorem kB (b d q:ℝ): |b+d-q| ≤ |b| + |d| + |q| :=by
  have H:=abs_add_le (b+d) (-q)
  rw [abs_neg] at H
  exact H.trans (add_le_add_left (abs_add_le b d) _)
private theorem jt (b d q:ℝ):
    |d| ≤ |b+d-q| + (|b| + |q|):=by
  have he:d=(b+d-q)+ (q+ (-b)):=by ring
  calc
    |d| ≤ |b+d-q| + |q+(-b)| :=by
      conv_lhs=>rw [he]
      exact abs_add_le (b+d-q) (q+ (-b))
    _≤_:=by
      have h:=abs_add_le q (-b)
      rw [abs_neg,add_comm |q| |b|] at h
      exact add_le_add_right h _
private theorem iY (b d q:ℝ):
    |q| ≤ |b+d-q| + (|b| + |d|):=by
  have he:q=-(b+d-q)+ (b+d):=by ring
  calc
    |q| ≤|-(b+d-q)| + |b+d| :=by
      conv_lhs=>rw [he]
      exact abs_add_le (-(b+d-q)) (b+d)
    _≤_:=by rw [abs_neg];exact add_le_add_right (abs_add_le b d) _
def cq (ρ b d c:ℝ) (n:ℕ) (R:ℝ):Prop:=
  let C:=4*Real.exp 2/ρ
  let η:=max |d| (Real.sqrt |c|)
  let c':=Real.exp (2*(n:ℝ))*c
  0<R∧ |c'| ≤C*η∧∀t:ℝ,ρ*R≤ |t| → |t| ≤R→
    ρ^2/(16*Real.exp 2)≤ |Real.exp (-(2*(n:ℝ)))*b+d*t-c'*t^2| ∧
      |Real.exp (-(2*(n:ℝ)))*b+d*t-c'*t^2| ≤1+C+C^2∧
      |c'*t| ≤C*Real.sqrt (C*η)
private theorem dT
    {ρ b d c R:ℝ} {n:ℕ} (h0:0<ρ) (hT:ρ<1)
    (hb: |b| ≤ρ^2/(16*Real.exp 2)) (hR:0<R)
    (hM: (Real.sqrt |c| *Real.exp (n:ℝ))^2≤
      (4*Real.exp 2/ρ)*max |d| (Real.sqrt |c|))
    (hS: (Real.sqrt |c| *Real.exp (n:ℝ)≤ |d| ∧
          ρ/ (4*Real.exp 2)≤ |d| *R∧ |d| *R≤ρ/4)∨
        (|d| ≤Real.sqrt |c| *Real.exp (n:ℝ)∧
          4/ρ≤ (Real.sqrt |c| *Real.exp (n:ℝ))*R∧
          (Real.sqrt |c| *Real.exp (n:ℝ))*R≤4*Real.exp 2/ρ)):
    cq ρ b d c n R:=by
  let C:=4*Real.exp 2/ρ
  let η:=max |d| (Real.sqrt |c|)
  let a:=Real.sqrt |c| *Real.exp (n:ℝ)
  let c':=Real.exp (2*(n:ℝ))*c
  let b':=Real.exp (-(2*(n:ℝ)))*b
  let θ:=ρ^2/(16*Real.exp 2)
  have lh:1≤Real.exp (2:ℝ):=Real.one_le_exp_iff.mpr (by norm_num)
  have hC:4≤C:=(le_div_iff₀ h0).mpr (by linarith)
  have hY:θ≤1:=(div_le_iff₀ (by positivity)).mpr (by
    have lj:ρ^2≤1:=by simpa only [one_pow] using pow_le_pow_left₀ h0.le hT.le 2
    linarith)
  have ha:0≤a:=mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  have hB: |b'| ≤θ:=by
    dsimp [b']
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))).trans hb
  have hc': |c'| =a^2:=by
    dsimp [c',a]
    rw [abs_mul,abs_of_pos (Real.exp_pos _),mul_pow,Real.sq_sqrt (abs_nonneg _),mul_comm]
    rw [two_mul,Real.exp_add,pow_two]
  refine ⟨hR,hc'.trans_le hM,fun t hF hH=> ?_⟩
  let D:= |d| * |t|
  let V:=a*|t|
  have hU:0≤D:=mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hh:0≤V:=mul_nonneg ha (abs_nonneg _)
  have hl: |d*t| =D:=abs_mul _ _
  have hr: |c'*t^2| =V^2:=by
    rw [abs_mul,hc',abs_pow]
    exact (mul_pow a |t| 2).symm
  have hO: |c'*t| =a*V:=by rw [abs_mul,hc',pow_two];dsimp [V];ring
  have hA:a≤Real.sqrt (C*η):=(Real.le_sqrt (by exact ha) (by positivity)).mpr hM
  have hz:D≤C→V≤C→
      |b'+d*t-c'*t^2| ≤1+C+C^2∧ |c'*t| ≤C*Real.sqrt (C*η):=by
    intro hD hV
    constructor
    · have h:=kB b' (d*t) (c'*t^2)
      rw [hl,hr] at h
      exact h.trans (add_le_add (add_le_add (hB.trans hY) hD)
        (pow_le_pow_left₀ hh hV 2))
    · rw [hO,mul_comm C]
      exact mul_le_mul hA hV hh (Real.sqrt_nonneg _)
  rcases hS with ⟨ht,hu,hv⟩ | ⟨ht,hu,hv⟩
  · have hK:V≤D:=mul_le_mul_of_nonneg_right ht (abs_nonneg _)
    have lf:D≤ρ/4:=
      (mul_le_mul_of_nonneg_left hH (abs_nonneg _)).trans hv
    have ih:4*θ≤D:=by
      have H:=mul_le_mul_of_nonneg_left hF (abs_nonneg d)
      rw [mul_left_comm |d| ρ R] at H
      have hn:ρ* (ρ/ (4*Real.exp 2))=4*θ:=by
        dsimp [θ]
        field_simp
        ring
      rw [←hn]
      exact (mul_le_mul_of_nonneg_left hu h0.le).trans H
    have lg:V^2≤D/4:=by
      have h:V^2≤D^2:=pow_le_pow_left₀ hh hK 2
      have h₁:0≤ (1/4:ℝ)-D:=by linarith
      exact h.trans (by nlinarith [mul_nonneg hU h₁])
    have hL:=jt b' (d*t) (c'*t^2)
    rw [hl,hr] at hL
    have hJ:D≤C:=by linarith
    exact ⟨by linarith,hz hJ (hK.trans hJ)⟩
  · have hX:D≤V:=mul_le_mul_of_nonneg_right ht (abs_nonneg _)
    have hE:V≤C:=(mul_le_mul_of_nonneg_left hH ha).trans hv
    have hN:4≤V:=by
      have H:=mul_le_mul_of_nonneg_left hF ha
      rw [mul_left_comm a ρ R] at H
      have hn:ρ* (4/ρ)=4:=by field_simp [h0.ne']
      rw [←hn]
      exact (mul_le_mul_of_nonneg_left hu h0.le).trans H
    have hQ:=iY b' (d*t) (c'*t^2)
    rw [hl,hr] at hQ
    have hZ:4*V≤V^2:=by nlinarith [mul_nonneg hh (sub_nonneg.mpr hN)]
    exact ⟨by linarith,hz (hX.trans hE) hE⟩
set_option maxHeartbeats 900000 in
theorem gH
    (ρ b d c:ℝ) (ht:0<ρ) (hH:ρ<1)
    (hb: |b| ≤ρ^2/(16*Real.exp 2)) (hd: |d| ≤1) (lf:d≠0∨c≠0)
    (hS:Real.exp (2*(8000:ℝ))*|d| ≤ρ/4)
    (hQ:Real.exp (2*(8000:ℝ))*Real.sqrt |c| ≤4/ρ):
    (∃m:ℕ,8000≤ m∧∀n:ℕ,0<n→ (n:ℝ)< (m:ℝ)/100→
      cq ρ b d c n (Real.exp (2*(m:ℝ))))∨
    (∃m:ℕ,8000≤ m∧∀n:ℕ,(m:ℝ)/8< (n:ℝ)→ (n:ℝ)< (m:ℝ)/6→
      cq ρ b d c n (Real.exp (-(n:ℝ))*Real.exp (2*(m:ℝ)))):=by
  let z:=Real.sqrt |c|
  let e:=Real.exp (2:ℝ)
  let C:=4*e/ρ
  let η:=max |d| z
  have hZ:0≤z:=Real.sqrt_nonneg _
  have hE:1≤e:=Real.one_le_exp_iff.mpr (by norm_num)
  have lg:0<e:=Real.exp_pos _
  have hC:4≤C:=(le_div_iff₀ ht).mpr (by linarith)
  have hη:0≤η:=(abs_nonneg d).trans (le_max_left _ _)
  by_cases hh:z^20≤ |d|^21
  · have hD:0< |d| :=by
      apply abs_pos.mpr
      intro hJ
      have hY:=lf.resolve_left (fun h=>h hJ)
      have hV:0<z:=Real.sqrt_pos.mpr (abs_pos.mpr hY)
      rw [hJ,abs_zero,zero_pow (by decide : (21:ℕ)≠0)] at hh
      exact (not_le_of_gt (pow_pos hV 20)) hh
    obtain ⟨m,hm,hn,hl⟩:=
      eA hD (by positivity :0<ρ/4) 8000 hS
    rw [fv] at hl
    left
    refine ⟨m,hm,fun n _ hv=> ?_⟩
    let a:=z*Real.exp (n:ℝ)
    let R:=Real.exp (2*(m:ℝ))
    have ha:0≤a:=mul_nonneg hZ (Real.exp_pos _).le
    have hR:0<R:=Real.exp_pos _
    have hT:Real.exp (20*(n:ℝ))≤ |d|⁻¹:=by
      rw [←one_div]
      apply (le_div_iff₀ hD).mpr
      have h:=mul_le_mul_of_nonneg_right (jx hv) hD.le
      exact h.trans (hn.trans (by linarith))
    have hu:a^20≤ |d|^20:=calc
      a^20=z^20*Real.exp (20*(n:ℝ)):=by dsimp [a];rw [mul_pow,dw];norm_num
      _≤ |d|^21*Real.exp (20*(n:ℝ)):=mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le
      _≤ |d|^21* |d|⁻¹:=mul_le_mul_of_nonneg_left hT (pow_nonneg hD.le _)
      _= |d|^20:=by rw [pow_succ,mul_assoc,mul_inv_cancel₀ hD.ne',mul_one]
    have hr:a≤ |d| :=(pow_le_pow_iff_left₀ ha hD.le (by decide : (20:ℕ)≠0)).mp hu
    have lh:ρ/(4*e)≤ |d| *R:=(div_le_iff₀ (by positivity)).mpr (by
      have h:ρ/4<e*(R*|d|):=by simpa only [R,e,mul_assoc] using hl
      have hMul: |d| *R* (4*e)=4*(e*(R*|d|)):=by ring
      rw [hMul]
      linarith)
    have lj: |d| *R≤ρ/4:=by simpa only [R,mul_comm |d|] using hn
    have hA:a^2≤C*η:=calc
      _≤ |d|^2:=pow_le_pow_left₀ ha hr 2
      _≤ |d| :=by have H:=mul_le_mul_of_nonneg_left hd hD.le;simpa only [←pow_two,mul_one] using H
      _≤η:=le_max_left _ _
      _≤C*η:=by
        have H:=mul_le_mul_of_nonneg_right (show 1≤C by linarith) hη
        simpa only [one_mul] using H
    exact dT ht hH hb hR hA
      (Or.inl ⟨hr,lh,lj⟩)
  · have hz:0<z:=by
      by_contra! h
      have hX:z=0:=h.antisymm hZ
      rw [hX,zero_pow (by decide : (20:ℕ)≠0)] at hh
      exact hh (pow_nonneg (abs_nonneg _) _)
    obtain ⟨hK,hU,hn,hl⟩:=
      eA hz (by positivity :0<4/ρ) 8000 hQ
    let m:=hK+1
    let h0:=Real.exp (2*(m:ℝ))
    have hm:8000≤ m:=hU.trans (Nat.le_succ _)
    have hB:4/ρ≤z*h0:=by
      simpa only [m,h0,mul_comm z] using hl.le
    have hF:z*h0≤C:=calc
      _=e* (Real.exp (2*(hK:ℝ))*z):=by dsimp [m,h0,e];rw [fv];ring
      _≤e* (4/ρ):=mul_le_mul_of_nonneg_left hn lg.le
      _=C:=by dsimp [C];ring
    right
    refine ⟨m,hm,fun n lk ll=> ?_⟩
    let a:=z*Real.exp (n:ℝ)
    let R:=Real.exp (-(n:ℝ))*h0
    have ha:0≤a:=mul_nonneg hZ (Real.exp_pos _).le
    have hR:0<R:=mul_pos (Real.exp_pos _) (Real.exp_pos _)
    have hv:Real.exp (2*(m:ℝ))≤Real.exp (21*(n:ℝ)):=Real.exp_le_exp.mpr (by
      have hN: (0:ℝ)≤n:=Nat.cast_nonneg n
      linarith)
    have ih:1≤z*Real.exp (21*(n:ℝ)):=calc
      1≤4/ρ:=(le_div_iff₀ ht).mpr (by linarith)
      _≤z*h0:=hB
      _≤_:=mul_le_mul_of_nonneg_left hv hZ
    have hu: |d|^21≤a^21:=calc
      _≤z^20:=(lt_of_not_ge hh).le
      _≤z^20*(z*Real.exp (21*(n:ℝ))):=by
        have H:=mul_le_mul_of_nonneg_left ih (pow_nonneg hZ 20)
        simpa only [mul_one] using H
      _=a^21:=by
        dsimp [a]
        rw [mul_pow,dw,show z^21=z^20*z from pow_succ _ _,mul_assoc]
        norm_num
    have hr: |d| ≤a:=
      (pow_le_pow_iff_left₀ (abs_nonneg _) ha (by decide : (21:ℕ)≠0)).mp hu
    have hO:a*R=z*h0:=by
      dsimp [a,R]
      rw [mul_assoc,←mul_assoc (Real.exp _),←Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
    have hA:a^2≤C*η:=calc
      _=z^2*Real.exp (2*(n:ℝ)):=by dsimp [a];rw [mul_pow,dw];norm_num
      _≤z^2*h0:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        have hM: (0:ℝ)≤ m:=Nat.cast_nonneg m
        linarith)) (sq_nonneg _)
      _=z*(z*h0):=by ring
      _≤z*C:=mul_le_mul_of_nonneg_left hF hZ
      _≤C*η:=by rw [mul_comm z C];exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
    exact dT ht hH hb hR hA
      (Or.inr ⟨hr,hO.symm▸hB,hO.symm▸hF⟩)
end a1
end
section
namespace a1
open Set Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups
theorem iN (g:SL(2,ℝ)) (t:ℝ):
    (transvection (i:=(0:Fin 2)) (j:=1) zero_ne_one (-t)*g*
      transvection (i:=(0:Fin 2)) (j:=1) zero_ne_one t).val=
      !![g 0 0-t*g 1 0,g 0 1+(g 0 0-g 1 1)*t-g 1 0*t^2;
        g 1 0,g 1 1+g 1 0*t]:=by
  rw [coe_mul,coe_mul]
  ext i j
  fin_cases i<;>fin_cases j<;>
    simp [transvection_coe,Matrix.single,Matrix.mul_apply,Fin.sum_univ_two]<;>ring
end a1
end
section
namespace a1
open av af a9
open Filter Function Matrix MeasureTheory Set Topology
open Matrix.SpecialLinearGroup
open scoped Matrix MatrixGroups
private noncomputable def cE (ρ:ℝ):ℝ:=4*Real.exp 2/ρ
private noncomputable def cm (ρ:ℝ):ℝ:=
  let C:=cE ρ
  1+C+C^2
noncomputable def bs (ρ:ℝ):Set ℝ:=
  {s | ρ^2/(16*Real.exp 2)≤ |s| ∧ |s| ≤cm ρ}
theorem i4 (ρ:ℝ):
    IsCompact (bs ρ):=by
  let M:=cm ρ
  have h0:IsClosed (bs ρ):=
    (isClosed_le continuous_const continuous_abs).inter (isClosed_le continuous_abs continuous_const)
  exact (isCompact_Icc (a:=-M) (b:=M)).of_isClosed_subset h0
    (fun s hs=>abs_le.mp hs.2)
theorem gV {ρ:ℝ} (h0:0<ρ):
    0∉bs ρ:=by
  intro h
  have hPos:0<ρ^2/(16*Real.exp 2):=by positivity
  exact (not_le_of_gt hPos) (by simpa only [abs_zero] using h.1)
private noncomputable def c2 (ρ:ℝ) (g:SL(2,ℝ)):ℝ:=
  let C:=cE ρ
  let M:=cm ρ
  let η:=max |g 0 0-g 1 1| (Real.sqrt |g 1 0|)
  (1+M)* (max |g 0 0-1| |g 1 1-1| +C*η+C*Real.sqrt (C*η))
private theorem i1 (ρ:ℝ):
    Continuous (c2 ρ):=by
  have h0 (i j:Fin 2):Continuous (fun g:SL(2,ℝ)=>g i j):=
    (_root_.continuous_apply j).comp ((_root_.continuous_apply i).comp continuous_subtype_val)
  unfold c2
  fun_prop
private theorem kg (g:SL(2,ℝ)):
    (g*Matrix.SpecialLinearGroup.transvection
      (i:=(0:Fin 2)) (j:=1) zero_ne_one (-g 0 1)).val=
      !![g 0 0,g 0 1*(1-g 0 0);g 1 0,g 1 1-g 1 0*g 0 1]:=by
  rw [coe_mul]
  ext i j
  fin_cases i<;>fin_cases j<;>
    simp [transvection_coe,Matrix.single,Matrix.mul_apply,Fin.sum_univ_two]<;>ring
variable (p:ℕ) [Fact p.Prime]
private theorem f1 (s:ℝ):
    a5 p (-s)*a5 p s=1:=by
  apply Prod.ext
  · change Matrix.SpecialLinearGroup.transvection
      (i:=(0:Fin 2)) (j:=1) zero_ne_one (-s)*
        Matrix.SpecialLinearGroup.transvection zero_ne_one s=1
    rw [←transvection_add,neg_add_cancel]
    simp
  · simp [a5]
set_option maxHeartbeats 650000 in
theorem i5
    (g:a0 p) {ρ R:ℝ} (lg:0<ρ) (n:ℕ)
    (hB:cq ρ (g.1 0 1) (g.1 0 0-g.1 1 1) (g.1 1 0) n R)
    (t:ℝ) (hR:ρ*R≤ |t|) (hT: |t| ≤R):
    ∃ (s:ℝ) (e:a0 p),s∈bs ρ∧e.2=g.2∧
      (∀i j:Fin 2, |e.1 i j-(1:SL(2,ℝ)) i j| ≤c2 ρ g.1)∧
      a5 p t* (a2 p n*g* (a2 p n)⁻¹)*a5 p (-t)=
        e*a5 p s:=by
  let C:=cE ρ
  let M:=cm ρ
  let η:=max |g.1 0 0-g.1 1 1| (Real.sqrt |g.1 1 0|)
  let D:=max |g.1 0 0-1| |g.1 1 1-1|
  let q:=C*η
  let r:=C*Real.sqrt q
  let E:=D+q+r
  let w:=a2 p n*g* (a2 p n)⁻¹
  let u:=a5 p t*w*a5 p (-t)
  let s:=u.1 0 1
  let e:=u*a5 p (-s)
  have hC:0≤C:=by dsimp [C,cE];positivity
  have hM:0≤M:=by dsimp [M,cm];positivity
  have hD:0≤D:=(abs_nonneg _).trans (le_max_left _ _)
  have hη:0≤η:=(abs_nonneg _).trans (le_max_left _ _)
  have hq:0≤q:=mul_nonneg hC hη
  have hr:0≤r:=mul_nonneg hC (Real.sqrt_nonneg _)
  have hE:0≤E:=by dsimp [E];linarith
  have hG:=cA p n g
  have hz:w.1 0 0=g.1 0 0:=by
    simpa [aU,w] using congrArg (fun A:Matrix (Fin 2) (Fin 2) ℝ=>A 0 0) hG
  have hX:w.1 0 1=Real.exp (-(2*(n:ℝ)))*g.1 0 1:=by
    simpa [aU,w] using congrArg (fun A:Matrix (Fin 2) (Fin 2) ℝ=>A 0 1) hG
  have hY:w.1 1 0=Real.exp (2*(n:ℝ))*g.1 1 0:=by
    simpa [aU,w] using congrArg (fun A:Matrix (Fin 2) (Fin 2) ℝ=>A 1 0) hG
  have hA:w.1 1 1=g.1 1 1:=by
    simpa [aU,w] using congrArg (fun A:Matrix (Fin 2) (Fin 2) ℝ=>A 1 1) hG
  have H:=iN w.1 (-t)
  have hh:u.1.val= !![w.1 0 0-(-t)*w.1 1 0,w.1 0 1+(w.1 0 0-w.1 1 1)*(-t)-w.1 1 0*(-t)^2;
      w.1 1 0,w.1 1 1+w.1 1 0*(-t)]:=by
    simpa [u,a5] using H
  have hJ:s=w.1 0 1+(w.1 0 0-w.1 1 1)*(-t)-w.1 1 0*(-t)^2:=by
    simpa using congrArg (fun A:Matrix (Fin 2) (Fin 2) ℝ=>A 0 1) hh
  obtain ⟨_,hl,hK⟩:=hB
  obtain ⟨hn,h0,hu⟩:=hK (-t) (by simpa only [abs_neg] using hR)
    (by simpa only [abs_neg] using hT)
  rw [←hY] at hl hu hn h0
  rw [←hX,←hz,←hA,←hJ] at hn h0
  change |w.1 1 0| ≤q at hl
  change |w.1 1 0*(-t)| ≤r at hu
  change |s| ≤M at h0
  have hS:s∈bs ρ:=⟨hn,h0⟩
  have hO:u.1 0 0=w.1 0 0-(-t)*w.1 1 0:=by
    simpa using congrArg (fun A:Matrix (Fin 2) (Fin 2) ℝ=>A 0 0) hh
  have hQ:u.1 1 1=w.1 1 1+w.1 1 0*(-t):=by
    simpa using congrArg (fun A:Matrix (Fin 2) (Fin 2) ℝ=>A 1 1) hh
  have ih:u.1 1 0=w.1 1 0:=by
    simpa using congrArg (fun A:Matrix (Fin 2) (Fin 2) ℝ=>A 1 0) hh
  have hv: |u.1 0 0-1| ≤E:=by
    rw [hO,hz,show g.1 0 0-(-t)*w.1 1 0-1=(g.1 0 0-1)-w.1 1 0*(-t) by ring]
    have h: |(g.1 0 0-1)-w.1 1 0*(-t)| ≤ |g.1 0 0-1| + |w.1 1 0*(-t)| :=by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (g.1 0 0-1) (-(w.1 1 0*(-t)))
    have hN: |g.1 0 0-1| ≤D:=le_max_left _ _
    exact h.trans (by dsimp [E];linarith)
  have hV: |u.1 1 1-1| ≤E:=by
    rw [hQ,hA,show g.1 1 1+w.1 1 0*(-t)-1=(g.1 1 1-1)+w.1 1 0*(-t) by ring]
    have hN: |g.1 1 1-1| ≤D:=le_max_right _ _
    exact (abs_add_le _ _).trans (by dsimp [E];linarith)
  have ht: |u.1 1 0| ≤q:=ih.symm▸hl
  have hZ:e.1.val= !![u.1 0 0,s*(1-u.1 0 0);u.1 1 0,u.1 1 1-u.1 1 0*s]:=
    kg u.1
  have hF:E≤ (1+M)*E:=by
    have h:=mul_le_mul_of_nonneg_right (show (1:ℝ)≤1+M by linarith) hE
    simpa only [one_mul] using h
  have hH:q≤E:=by dsimp [E];linarith
  have hU:∀i j:Fin 2, |e.1 i j-(1:SL(2,ℝ)) i j| ≤ (1+M)*E:=by
    intro i j
    change |e.1.val i j-(1:Matrix (Fin 2) (Fin 2) ℝ) i j| ≤_
    rw [hZ,Matrix.one_fin_two]
    fin_cases i<;>fin_cases j
    · exact hv.trans hF
    · change |s*(1-u.1 0 0)-0| ≤_
      rw [sub_zero,abs_mul,abs_sub_comm 1]
      exact (mul_le_mul h0 hv (abs_nonneg _) hM).trans
        (mul_le_mul_of_nonneg_right (show M≤1+M by linarith) hE)
    · change |u.1 1 0-0| ≤_
      rw [sub_zero]
      exact ht.trans (hH.trans hF)
    · change |u.1 1 1-u.1 1 0*s-1| ≤_
      rw [show u.1 1 1-u.1 1 0*s-1=(u.1 1 1-1)-u.1 1 0*s by ring]
      have h: |(u.1 1 1-1)-u.1 1 0*s| ≤ |u.1 1 1-1| + |u.1 1 0| * |s| :=by
        simpa only [sub_eq_add_neg,abs_neg,abs_mul] using abs_add_le (u.1 1 1-1) (-(u.1 1 0*s))
      have hB:=mul_le_mul ht h0 (abs_nonneg _) hq
      calc
        _≤ |u.1 1 1-1| + |u.1 1 0| * |s| :=h
        _≤E+q*M:=add_le_add hV hB
        _≤E+E*M:=add_le_add_right (mul_le_mul_of_nonneg_right hH hM) E
        _=(1+M)*E:=by ring
  refine ⟨s,e,hS,?_,hU,?_⟩
  · have lf:w.2=g.2:=d6 p n g
    simpa [e,u,a5] using lf
  · change u=(u*a5 p (-s))*a5 p s
    rw [mul_assoc,f1,mul_one]
private theorem iF
    (O:Set (a0 p)) (hO:IsOpen O) (hz:1∈O):
    ∃ (δ:ℝ) (P:Set SL(2,ℚ_[p])),0<δ∧IsOpen P∧1∈P∧
      ∀e:a0 p,(∀i j:Fin 2, |e.1 i j-(1:SL(2,ℝ)) i j| <δ)→e.2∈P→e∈O:=by
  have hN:O∈𝓝 ((1:SL(2,ℝ)),(1:SL(2,ℚ_[p]))):=hO.mem_nhds hz
  rw [nhds_prod_eq,mem_prod_iff] at hN
  obtain ⟨D,hD,hu,ht,hn⟩:=hN
  obtain ⟨P,hr,hP,hB⟩:=mem_nhds_iff.mp ht
  let val:SL(2,ℝ)→Fin 2→Fin 2→ℝ:=fun g=>g.val
  have hv:IsInducing val:=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n:=Fin 2) (R:=ℝ)).isEmbedding.isInducing
  rw [hv.nhds_eq_comap] at hD
  obtain ⟨D',hA,hl⟩:=Filter.mem_comap.mp hD
  obtain ⟨δ,h0,hh⟩:=Metric.mem_nhds_iff.mp hA
  refine ⟨δ,P,h0,hP,hB,?_⟩
  intro e hR hC
  have hX:val e.1∈Metric.ball (val 1) δ:=by
    apply Metric.mem_ball.mpr
    exact (dist_pi_lt_iff h0).mpr fun i=> (dist_pi_lt_iff h0).mpr fun j=>
      (Real.dist_eq _ _).symm▸hR i j
  exact hn (show e∈D×ˢ hu from ⟨hl (hh hX),hr hC⟩)
private theorem ia (g:a0 p)
    (hPos:0<g.1 0 0) (hn:¬∃s:ℝ,g.1=(a5 p s).1):
    g.1 0 0-g.1 1 1≠0∨g.1 1 0≠0:=by
  by_contra! h
  have h0:g.1 0 0=g.1 1 1:=sub_eq_zero.mp h.1
  have hl:=g.1.prop
  rw [Matrix.det_fin_two,h.2,mul_zero,sub_zero,←h0] at hl
  have hr:g.1 1 1=1:=by rw [←h0];nlinarith
  have hF:bg p ((g.1,1):a0 p)=(0,1,1):=
    Prod.ext h.2 (Prod.ext hr rfl)
  have hh:=congrArg Prod.fst (dG p hF)
  exact hn ⟨g.1 0 1,hh⟩
def bj (ρ:ℝ) (g:a0 p) (O:Set (a0 p)) (n:ℕ) (R:ℝ):Prop:=
  0<R∧∀t:ℝ,ρ*R≤ |t| → |t| ≤R→
    ∃s∈bs ρ,∃e∈O,
      a5 p t* (a2 p n*g* (a2 p n)⁻¹)*a5 p (-t)=
        e*a5 p s
theorem bj.pair
    {ρ R:ℝ} {g:a0 p} {O:Set (a0 p)} {n:ℕ}
    (h:bj p ρ g O n R) {x y:o p} (ht:y=g•x)
    {t:ℝ} (hn:ρ*R≤ |t|) (hr: |t| ≤R):
    ∃s∈bs ρ,∃e∈O,
      a5 p t• (a2 p n•y)=
        e• (a5 p s• (a5 p t• (a2 p n•x))):=by
  obtain ⟨s,hs,e,he,hl⟩:=h.2 t hn hr
  let d:=a2 p n
  have h0:=congrArg (fun a:a0 p=>a• (a5 p t• (d•x))) hl
  change ((a5 p t* (d*g*d⁻¹))*a5 p (-t))•
      (a5 p t• (d•x))=(e*a5 p s)• (a5 p t• (d•x)) at h0
  simp only [mul_smul] at h0
  have hh:a5 p (-t)• (a5 p t• (d•x))=d•x:=by
    rw [←mul_smul,f1,one_smul]
  rw [hh,inv_smul_smul,←ht] at h0
  exact ⟨s,hs,e,he,h0⟩
set_option maxHeartbeats 1000000 in
theorem fU
    (ρ:ℝ) (ht:0<ρ) (hu:ρ<1)
    (O:Set (a0 p)) (hO:IsOpen O) (hJ:1∈O):
    ∃ (W:Set (a0 p)) (C:Set SL(2,ℚ_[p])),
      IsOpen W∧1∈W∧IsCompact C∧ (∀g∈W,g.2∈C)∧
      ∀g∈W,(¬∃s:ℝ,g.1=(a5 p s).1)→
        (∃m:ℕ,8000≤ m∧∀n:ℕ,0<n→ (n:ℝ)< (m:ℝ)/100→
          bj p ρ g O n (Real.exp (2*(m:ℝ))))∨
        (∃m:ℕ,8000≤ m∧∀n:ℕ,(m:ℝ)/8< (n:ℝ)→ (n:ℝ)< (m:ℝ)/6→
          bj p ρ g O n (Real.exp (-(n:ℝ))*Real.exp (2*(m:ℝ)))):=by
  obtain ⟨δ,P,hY,hP,hR,hz⟩:=iF p O hO hJ
  have :LocallyCompactSpace (a0 p):=eI p
  obtain ⟨H,hH,hQ⟩:=exists_compact_mem_nhds (1:a0 p)
  let hl:Set (a0 p):={g |
    0<g.1 0 0∧ |g.1 0 1| <ρ^2/(16*Real.exp 2)∧ |g.1 0 0-g.1 1 1| <1∧
      Real.exp (2*(8000:ℝ))* |g.1 0 0-g.1 1 1| <ρ/4∧
      Real.exp (2*(8000:ℝ))*Real.sqrt |g.1 1 0| <4/ρ∧
      c2 ρ g.1<δ∧g.2∈P}
  have hK:Continuous (fun g:a0 p=>g.1.val):=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n:=Fin 2) (R:=ℝ)).continuous.comp continuous_fst
  have h0 (i j:Fin 2):Continuous (fun g:a0 p=>g.1 i j):=
    (_root_.continuous_apply j).comp ((_root_.continuous_apply i).comp hK)
  have hv:IsOpen hl:=
    (isOpen_lt continuous_const (h0 0 0)).inter
      ((isOpen_lt (continuous_abs.comp (h0 0 1)) continuous_const).inter
        ((isOpen_lt (continuous_abs.comp ((h0 0 0).sub (h0 1 1))) continuous_const).inter
          ((isOpen_lt (continuous_const.mul (continuous_abs.comp ((h0 0 0).sub (h0 1 1)))) continuous_const).inter
            ((isOpen_lt (continuous_const.mul (Real.continuous_sqrt.comp (continuous_abs.comp (h0 1 0)))) continuous_const).inter
              ((isOpen_lt ((i1 ρ).comp continuous_fst) continuous_const).inter
                (hP.preimage continuous_snd))))))
  have hT: (1:a0 p)∈hl:=by
    have h₀:0<ρ^2/(16*Real.exp 2):=by positivity
    have h₁:0<ρ/4:=by positivity
    have h₂:0<4/ρ:=by positivity
    have hh: ((1,1):a0 p)∈hl:=by
      simpa [hl,c2,coe_one,Matrix.one_fin_two] using
        And.intro h₀ (And.intro h₁ (And.intro h₂ (And.intro hY hR)))
    exact hh
  let W:=hl∩interior H
  let C:=(Prod.snd:a0 p→SL(2,ℚ_[p])) '' H
  refine ⟨W,C,hv.inter isOpen_interior,⟨hT,mem_interior_iff_mem_nhds.mpr hQ⟩,
    hH.image continuous_snd,fun g hg=> ⟨g,interior_subset hg.2,rfl⟩,?_⟩
  intro g hg hF
  have hr:=hg.1
  change 0<g.1 0 0∧ |g.1 0 1| <ρ^2/(16*Real.exp 2)∧ |g.1 0 0-g.1 1 1| <1∧
      Real.exp (2*(8000:ℝ))* |g.1 0 0-g.1 1 1| <ρ/4∧
      Real.exp (2*(8000:ℝ))*Real.sqrt |g.1 1 0| <4/ρ∧
      c2 ρ g.1<δ∧g.2∈P at hr
  obtain ⟨hPos,hb,hd,hV,hU,hE,hS⟩:=hr
  have hn (n:ℕ) (R:ℝ)
      (h:cq ρ (g.1 0 1) (g.1 0 0-g.1 1 1) (g.1 1 0) n R):
      bj p ρ g O n R:=by
    refine ⟨h.1,fun t hB hC=> ?_⟩
    obtain ⟨s,e,hs,hX,hA,he⟩:=i5 p g ht n h t hB hC
    exact ⟨s,hs,e,hz e (fun i j=> (hA i j).trans_lt hE) (hX.symm▸hS),he⟩
  have hN:=ia p g hPos hF
  rcases gH ρ _ _ _ ht hu hb.le hd.le hN hV.le hU.le with
    ⟨m,hm,hM⟩ | ⟨m,hm,hM⟩
  · exact Or.inl ⟨m,hm,fun n h₁ h₂=>hn _ _ (hM n h₁ h₂)⟩
  · exact Or.inr ⟨m,hm,fun n h₁ h₂=>hn _ _ (hM n h₁ h₂)⟩
end a1
end
section
namespace a1
open Set Matrix Matrix.SpecialLinearGroup MeasureTheory Topology
open a9 av af
open scoped MatrixGroups
private theorem iy (p:ℕ) [hp:Fact p.Prime]
    (g:a0 p) (z:Fin 2→ah p) (hz:z≠0)
    (hl: (aj p g z).1 1=0)
    {K:Set (o p)} (hK:IsCompact K):
    ∃n:ℕ,(QuotientGroup.mk (s:=(diagonal p).range) (a2 p n*g))∉K:=by
  obtain ⟨δ,hh,hr⟩:=d7 p hK
  let C:=max ‖(aj p g z).2 0‖ ‖(aj p g z).2 1‖ +1
  have hC:0<C:=add_pos_of_nonneg_of_pos
    ((norm_nonneg _).trans (le_max_left _ _)) zero_lt_one
  obtain ⟨m,hm⟩:=PadicInt.exists_pow_neg_lt p (div_pos hh hC)
  have hH: (0:ℝ)<p:=by exact_mod_cast hp.out.pos
  let w:Fin 2→ah p:=fun i=> (p:ah p)^m*z i
  have hw:w≠0:=by
    intro he
    apply hz
    funext i
    have hu:IsUnit ((p:ah p)^m):=
      by simpa using (IsLocalization.Away.algebraMap_isUnit (S:=ah p) (p:ℤ)).pow m
    apply hu.mul_left_cancel
    simpa [w] using congrFun he i
  have hF: (aj p g w).1=(p:ℝ)^m• (aj p g z).1:=by
    change g.1.val*ᵥ (ak p∘w)=_
    rw [show (ak p∘w)=(p:ℝ)^m• (ak p∘z) from by
      funext i;simp [w],Matrix.mulVec_smul]
    rfl
  have hE: (aj p g w).2=(p:ℚ_[p])^m• (aj p g z).2:=by
    change g.2.val*ᵥ (aq p∘w)=_
    rw [show (aq p∘w)=(p:ℚ_[p])^m• (aq p∘z) from by
      funext i;simp [w],Matrix.mulVec_smul]
    rfl
  let A:= ‖(aj p g w).1 0‖ +1
  have hA:0<A:=add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  obtain ⟨n,hn⟩:=exists_nat_gt (Real.log (A/δ))
  have ht: (Real.exp (n:ℝ))⁻¹*A<δ:=by
    have h:=Real.exp_lt_exp.mpr hn
    rw [Real.exp_log (div_pos hA hh)] at h
    have he:=(div_lt_iff₀ hh).mp h
    rw [←div_eq_inv_mul]
    exact (div_lt_iff₀ (Real.exp_pos _)).mpr (by simpa [mul_comm] using he)
  refine ⟨n,fun h=>hr _ h w hw ⟨?_,?_⟩⟩
  · intro i
    simp only [aj,Prod.fst_mul,coe_mul,←Matrix.mulVec_mulVec]
    change ‖((a2 p n).1.val*ᵥ (aj p g w).1) i‖ <δ
    have hB: (aj p g w).1 1=0:=by rw [hF];simp [hl]
    fin_cases i
    · have h0: (((a2 p n).1.val)*ᵥ (aj p g w).1) 0=
          (Real.exp (n:ℝ))⁻¹* (aj p g w).1 0:=by
        simp [a2,diag2_coe',Matrix.mulVec,dotProduct,Fin.sum_univ_two]
      change ‖((a2 p n).1.val*ᵥ (aj p g w).1) 0‖ <δ
      rw [h0,norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr (Real.exp_nonneg _))]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
        (inv_nonneg.mpr (Real.exp_nonneg _))).trans_lt ht
    · have h0: (((a2 p n).1.val)*ᵥ (aj p g w).1) 1=0:=by
        simp [a2,diag2_coe',Matrix.mulVec,dotProduct,Fin.sum_univ_two,hB]
      change ‖((a2 p n).1.val*ᵥ (aj p g w).1) 1‖ <δ
      rwa [h0,norm_zero]
  · intro i
    simp only [aj,Prod.snd_mul,a2,one_mul]
    change ‖(aj p g w).2 i‖ <δ
    rw [hE]
    change ‖(p:ℚ_[p])^m* (aj p g z).2 i‖ <δ
    rw [norm_mul,Padic.norm_p_pow]
    have hv: ‖(aj p g z).2 i‖ ≤C:=by
      fin_cases i
      · exact (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
      · exact (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
    exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans_lt ((lt_div_iff₀ hC).mp hm)
theorem fJ (p:ℕ) [Fact p.Prime]
    {K:Set (o p)} (hK:IsCompact K) (x:o p)
    (hA:∀n:ℕ,a2 p n•x∈K) (s:ℝ) (u:SL(2,ℚ_[p]))
    (hB: (((a5 p s).1,u):a0 p)•x=x):s=0∧u=1:=by
  obtain ⟨g,rfl⟩:=QuotientGroup.mk_surjective x
  let a:a0 p:=((a5 p s).1,u)
  have hq: (QuotientGroup.mk (s:=(diagonal p).range) (a*g))=QuotientGroup.mk g:=hB
  obtain ⟨γ,h0⟩:=QuotientGroup.eq.mp hq.symm
  have hF:g* (diagonal p) γ=a*g:=by
    rw [h0]
    group
  have hzero:s=0:=by
    by_contra hs
    obtain ⟨k,hk⟩:∃k:Fin 2,g.1 1 k≠0:=by
      by_contra! h
      have hl:=g.1.prop
      rw [Matrix.det_fin_two] at hl
      simp [h 0,h 1] at hl
    let z:Fin 2→ah p:=fun i=>γ i k- (1:Matrix (Fin 2) (Fin 2) (ah p)) i k
    let R:Matrix (Fin 2) (Fin 2) ℝ:=(a5 p s).1.val
    have hC:g.1.val* ((map (ak p) γ).val)=R*g.1.val:=by
      have h:=congrArg (fun b:a0 p=>b.1.val) hF
      change (g.1* (map (ak p) γ)).val=((a5 p s).1*g.1).val at h
      simpa only [Prod.fst_mul,coe_mul] using h
    have hh (i:Fin 2): (aj p g z).1 i=(R*g.1.val) i k-g.1 i k:=by
      have hm:=congrArg (fun M:Matrix (Fin 2) (Fin 2) ℝ=>M i k) hC
      rw [←hm]
      fin_cases k<;>fin_cases i<;>
        simp [z,aj,Matrix.mul_apply,Fin.sum_univ_two,Function.comp_apply,Matrix.one_apply]<;>
        ring
    have hv: (aj p g z).1 0=s*g.1 1 k:=by
      rw [hh]
      simp [R,a5,transvection_coe,Matrix.mul_apply,Fin.sum_univ_two,Matrix.single]
    have hr: (aj p g z).1 1=0:=by
      rw [hh]
      simp [R,a5,transvection_coe,Matrix.mul_apply,Fin.sum_univ_two,Matrix.single]
    have hz:z≠0:=by
      intro hz
      have h: (aj p g z).1 0=0:=by
        simp [hz,aj,Function.comp_def]
      rw [hv] at h
      exact (mul_ne_zero hs hk) h
    obtain ⟨n,hn⟩:=iy p g z hz hr hK
    exact hn (hA n)
  subst s
  have ht: (a5 p 0).1=1:=by
    apply Subtype.ext
    simp [a5]
  have hE: (diagonal p) γ=((1,g.2⁻¹*u*g.2):a0 p):=by
    apply Prod.ext
    · have h:=congrArg Prod.fst h0
      simpa only [Prod.fst_mul,Prod.fst_inv,a,ht,one_mul,inv_mul_cancel] using h
    · have h:=congrArg (fun b:a0 p=>b.2) h0
      simpa only [Prod.snd_mul,Prod.snd_inv,a,mul_assoc] using h
  have hu:=(jr p (g.2⁻¹*u*g.2)).mp ⟨γ,hE⟩
  refine ⟨rfl,?_⟩
  calc
    u=g.2* (g.2⁻¹*u*g.2)*g.2⁻¹:=by group
    _=1:=by rw [hu,mul_one,mul_inv_cancel]
theorem fE (p:ℕ) [Fact p.Prime]
    [MeasurableSpace (o p)] [BorelSpace (o p)]
    (ν:ProbabilityMeasure (o p)) (S:Set SL(2,ℚ_[p]))
    (hQ:∀B:Set (o p),MeasurableSet B→
      ∀ᵐ x∂(ν:Measure (o p)),x∈B→
        ∀C:Set SL(2,ℚ_[p]),IsCompact C→
          ∃u∉C,u∈S∧ ((1,u):a0 p)•x∈B)
    {K:Set (o p)} (hK:IsCompact K)
    (hInv:∀x∈K,∀n:ℕ,a2 p n•x∈K)
    {B:Set (o p)} (hB:MeasurableSet B) (hl:B⊆K)
    (W:Set (a0 p)) (hW:IsOpen W) (hO:1∈W)
    (C:Set SL(2,ℚ_[p])) (hC:IsCompact C) (hX:∀g∈W,g.2∈C):
    ∀ᵐ x∂(ν:Measure (o p)),x∈B→
      ∃ (u:SL(2,ℚ_[p])) (g:a0 p),u∉C∧u∈S∧g∈W∧
        g•x∈B∧g•x=((1,u):a0 p)•x∧
        ¬∃s:ℝ,g.1=(a5 p s).1:=by
  classical
  let R:Set (o p×o p):={z | ∃g∈W,g•z.1=z.2}
  have hR:IsOpen R:=ey (diagonal p).range hW
  have hJ (x:o p):∃U:Set (o p),
      IsOpen U∧x∈U∧U×ˢ U⊆R:=by
    have hT: (x,x)∈R:=⟨1,hO,one_smul _ _⟩
    obtain ⟨A,hA,B,hB,hAB⟩:=mem_nhds_prod_iff.mp (hR.mem_nhds hT)
    obtain ⟨A',hE,ht,ih⟩:=mem_nhds_iff.mp hA
    obtain ⟨B',hH,hv,h0⟩:=mem_nhds_iff.mp hB
    exact ⟨A'∩B',ht.inter hv,⟨ih,h0⟩,
      fun z hz=>hAB ⟨hE hz.1.1,hH hz.2.2⟩⟩
  choose U hU hV hM using hJ
  obtain ⟨F,hF⟩:=hK.elim_finite_subcover U hU
    (fun x _=>mem_iUnion.mpr ⟨x,hV x⟩)
  have hr (i:F):=hQ (B∩U i.val) (hB.inter (hU i.val).measurableSet)
  filter_upwards [ae_all_iff.mpr hr] with x hx h0
  obtain ⟨i,hi,hn⟩:=mem_iUnion₂.mp (hF (hl h0))
  obtain ⟨u,hu,hY,hy⟩:=hx ⟨i,hi⟩ ⟨h0,hn⟩ C hC
  let y:=((1,u):a0 p)•x
  have lf: (x,y)∈R:=hM i ⟨hn,hy.2⟩
  obtain ⟨g,hg,hh⟩:=lf
  refine ⟨u,g,hu,hY,hg,hh.symm▸hy.1,hh,?_⟩
  rintro ⟨s,hs⟩
  have hS: (((a5 p s).1,u⁻¹*g.2):a0 p)•x=x:=by
    have hN: (((a5 p s).1,u⁻¹*g.2):a0 p)=
        ((1,u):a0 p)⁻¹*g:=by
      apply Prod.ext
      · simp [hs]
      · rfl
    rw [hN,mul_smul,hh,inv_smul_smul]
  have hZ:=(fJ p hK x
    (hInv x (hl h0)) s _ hS).2
  have he:u=g.2:=by
    calc
      u=u* (u⁻¹*g.2):=by rw [hZ,mul_one]
      _=g.2:=mul_inv_cancel_left _ _
  exact hu (he.symm▸hX g hg)
theorem ga (p:ℕ) [Fact p.Prime]
    [MeasurableSpace (o p)] [BorelSpace (o p)]
    (ν:ProbabilityMeasure (o p)) (hF:aJ p ν)
    {K:Set (o p)} (hK:IsCompact K)
    (hInv:∀x∈K,∀n:ℕ,a2 p n•x∈K)
    {B:Set (o p)} (hB:MeasurableSet B) (hn:B⊆K)
    (W:Set (a0 p)) (hW:IsOpen W) (hl:1∈W)
    (C:Set SL(2,ℚ_[p])) (hC:IsCompact C) (hr:∀g∈W,g.2∈C):
    ∀ᵐ x∂(ν:Measure (o p)),x∈B→
      ∃ (n:ℕ) (g:a0 p),aw p^n∉C∧g∈W∧
        g•x∈B∧g•x=((1,aw p^n):a0 p)•x∧
        ¬∃s:ℝ,g.1=(a5 p s).1:=by
  let t (n:ℕ):=aw p^n
  let T (x:o p):=((1,aw p):a0 p)•x
  have hT:=cR p ν hF
  have hpow (x:o p) (n:ℕ): (T^[n]) x=((1,t n):a0 p)•x:=by
    induction n with
    | zero=>
      simp only [Function.iterate_zero_apply,t,pow_zero]
      exact (one_smul (a0 p) x).symm
    | succ n ih=>
      rw [Function.iterate_succ_apply',ih]
      change ((1,aw p):a0 p)• (((1,t n):a0 p)•x)=_
      rw [←mul_smul]
      simp [t,pow_succ']
  have h0 (D:Set (o p)) (hD:MeasurableSet D):
      ∀ᵐ x∂(ν:Measure (o p)),x∈D→
        ∀C:Set SL(2,ℚ_[p]),IsCompact C→
          ∃u∉C,u∈range t∧ ((1,u):a0 p)•x∈D:=by
    filter_upwards [hT.conservative.ae_mem_imp_frequently_image_mem hD.nullMeasurableSet]
      with x hx hE C hC
    obtain ⟨n,hz,hv⟩:=((hx hE).and_eventually (ei p C hC)).exists
    exact ⟨t n,hv,mem_range_self n,hpow x n▸hz⟩
  filter_upwards [fE p ν (range t)
    h0 hK hInv hB hn W hW hl C hC hr] with x hx hA
  obtain ⟨u,g,hu,⟨n,rfl⟩,hg,ht,he,hh⟩:=hx hA
  exact ⟨n,g,hu,hg,ht,he,hh⟩
end a1
end
section
namespace a1
open Function Set
noncomputable def aB (P:ℕ→Prop) (N:ℕ):ℕ:=by
  classical
  exact ((Finset.range N).filter (fun n=>¬P n)).card
private theorem da
    (I:Finset ℕ) (u:ℕ→ℕ) (hu:Injective u)
    {N:ℕ} (hN:∀i∈I,u i<N) (P:ℕ→Prop):
    (by classical exact ((I.filter (fun i=>¬P (u i))).card:ℝ))≤ (aB P N:ℝ):=by
  classical
  apply Nat.cast_le.mpr
  unfold aB
  apply Finset.card_le_card_of_injOn u _ hu.injOn
  intro i hi
  have h:=Finset.mem_filter.mp (show i∈I.filter _ from hi)
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hN i h.1),h.2⟩
theorem jv
    (I:Finset ℕ) (u v w:ℕ→ℕ)
    (hu:Injective u) (hv:Injective v) (hw:Injective w)
    {Nu Nv Nw:ℕ} (hl:∀i∈I,u i<Nu) (hn:∀i∈I,v i<Nv)
    (ht:∀i∈I,w i<Nw) (P Q R:ℕ→Prop)
    (hz: (aB P Nu:ℝ)+aB Q Nv+aB R Nw<I.card):
    ∃i∈I,P (u i)∧Q (v i)∧R (w i):=by
  classical
  by_contra h
  let BP:=I.filter (fun i=>¬P (u i))
  let BQ:=I.filter (fun i=>¬Q (v i))
  let BR:=I.filter (fun i=>¬R (w i))
  have h0:I⊆BP∪BQ∪BR:=by
    intro i hi
    by_cases hp:P (u i)
    · by_cases hq:Q (v i)
      · have hr:¬R (w i):=fun hr=>h ⟨i,hi,hp,hq,hr⟩
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hi,hr⟩))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hi,hq⟩))))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hi,hp⟩))))
  have hh:I.card≤BP.card+BQ.card+BR.card:=
    (Finset.card_le_card h0).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hA: (I.card:ℝ)≤BP.card+BQ.card+BR.card:=by exact_mod_cast hh
  have hP:=da I u hu hl P
  have hQ:=da I v hv hn Q
  have hR:=da I w hw ht R
  change (BP.card:ℝ)≤aB P Nu at hP
  change (BQ.card:ℝ)≤aB Q Nv at hQ
  change (BR.card:ℝ)≤aB R Nw at hR
  linarith
theorem eu
    (P Q R:ℕ→Prop)
    (hP:∀N,(aB P N:ℝ)≤ (1/10000:ℝ)*N)
    (hQ:∀N,(aB Q N:ℝ)≤ (1/10000:ℝ)*N)
    (hR:∀N,(aB R N:ℝ)≤ (1/10000:ℝ)*N)
    {m lo hi c:ℕ} (hm:0< m) (hn:hi≤ m) (hl:0<c) (hz:c≤2)
    (hC: (m:ℝ)/800≤ ((hi-lo:ℕ):ℝ)):
    ∃i:ℕ,lo≤ i∧i<hi∧P (2*i)∧Q (2*i)∧R (m+c*i):=by
  let I:=Finset.Ico lo hi
  let u (i:ℕ):=2*i
  let w (i:ℕ):=m+c*i
  have hu:Injective u:=fun a b h=>Nat.eq_of_mul_eq_mul_left (by decide :0<2) h
  have hw:Injective w:=fun a b h=>
    Nat.eq_of_mul_eq_mul_left hl (Nat.add_left_cancel h)
  have ht (i:ℕ) (h0:i∈I):u i<2*hi:=
    Nat.mul_lt_mul_of_pos_left (Finset.mem_Ico.mp h0).2 (by decide)
  have hB (i:ℕ) (h0:i∈I):w i< m+c*hi:=
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (Finset.mem_Ico.mp h0).2 hl) _
  have hv: (aB P (2*hi):ℝ)+aB Q (2*hi)+
      aB R (m+c*hi)<I.card:=by
    have hp:=hP (2*hi)
    have hq:=hQ (2*hi)
    have hr:=hR (m+c*hi)
    have hE: (c:ℝ)*(hi:ℝ)≤2*(m:ℝ):=by
      exact_mod_cast (Nat.mul_le_mul hz hn)
    have hh: (hi:ℝ)≤ (m:ℝ):=Nat.cast_le.mpr hn
    have hF: (0:ℝ)< m:=Nat.cast_pos.mpr hm
    push_cast at hp hq hr
    rw [show I.card=hi-lo from Nat.card_Ico lo hi]
    linarith
  obtain ⟨i,h0,hA⟩:=
    jv I u u w hu hu hw ht ht hB P Q R hv
  exact ⟨i,(Finset.mem_Ico.mp h0).1,(Finset.mem_Ico.mp h0).2,hA⟩
theorem gO
    (P Q R:ℕ→Prop)
    (hP:∀N,(aB P N:ℝ)≤ (1/10000:ℝ)*N)
    (hQ:∀N,(aB Q N:ℝ)≤ (1/10000:ℝ)*N)
    (hR:∀N,(aB R N:ℝ)≤ (1/10000:ℝ)*N)
    {m:ℕ} (hm:8000≤ m):
    ∃i:ℕ,0< i∧ (2*i:ℝ)< (m:ℝ)/100∧P (2*i)∧Q (2*i)∧R (m+2*i):=by
  have hl:m≤800*(m/200-(m/400+1)):=by omega
  have hh: (m:ℝ)/800≤ ((m/200-(m/400+1):ℕ):ℝ):=by
    have H: (m:ℝ)≤800*((m/200-(m/400+1):ℕ):ℝ):=by exact_mod_cast hl
    linarith
  obtain ⟨i,ht,hr,h⟩:=eu P Q R hP hQ hR
    (m:=m) (lo:=m/400+1) (hi:=m/200) (c:=2) (by omega)
    (Nat.div_le_self _ _) (by decide) (by decide) hh
  have h0:200*i< m:=by omega
  have hn:200*(i:ℝ)< (m:ℝ):=by exact_mod_cast h0
  exact ⟨i,by omega,by linarith,h⟩
theorem gD
    (P Q R:ℕ→Prop)
    (hP:∀N,(aB P N:ℝ)≤ (1/10000:ℝ)*N)
    (hQ:∀N,(aB Q N:ℝ)≤ (1/10000:ℝ)*N)
    (hR:∀N,(aB R N:ℝ)≤ (1/10000:ℝ)*N)
    {m:ℕ} (hm:8000≤ m):
    ∃i:ℕ,(m:ℝ)/8< (2*i:ℝ)∧ (2*i:ℝ)< (m:ℝ)/6∧
      P (2*i)∧Q (2*i)∧R (m+i):=by
  have hn:m≤800*(m/12-(m/16+1)):=by omega
  have hl: (m:ℝ)/800≤ ((m/12-(m/16+1):ℕ):ℝ):=by
    have H: (m:ℝ)≤800*((m/12-(m/16+1):ℕ):ℝ):=by exact_mod_cast hn
    linarith
  obtain ⟨i,hv,hu,h⟩:=eu P Q R hP hQ hR
    (m:=m) (lo:=m/16+1) (hi:=m/12) (c:=1) (by omega)
    (Nat.div_le_self _ _) (by decide) (by decide) hl
  have hh:m<16*i:=by omega
  have h0:12*i< m:=by omega
  have ht: (m:ℝ)<16*(i:ℝ):=by exact_mod_cast hh
  have hr:12*(i:ℝ)< (m:ℝ):=by exact_mod_cast h0
  exact ⟨i,by linarith,by linarith,by simpa only [one_mul] using h⟩
end a1
end
section
namespace a1
open af a9
open Set
theorem ik
    (p:ℕ) [Fact p.Prime] (ρ:ℝ) (g:a0 p) (O:Set (a0 p))
    (h0:
      (∃m:ℕ,8000≤ m∧∀n:ℕ,0<n→ (n:ℝ)< (m:ℝ)/100→
        bj p ρ g O n (Real.exp (2*(m:ℝ))))∨
      (∃m:ℕ,8000≤ m∧∀n:ℕ,(m:ℝ)/8< (n:ℝ)→ (n:ℝ)< (m:ℝ)/6→
        bj p ρ g O n (Real.exp (-(n:ℝ))*Real.exp (2*(m:ℝ)))))
    (P Q R:ℕ→Prop)
    (hP:∀N,(aB P N:ℝ)≤ (1/10000:ℝ)*N)
    (hQ:∀N,(aB Q N:ℝ)≤ (1/10000:ℝ)*N)
    (hR:∀N,(aB R N:ℝ)≤ (1/10000:ℝ)*N):
    ∃n k:ℕ,P n∧Q n∧R (n+k)∧bj p ρ g O n (Real.exp (2*(k:ℝ))):=by
  rcases h0 with ⟨m,hm,hM⟩ | ⟨m,hm,hM⟩
  · obtain ⟨i,hi,hz,hp,hq,hr⟩:=gO P Q R hP hQ hR hm
    have hh: ((2*i:ℕ):ℝ)< (m:ℝ)/100:=by push_cast;exact hz
    refine ⟨2*i,m,hp,hq,by rwa [Nat.add_comm],hM (2*i) (by omega) hh⟩
  · obtain ⟨i,hv,hu,hp,hq,hr⟩:=gD P Q R hP hQ hR hm
    have hi:i≤ m:=Nat.cast_le.mp (by linarith : (i:ℝ)≤ (m:ℝ))
    have ht: (m:ℝ)/8< ((2*i:ℕ):ℝ):=by push_cast;exact hv
    have hn: ((2*i:ℕ):ℝ)< (m:ℝ)/6:=by push_cast;exact hu
    have hAdd:2*i+(m-i)=m+i:=by omega
    have hl:Real.exp (2*((m-i:ℕ):ℝ))=
        Real.exp (-((2*i:ℕ):ℝ))*Real.exp (2*(m:ℝ)):=by
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using gk hi
    refine ⟨2*i,m-i,hp,hq,by rwa [hAdd],?_⟩
    rw [hl]
    exact hM (2*i) ht hn
end a1
end
section
namespace a1
open av af a9
open Filter Function Matrix MeasureTheory Set Topology
open scoped ENNReal MatrixGroups
variable (p:ℕ) [Fact p.Prime]
theorem jU (n:ℕ) (x:o p)
    [MeasurableSpace (o p)]:
    ((aK p)^[n]) x=a2 p n•x:=by
  induction n with
  | zero=>simp [cb]
  | succ n ih=>
    rw [Function.iterate_succ_apply',ih]
    change a2 p 1• (a2 p n•x)=_
    rw [←mul_smul,←cO p n]
private theorem f4 (g:a0 p) (hg:g.2=1)
    (u:SL(2,ℚ_[p])) (x:o p):
    g• (((1,u):a0 p)•x)=((1,u):a0 p)• (g•x):=by
  rw [←mul_smul,←mul_smul]
  congr 1
  apply Prod.ext
  · change g.1*1=1*g.1
    rw [mul_one,one_mul]
  · change g.2*u=u*g.2
    rw [hg,one_mul,mul_one]
variable [MeasurableSpace (o p)] [BorelSpace (o p)]
theorem gu
    (ν:ProbabilityMeasure (o p)) (hU:aJ p ν)
    (law:o p→Measure ℝ) [∀x,IsFiniteMeasureOnCompacts (law x)]
    {S:Set (o p)} (hS:IsCompact S)
    (hInv:∀x∈S,∀n:ℕ,a2 p n•x∈S)
    {B L:Set (o p)} (hB:MeasurableSet B) (hT:0< (ν:Measure _) B)
    (lh:B⊆S)
    {ρ:ℝ} (lr:0<ρ) (hN:ρ<1)
    (h0:∀x∈B,
      (∀N:ℕ,(aB (fun n=>
        bm law (aI p) L (a2 p n•x)) N:ℝ)≤
          (1/10000:ℝ)*N)∧
      ∀N:ℕ,(aB (fun n=>ba (law (a2 p n•x)) ρ 1)
        N:ℝ)≤ (1/10000:ℝ)*N)
    (hv:∀x∈B,∀n k:ℕ,∃d:ℝ≥0∞,0<d∧d≠∞∧
      law (a2 p k• (a2 p n•x))=
        d• (law (a2 p n•x)).map (fun r:ℝ=> ((Real.exp k)⁻¹)^2*r))
    (hu:∀x∈B,∀n k:ℕ,
      law (((1,aw p^k):a0 p)• (a2 p n•x))=law (a2 p n•x))
    (hE:∀x∈L,∀k:ℕ,law (((1,aw p^k):a0 p)•x)=law x)
    (O:Set (a0 p)) (hO:IsOpen O) (lf:1∈O):
    ∃x∈L,∃y∈L,∃s∈bs ρ,∃g∈O,
      y=g• (a5 p s•x)∧law x=law y:=by
  obtain ⟨W,C,hW,hZ,hC,lk,hJ⟩:=
    fU p ρ lr hN O hO lf
  have hH:=ga p ν hU
    hS hInv hB lh W hW hZ C hC lk
  have hz:∃x∈B,∃ (j:ℕ) (g:a0 p),aw p^j∉C∧g∈W∧
      g•x∈B∧g•x=((1,aw p^j):a0 p)•x∧
      ¬∃s:ℝ,g.1=(a5 p s).1:=by
    by_contra hn
    have hX: (ν:Measure (o p)) B=0:=by
      apply measure_eq_zero_iff_ae_notMem.2
      filter_upwards [hH] with x hx hl
      exact hn ⟨x,hl,hx hl⟩
    exact hT.ne' hX
  obtain ⟨x,hx,j,g,_,hg,hy,ln,ih⟩:=hz
  let y:=g•x
  let P (n:ℕ):=bm law (aI p) L (a2 p n•x)
  let Q (n:ℕ):=bm law (aI p) L (a2 p n•y)
  let R (n:ℕ):=ba (law (a2 p n•x)) ρ 1
  have lg (n k:ℕ) (hP:P n) (hQ:Q n) (hR:R (n+k))
      (hM:bj p ρ g O n (Real.exp (2*(k:ℝ)))):
      ∃x∈L,∃y∈L,∃s∈bs ρ,∃g∈O,
        y=g• (a5 p s•x)∧law x=law y:=by
    have hF:=gm p law x n k ρ
      (hv x hx n k) hR
    have hh:a2 p n•y=((1,aw p^j):a0 p)• (a2 p n•x):=by
      rw [show y=((1,aw p^j):a0 p)•x from ln]
      exact f4 p (a2 p n) rfl _ _
    have lj:law (a2 p n•x)=law (a2 p n•y):=by
      rw [hh,hu x hx n j]
    obtain ⟨t,ht,ll,hr,lq⟩:=
      g0 law (aI p) L
        (a2 p n•x) (a2 p n•y) lj hP hQ (Real.exp_pos _) hF
    let X:=a5 p t• (a2 p n•x)
    let Y:=a5 p t• (a2 p n•y)
    have hY:Y=((1,aw p^j):a0 p)•X:=by
      change a5 p t• (a2 p n•y)=_
      rw [hh]
      exact f4 p (a5 p t) rfl _ _
    have hK:law X=law Y:=by rw [hY,hE X hr j]
    obtain ⟨s,hs,e,he,hA⟩:=bj.pair p hM
      (show y=g•x from rfl) ht.le ll
    exact ⟨X,hr,Y,lq,s,hs,e,he,hA,hK⟩
  obtain ⟨n,k,hP,hQ,hR,hV⟩:=ik p ρ g O
    (hJ g hg ih) P Q R (h0 x hx).1 (h0 y hy).1 (h0 x hx).2
  exact lg n k hP hQ hR hV
end a1
end
section
namespace a1
open Filter Function MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators ENNReal
private noncomputable def bo {X:Type*} (T:X→X) (f:X→ℝ):ℕ→X→ℝ
  | 0,_=>0
  | n+1,x=>max 0 (f x+bo T f n (T x))
private theorem fk {X:Type*} (T:X→X) (f:X→ℝ):
    ∀n x,0≤bo T f n x
  | 0,_=>le_rfl
  | _+1,_=>le_max_left _ _
private theorem fq {X:Type*} (T:X→X) (f:X→ℝ) (x:X):
    Monotone (fun n=>bo T f n x):=by
  apply monotone_nat_of_le_succ
  suffices H:∀n x,bo T f n x≤bo T f (n+1) x from fun n=>H n x
  intro n
  induction n with
  | zero=>exact fk T f 1
  | succ n ih=>
    intro x
    exact max_le_max le_rfl (add_le_add_right (ih (T x)) _)
private theorem kT {X:Type*} (T:X→X) (f:X→ℝ):
    ∀n x,∑j∈Finset.range n,f ((T^[j]) x)≤bo T f n x:=by
  intro n
  induction n with
  | zero=>simp [bo]
  | succ n ih=>
    intro x
    rw [Finset.sum_range_succ']
    simp only [Function.iterate_succ_apply,Function.iterate_zero,id_eq]
    rw [add_comm]
    exact (add_le_add_right (ih (T x)) _).trans (le_max_right _ _)
private theorem jh
    {X:Type*} (T:X→X) (G:Set X) (x:X) (N:ℕ):
    (aB (fun n=> (T^[n]) x∈G) N:ℝ)=
      ∑n∈Finset.range N,Gᶜ.indicator (fun _:X=> (1:ℝ)) ((T^[n]) x):=by
  classical
  unfold aB
  rw [Finset.card_eq_sum_ones,Nat.cast_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn: (T^[n]) x∈G<;>simp [hn]
theorem gR
    {X:Type*} [MeasurableSpace X] (μ:Measure X) [IsFiniteMeasure μ]
    {T:X→X} (hT:MeasurePreserving T μ μ) {G:Set X} (hG:MeasurableSet G)
    {ε:ℝ} (hε:0<ε):
    ∃C:Set X,MeasurableSet C∧μ Cᶜ≤ENNReal.ofReal (μ.real Gᶜ/ε)∧
      ∀x∈C,∀N:ℕ,(aB (fun n=> (T^[n]) x∈G) N:ℝ)≤ε*N:=by
  let B:=Gᶜ
  let b:=B.indicator (fun _:X=> (1:ℝ))
  let f (x:X):=b x-ε
  let M:=bo T f
  let E (n:ℕ):={x | 0<M n x}
  have hB:MeasurableSet B:=hG.compl
  have hb:Measurable b:=measurable_const.indicator hB
  have hN (x:X):b x≤1:=by
    by_cases h:x∈B<;>simp [b,h]
  have hS:Measurable f:=hb.sub_const _
  have hR:Integrable f μ:=
    ((integrable_const (1:ℝ)).indicator hB).sub (integrable_const _)
  have hr (n:ℕ) (x:X):0≤M n x:=fk T f n x
  have hJ (n:ℕ) (x:X):M n x≤n:=by
    induction n generalizing x with
    | zero=>simp [M,bo]
    | succ n ih=>
      change max 0 (f x+M n (T x))≤ ((n+1:ℕ):ℝ)
      rw [Nat.cast_succ]
      have h:=ih (T x)
      have hF:=hN x
      refine max_le (by positivity) ?_
      change b x-ε+M n (T x)≤ (n:ℝ)+1
      linarith
  have hv (n:ℕ):Measurable (M n):=by
    induction n with
    | zero=>exact measurable_const
    | succ n ih=>exact measurable_const.max (hS.add (ih.comp hT.measurable))
  have h0 (n:ℕ):Integrable (M n) μ:=
    (integrable_const (n:ℝ)).mono' (hv n).aestronglyMeasurable<| ae_of_all _ fun x=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (hr n x)]
      exact hJ n x
  have hE (n:ℕ):MeasurableSet (E n):=measurableSet_lt measurable_const (hv n)
  have hC:Monotone E:=fun n m hV x hx=>
    hx.trans_le (fq T f x hV)
  have hU (n:ℕ):∫x,M n (T x)∂μ=∫x,M n x∂μ:=by
    have h:AEStronglyMeasurable (M n) (μ.map T):=hT.map_eq.symm▸ (h0 n).aestronglyMeasurable
    rw [←integral_map hT.measurable.aemeasurable h,hT.map_eq]
  have hz (n:ℕ):ε*μ.real (E n)≤μ.real B:=by
    cases n with
    | zero=>simp [E,M,bo]
    | succ n=>
      let D:=E (n+1)
      have hD:MeasurableSet D:=hE _
      have hH (x:X):M (n+1) x-M n (T x)≤D.indicator f x:=by
        by_cases hx:x∈D
        · have hh:0< max 0 (f x+M n (T x)):=hx
          have hPos:0<f x+M n (T x):=by
            by_contra! h
            rw [max_eq_left h] at hh
            exact (lt_irrefl 0 hh)
          rw [indicator_of_mem hx]
          change max 0 (f x+M n (T x))-M n (T x)≤f x
          rw [max_eq_right hPos.le,add_sub_cancel_right]
        · have hh:¬0<M (n+1) x:=hx
          have hM:M (n+1) x=0:=(le_of_not_gt hh).antisymm (hr (n+1) x)
          rw [indicator_of_notMem hx,hM,zero_sub]
          exact neg_nonpos.mpr (hr n (T x))
      have hComp:Integrable (fun x=>M n (T x)) μ:=hT.integrable_comp_of_integrable (h0 n)
      have hn:=integral_mono ((h0 (n+1)).sub hComp) (hR.indicator hD) hH
      change (∫x,M (n+1) x-M n (T x)∂μ)≤_ at hn
      rw [integral_sub (h0 (n+1)) hComp,hU] at hn
      have hA:∫x,M n x∂μ≤∫x,M (n+1) x∂μ:=
        integral_mono (h0 n) (h0 (n+1)) (fun x=>fq T f x (Nat.le_succ n))
      have hl:0≤∫x,D.indicator f x∂μ:=
        (sub_nonneg.mpr hA).trans hn
      have hQ:D.indicator f=(D∩B).indicator (fun _:X=> (1:ℝ))-
          D.indicator (fun _:X=>ε):=by
        ext x
        by_cases hx:x∈D<;>by_cases hy:x∈B<;>simp [f,b,hx,hy]
      rw [hQ] at hl
      change 0≤∫x,(D∩B).indicator (fun _:X=> (1:ℝ)) x-
        D.indicator (fun _:X=>ε) x∂μ at hl
      rw [integral_sub ((integrable_const (1:ℝ)).indicator (hD.inter hB))
        ((integrable_const ε).indicator hD),integral_indicator_const 1 (hD.inter hB),
        integral_indicator_const ε hD,smul_eq_mul,smul_eq_mul,mul_one] at hl
      have hX:μ.real (D∩B)≤μ.real B:=measureReal_mono inter_subset_right
      change ε*μ.real D≤μ.real B
      linarith
  let hu:=⋃n,E n
  have hO:MeasurableSet hu:=MeasurableSet.iUnion hE
  refine ⟨huᶜ,hO.compl,?_,?_⟩
  · rw [compl_compl,hC.measure_iUnion]
    refine iSup_le fun n=> ?_
    have hK:μ.real (E n)≤μ.real B/ε:=(le_div_iff₀ hε).2 (by
      simpa only [mul_comm] using hz n)
    rw [←ENNReal.ofReal_toReal (measure_ne_top μ (E n))]
    exact ENNReal.ofReal_le_ofReal hK
  · intro x hx N
    have hY:¬0<M N x:=fun h=>hx (mem_iUnion.mpr ⟨N,h⟩)
    have ht:=kT T f N x
    change (∑j∈Finset.range N,(b ((T^[j]) x)-ε))≤M N x at ht
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
      ←jh T G x N] at ht
    linarith
theorem dR
    {X:Type*} [MeasurableSpace X] (μ:Measure X) [IsFiniteMeasure μ]
    {T:X→X} (hT:MeasurePreserving T μ μ) {G:Set X} (hG:NullMeasurableSet G μ)
    {ε:ℝ} (hε:0<ε):
    ∃C:Set X,MeasurableSet C∧μ Cᶜ≤ENNReal.ofReal (μ.real Gᶜ/ε)∧
      ∀x∈C,∀N:ℕ,(aB (fun n=> (T^[n]) x∈G) N:ℝ)≤ε*N:=by
  classical
  obtain ⟨G',hSub,hr,hl⟩:=hG.exists_measurable_subset_ae_eq
  obtain ⟨C,hC,h0,hh⟩:=gR μ hT hr hε
  have hM:μ.real G'ᶜ=μ.real Gᶜ:=congrArg ENNReal.toReal (measure_congr hl.compl)
  refine ⟨C,hC,hM▸h0,fun x hx N=>le_trans ?_ (hh x hx N)⟩
  apply Nat.cast_le.mpr
  unfold aB
  exact Finset.card_le_card fun n hn=>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1,
      fun ht=> (Finset.mem_filter.mp hn).2 (hSub ht)⟩
end a1
end
section
namespace a1
open Filter Function MeasureTheory Set
open scoped ENNReal
theorem gG {X:Type*} [MeasurableSpace X]
    (μ:Measure X) [IsProbabilityMeasure μ] {T:X→X} (hT:MeasurePreserving T μ μ)
    {S G D:Set X} (hS:MeasurableSet S) (hN:S∈ae μ)
    (hG:NullMeasurableSet G μ) (hD:NullMeasurableSet D μ)
    (hH:μ Gᶜ≤ENNReal.ofReal (1/40000))
    (hz:μ Dᶜ≤ENNReal.ofReal (1/40000))
    (P:X→Prop) (hP:∀ᵐ x∂μ,P x):
    ∃B:Set X,MeasurableSet B∧0<μ B∧B⊆S∧
      ∀x∈B,P x∧
        (∀N:ℕ,(aB (fun n=> (T^[n]) x∈G) N:ℝ)≤ (1/10000:ℝ)*N)∧
        ∀N:ℕ,(aB (fun n=> (T^[n]) x∈D) N:ℝ)≤ (1/10000:ℝ)*N:=by
  have hε:0< (1/10000:ℝ):=by norm_num
  obtain ⟨C,hC,hu,hr⟩:=dR μ hT hG hε
  obtain ⟨E,hE,hA,ht⟩:=dR μ hT hD hε
  have hh {U:Set X} (hU:μ U≤ENNReal.ofReal (1/40000)):
      ENNReal.ofReal (μ.real U/ (1/10000:ℝ))≤ENNReal.ofReal (1/4:ℝ):=by
    have h:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hU
    rw [ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤1/40000)] at h
    have h₀:μ.real U/ (1/10000:ℝ)≤1/4:=(div_le_iff₀ hε).2 (by
      change (μ U).toReal≤_
      linarith)
    exact ENNReal.ofReal_le_ofReal h₀
  have hv:=hu.trans (hh hH)
  have hF:=hA.trans (hh hz)
  obtain ⟨Z,hM,hZ,hK⟩:=exists_measurable_superset_of_null (ae_iff.1 hP)
  let B:=(S∩Zᶜ)∩ (C∩E)
  have hB:MeasurableSet B:=(hS.inter hZ.compl).inter (hC.inter hE)
  have h0:μ Bᶜ≤ENNReal.ofReal (1/2:ℝ):=by
    have hO:Bᶜ=(Sᶜ∪Z)∪ (Cᶜ∪Eᶜ):=by simp [B,compl_inter]
    rw [hO]
    calc
      μ ((Sᶜ∪Z)∪ (Cᶜ∪Eᶜ))≤ (μ Sᶜ+μ Z)+(μ Cᶜ+μ Eᶜ):=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) (measure_union_le _ _))
      _≤_:=by
        rw [mem_ae_iff.mp hN,hK,add_zero,zero_add]
        refine (add_le_add hv hF).trans ?_
        rw [←ENNReal.ofReal_add (by norm_num) (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hJ:0<μ B:=by
    by_contra hn
    have hb:μ B=0:=nonpos_iff_eq_zero.mp (le_of_not_gt hn)
    have hl:=measure_add_measure_compl (μ:=μ) hB
    rw [hb,zero_add,measure_univ] at hl
    rw [hl] at h0
    have h:=ENNReal.toReal_mono ENNReal.ofReal_ne_top h0
    rw [ENNReal.toReal_one,ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤1/2)] at h
    linarith
  refine ⟨B,hB,hJ,fun x hx=>hx.1.1,fun x hx=> ?_⟩
  have hQ:P x:=by
    by_contra hn
    exact hx.1.2 (hM hn)
  exact ⟨hQ,hr x hx.2.1,ht x hx.2.2⟩
end a1
end
section
namespace a1
open av af a9
open Filter Function Matrix MeasureTheory MeasureTheory.Measure Set Topology
open Matrix.SpecialLinearGroup
open scoped ENNReal MatrixGroups
section Arithmetic
variable (p:ℕ) [Fact p.Prime]
variable [MeasurableSpace (o p)] [BorelSpace (o p)]
variable [MeasurableSpace (a4 p)] [BorelSpace (a4 p)]
omit [MeasurableSpace (a4 p)] [BorelSpace (a4 p)] in
private theorem f9
    (ν:ProbabilityMeasure (o p)) (h0:aJ p ν) (n:ℕ):
    MeasurePreserving (fun x:o p=>a2 p n•x) (ν:Measure _) ν:=
  bf p ν h0
    ⟨(Real.exp n)⁻¹,inv_pos.mpr (Real.exp_pos _)⟩
private theorem gJ
    (ν:ProbabilityMeasure (o p)) (hh:aJ p ν)
    {K:Set (o p)} (hK:IsCompact K) (lj: (ν:Measure (o p)) K=1)
    (A:Set (ab p)) (hA:A.Countable)
    (law:o p→Measure ℝ) [∀x,IsFiniteMeasureOnCompacts (law x)]
    (h0:∀ᵐ x∂(ν:Measure (o p)),ax p A x∧
      ao p (ν:Measure (o p)) A x (law x))
    (hu:∀ᵐ x∂(ν:Measure (o p)),∀n:ℕ,∃d:ℝ≥0∞,0<d∧d≠∞∧
      law (a2 p n•x)=d• (law x).map (fun r:ℝ=> ((Real.exp n)⁻¹)^2*r))
    (ht:∀ᵐ x∂(ν:Measure (o p)),∀n:ℕ,
      law (((1,aw p^n):a0 p)•x)=law x)
    (ih:∀ᵐ x∂(ν:Measure (o p)),law x univ=∞)
    (C:ℕ)
    (lg:∀ {D:Set (o p)},MeasurableSet D→
      ∀level:ℝ≥0∞,level≠∞→
        level* (ν:Measure (o p)) (⋃n:ℕ,b8 law (fun x=>
          (law x).restrict (aR (aI p) D x)) level (n+1))≤
            (C:ℝ≥0∞)* (ν:Measure (o p)) D):False:=by
  let :PolishSpace (o p):=c5 p
  let μ:Measure (o p):=ν
  let S:=μ.support
  obtain ⟨hS,hInv,hF⟩:=dM p ν hh
    hK lj A hA law h0
  have hZ (x:o p) (hx:x∈S) (n:ℕ):a2 p n•x∈S:=
    hInv ⟨(Real.exp n)⁻¹,inv_pos.mpr (Real.exp_pos _)⟩ hx
  let w:ℝ:=1/40000
  let c:ℝ:=16*(C:ℝ)
  let ε:ℝ:=w/(c+1)
  have hw:0<w:=by norm_num [w]
  have hc:0≤c:=by dsimp [c];positivity
  have hε:0<ε:=div_pos hw (by linarith)
  obtain ⟨L,hL,ln,hX,hl⟩:=
    g7 p μ A hA law h0
      (hF.and ht) (ENNReal.ofReal_pos.mpr hε).ne'
  let G:={x | bm law (aI p) L x}
  obtain ⟨hG,hN⟩:=jz p μ A hA law h0 C lg
    hL.isClosed.measurableSet
  have hQ:μ Gᶜ≤ENNReal.ofReal w:=by
    have hV: (16:ℝ≥0∞)* (C:ℝ≥0∞)=ENNReal.ofReal c:=by
      rw [show c=16*(C:ℝ) from rfl,ENNReal.ofReal_mul (by norm_num)]
      simp
    calc
      μ Gᶜ≤ENNReal.ofReal c*μ Lᶜ:=hV▸hN
      _≤ENNReal.ofReal c*ENNReal.ofReal ε:=by gcongr
      _=ENNReal.ofReal (c*ε):=(ENNReal.ofReal_mul hc).symm
      _≤ENNReal.ofReal w:=by
        apply ENNReal.ofReal_le_ofReal
        dsimp only [ε]
        rw [←mul_div_assoc]
        apply (div_le_iff₀ (by linarith :0<c+1)).2
        nlinarith
  have hr (E:Set ℝ) (hE:MeasurableSet E):AEMeasurable (fun x=>law x E) μ:=
    bZ p μ A hA law h0 hE
  have lf:∀ᵐ x∂μ,IsFiniteMeasureOnCompacts (law x)∧law x {0}=0∧
      law x (Ioo (-1:ℝ) 1)=1:=by
    filter_upwards [h0,ih,gB p ν hh A hA law
      h0 hu] with x hx hY hR
    exact ⟨hx.2.1,hR hY,hx.2.2.1⟩
  obtain ⟨ρ,hz,hT,hJ⟩:=h5 μ law hr lf
    (ENNReal.ofReal_pos.mpr hw)
  let D:={x | ba (law x) ρ 1}
  have hD:NullMeasurableSet D μ:=by
    apply nullMeasurableSet_lt
    · exact (ENNReal.continuous_const_mul (by norm_num : (2:ℝ≥0∞)≠∞)).measurable.comp_aemeasurable
        (hr _ measurableSet_Icc)
    · exact hr _ measurableSet_Icc
  have hM:μ Dᶜ≤ENNReal.ofReal w:=by
    have ll:Dᶜ={x | law x (Icc (-1:ℝ) 1)≤2*law x (Icc (-ρ) ρ)}:=by
      ext x
      simp [D,ba]
    rw [ll]
    exact hJ.le
  have hv:=f9 p ν hh
  have hH:MeasurePreserving (aK p) μ μ:=hv 1
  have hC:∀ᵐ x∂μ,∀n:ℕ,
      (∀k:ℕ,∃d:ℝ≥0∞,0<d∧d≠∞∧
        law (a2 p k• (a2 p n•x))=
          d• (law (a2 p n•x)).map (fun r:ℝ=> ((Real.exp k)⁻¹)^2*r))∧
      (∀k:ℕ,law (((1,aw p^k):a0 p)• (a2 p n•x))=
        law (a2 p n•x)):=
    ae_all_iff.2 fun n=> (hv n).quasiMeasurePreserving.tendsto_ae.eventually
      (hu.and ht)
  obtain ⟨B,hB,hU,lk,hn⟩:=
    gG μ hH hS.isClosed.measurableSet
      (show S∈ae μ from support_mem_ae) hG hD hQ hM _ hC
  apply fK p μ A law hS hInv hL
    (i4 ρ) (gV hz)
    hX (fun x hx=> ⟨(hl x hx).1,(hl x hx).2.1⟩) (fun x hx=> (hl x hx).2.2.1)
  intro O hO lh
  apply gu p ν hh law hS hZ hB hU lk hz hT
    _ (fun x hx n=> ((hn x hx).1 n).1) (fun x hx n=> ((hn x hx).1 n).2)
    (fun x hx=> (hl x hx).2.2.2) O hO lh
  intro x hx
  simpa only [jU,G,D,Set.mem_ofPred_eq] using (hn x hx).2
theorem fX
    (ν:ProbabilityMeasure (o p)) (h0:aJ p ν)
    (hE:b5 (aP p) ν)
    {K:Set (o p)} (hK:IsCompact K) (hl: (ν:Measure (o p)) K=1):
    a8 (aK p) ν=0:=by
  classical
  let μ:Measure (o p):=ν
  obtain ⟨R,N,B,V,hR,hC,hv⟩:=jm p hK
  obtain ⟨A,raw,hA,hSub,hr,hu⟩:=gE p ν h0
    hK hl (Set.countable_range B)
  let law (x:o p):Measure ℝ:=
    if IsFiniteMeasureOnCompacts (raw x) then raw x else 0
  let :∀x,IsFiniteMeasureOnCompacts (law x):=fun x=>by
    dsimp only [law]
    split_ifs with h
    · exact h
    · infer_instance
  have hh:∀ᵐ x∂μ,ax p A x∧ao p μ A x (law x):=
    hr.mono fun x hx=>by rwa [show law x=raw x from if_pos hx.2.1]
  have hz:∀ᵐ x∂μ,∀n:ℕ,IsFiniteMeasureOnCompacts (raw (a2 p n•x)):=
    ae_all_iff.2 fun n=> (f9 p ν h0 n).quasiMeasurePreserving.tendsto_ae.eventually
      (hr.mono fun _ hx=>hx.2.1)
  have ht:∀ᵐ x∂μ,∀n:ℕ,∃d:ℝ≥0∞,0<d∧d≠∞∧
      law (a2 p n•x)=d• (law x).map (fun r:ℝ=> ((Real.exp n)⁻¹)^2*r):=by
    filter_upwards [hr,hu,hz] with x hx hF hn n
    rw [show law x=raw x from if_pos hx.2.1,
      show law (a2 p n•x)=raw (a2 p n•x) from if_pos (hn n)]
    exact hF.1 n
  have hB:∀ᵐ x∂μ,∀n:ℕ,law (((1,aw p^n):a0 p)•x)=law x:=by
    filter_upwards [hu] with x hx n
    dsimp only [law]
    rw [hx.2 n]
  rcases fG p ν h0 hE
      hK hl A hA law hh with hn | hInf
  · apply g5 p ν h0 hK hl A hA
    filter_upwards [hh,hn,ib p ν h0 A hA law hh ht]
      with x hx h₁ h₂
    exact ⟨hx.1,h₂ h₁▸hx.2⟩
  · obtain ⟨C,hH⟩:=gI p ν h0 hK hl A hA law hh
      hR B V (fun j=>hSub (mem_range_self j)) (fun j=> (hv j).1) hC (fun j=> (hv j).2)
    exact (gJ p ν h0 hK hl A hA law hh
      ht hB hInf C hH).elim
end Arithmetic
end a1
end
open MeasureTheory Set
open a1 av af a9
open scoped ENNReal
set_option maxHeartbeats 1500000 in
theorem l1:OMA.cd.H2:=by
  intro p ht K hK m b ν h0 hn
  let :MeasurableSpace (o p):=m
  let :BorelSpace (o p):=b
  let :MeasurableSpace (a4 p):=borel (a4 p)
  let :BorelSpace (a4 p):=⟨rfl⟩
  let μ:ProbabilityMeasure (o p):=ν
  have hl:aJ p μ:=h0.1
  have hh:b5 (aP p) μ:=h0.2
  let step (x:o p):o p:=
    ((Matrix.SpecialLinearGroup.diag2 (Real.exp 1)⁻¹
        (inv_ne_zero (Real.exp_ne_zero _)),1):a0 p)•x
  have hr:step=aK p:=by
    funext x
    simp only [step,aK,a2,Nat.cast_one]
  change a8 step μ=0
  rw [hr]
  exact fX p μ hl hh hK hn
end
section
section
open scoped MatrixGroups
open Matrix.SpecialLinearGroup
namespace a9
open scoped Matrix
end a9
end
theorem l2:OMA.cd.H3:=by
  intro p hh δ h0 hl
  exact a9.kL p δ h0
end
theorem l4:OMA.cf.H1:=
  OMA.cd.main l0 l1 l2
end
section
open Filter Set
theorem l5:OMA.cf.H2:=by
  intro p _ ξ h
  let u (q:ℕ):=q* (padicNorm p q:ℝ)*distToNearestInt (q*ξ)
  have b:∀ᶠ q in atTop,0≤u q:= .of_forall fun q=>by
    have :=padicNorm.nonneg (p:=p) (q:ℚ)
    unfold u distToNearestInt
    positivity
  have c:=not_not.1 (h∘Real.sSup_of_not_bddAbove)
  obtain ⟨k,hk⟩:=exists_nat_one_div_lt (lt_of_le_of_ne (le_liminf_of_le c b) h.symm)
  exact mem_iUnion.2 ⟨k,eventually_atTop.1 ((eventually_lt_of_lt_liminf hk ⟨0,b⟩).mono fun _ e=>e.le)⟩
end
theorem OMA.solution:type_of%@Bugeaud08.problem_10_8.variants.exceptional_set_dimH_zero:=
  OMA.cf.main l4 l5
