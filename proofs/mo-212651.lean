import OMAStatements.S_mo_212651
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.CategoryTheory.Sites.Subcanonical
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Unramified.LocalStructure
open CategoryTheory.Limits (pullback)
open CategoryTheory.Category (assoc id_comp comp_id)
open CommRingCat (ofHom hom_ext)
open AlgebraicGeometry.Scheme (ΓSpecIso ΓSpecIso_inv_naturality ΓSpecIso_naturality homOfLE_ι)
open AlgebraicGeometry.Scheme (toSpecΓ_naturality)
open AlgebraicGeometry.Scheme.Hom (comp_appTop id_appTop resLE_comp_ι appLE)
open AlgebraicGeometry.Scheme.Opens (topIso_inv topIso_hom)
open IsLocalization (mk'_spec mk'_spec' mk'_eq_iff_eq_mul ringHom_ext map_eq_zero_iff)
open IsLocalization.Away (invSelf mul_invSelf lift_eq algebraMap_isUnit)
open CategoryTheory.ConcreteCategory (congr_hom)
open CategoryTheory.Functor (map_comp_apply map_id_apply)
open AlgebraicGeometry.Proj (awayToSection basicOpen basicOpenToSpec basicOpenIsoSpec toSpecZero)
open Ideal (mem_span_singleton span_singleton_pow subset_span)
open Ideal.Quotient (eq_zero_iff_mem mk_surjective)
open Submonoid (powers)
open CategoryTheory.IsPullback (lift_fst lift_snd of_hasPullback)
open MvPolynomial (eval₂Hom eval₂Hom_X' eval₂Hom_C aeval rename C_mul)
open HomogeneousLocalization (fromZeroRingHom ext_iff_val val_mk val_zero)
open Localization (Away mk_eq_mk' mk_eq_mk_iff r_iff_exists smul_mk)
open TopologicalSpace.Opens (mem_iSup)
open CategoryTheory.Presieve (ofArrows)
open CategoryTheory.Iso (hom_inv_id_assoc inv_hom_id_assoc)
open PrimeSpectrum (topologicalKrullDim_eq_ringKrullDim isClosed_iff_zeroLocus_ideal zeroLocus)
open RingHom.Flat (respectsIso)
open SetLike (pow_mem_graded)
open Equiv (apply_symm_apply symm_apply_apply)
open Finset (mem_range mem_Icc sum_congr sum_eq_zero mul_sum)
open Function (Injective Bijective LeftInverse RightInverse)
open Subsingleton (elim)
open TopologicalSpace (IrreducibleCloseds isTopologicalBasis_of_isOpen_of_nhds)
open AlgebraicGeometry.HasRingHomProperty (appTop of_source_openCover)
open Finset (range Icc)
open RingHom (ker mem_ker algebraMap_toAlgebra)
open Polynomial (eval aeval_X aeval_C degree_eq_natDegree)
open PowerSeries (constantCoeff coeff_zero_eq_constantCoeff isUnit_iff_constantCoeff)
open Algebra (ofId adjoin_le_iff)
open Module (finrank Finite)
open Subtype (val_injective)
open IsLocalization (exists_mk'_eq mk'_mul mk'_add mk'_one)
open Ideal (span_singleton_le_span_singleton mem_map_of_mem quotientInfToPiQuotient)
open MvPolynomial (isHomogeneous_X isHomogeneous_C)
open PowerSeries (coeff_mk)
open Finset (mem_univ mem_filter sum_range_succ)
open AlgebraicGeometry.Proj (basicOpenIsoSpec_hom)
open DirectSum (coeAddMonoidHom Decomposition lof)
open SetLike (GradedMonoid)
open MvPolynomial (coeff_monomial_mul')
open IsLocalization (eq_iff_exists)
open RingEquiv (toCommRingCatIso)
open Submodule (exists_mem_ne_zero_of_ne_bot)
open LinearMap (ker_eq_bot)
open Polynomial BigOperators
namespace A1
lemma u2 {R:Type*} [CommRing R] (t:R) {m : ℕ} (hm:1≤m) (q : ℕ → ℕ → R) (q5:∀ j≤2*m, ∀ l : ℕ,1≤l →
  ∑ i∈Icc j (2*m),(-1:R)^i*(Nat.choose i j:R)*t^(i - j) *
    (if 3*m≤ i+j+l then q i (i+j+l - 3*m) else 0)=0) :
 ∀ i≤2*m, ∀ d : ℕ,t^(2*m)*q i d=0:=by
 let a : ℕ → ℕ → R:=fun u d=>(-1:R)^(2*m - u)*q (2*m - u) d
 have kH:∀ r≤2*m, ∀ s : ℕ,m < r+s →∑ u∈range (r+1),(Nat.choose (2*m - u) (r - u):R)*t^(r - u) *
    (if u≤s then a u (s - u) else 0)=0:=by
  intro r hr s hrs;have hv:=q5 (2*m - r) (Nat.sub_le _ _) (r+s - m) (by omega)
  refine (Finset.sum_bij (fun u _=>2*m - u) ?_ ?_ ?_ ?_).trans hv
  · intro u hu;rw[mem_range] at hu;rw[mem_Icc];omega
  · intro u₁ hu₁ u₂ hu₂ _;rw[mem_range] at hu₁ hu₂;omega
  · intro i hi;rw[mem_Icc] at hi;exact ⟨2*m - i,mem_range.mpr (by omega),by omega⟩
  · intro u hu
    rw[mem_range] at hu;have qcF:2*m - u - (2*m - r)=r - u:=by omega
    have hch:Nat.choose (2*m - u) (2*m - r)=Nat.choose (2*m - u) (r - u):=by
     rw[← Nat.choose_symm (show 2*m - r≤2*m - u by omega),qcF]
    rw[hch,qcF];by_cases hus:u≤s
    · have h3m:3*m≤(2*m - u)+(2*m - r)+(r+s - m):=by omega
      have ke:(2*m - u)+(2*m - r)+(r+s - m) - 3*m=s - u:=by omega
      rw[if_pos hus,if_pos h3m,ke];dsimp only[a];ring
    · have h3m:¬ (3*m≤(2*m - u)+(2*m - r)+(r+s - m)):=by omega
      rw[if_neg hus,if_neg h3m,mul_zero,mul_zero]
 have ha:∀ s : ℕ, ∀ u≤2*m,u≤s→t^(2*m - u)*a u (s - u)=0:=by
  intro s;by_cases hsm:s≤m
  · let c : ℕ → R:=fun u=>t^(2*m - u)*a u (s - u)
    let G:R[X]:=∑ u∈range (s+1),C (c u)*X^u*(1+X)^(s - u);let F:R[X]:=(1+X)^(2*m - s)*G
    have qfv:F=∑ u∈range (s+1),C (c u)*X^u*(1+X)^(2*m - u):=by
     simp only[F,G,mul_sum];refine sum_congr rfl fun u hu => ?_
     rw[mem_range] at hu;have qdb:2*m - s+(s - u)=2*m - u:=by omega
     calc (1+X)^(2*m - s)*(C (c u)*X^u*(1+X)^(s - u))
         = C (c u)*X^u*((1+X)^(2*m - s)*(1+X)^(s - u)):=by ring
       _ = C (c u)*X^u*(1+X)^(2*m - u):=by rw[← pow_add,qdb]
    have qs:∀ u r : ℕ,(C (c u)*X^u*(1+X)^(2*m - u)).coeff r =
      if u≤r then c u*(Nat.choose (2*m - u) (r - u):R) else 0:=by
     intro u r;rw[mul_assoc,coeff_C_mul,coeff_X_pow_mul'];by_cases hur:u≤r
     · simp only[hur, ↓reduceIte,add_comm (1:R[X]) X,coeff_X_add_one_pow]
     · simp only[hur, ↓reduceIte,mul_zero]
    have qbB:∀ r : ℕ,m - s < r→F.coeff r=0:=by
     intro r hr;rw[qfv,finsetSum_coeff];by_cases hr2:r≤2*m
     · have wz:t^(2*m - r) * (∑ u∈range (r+1),(Nat.choose (2*m - u) (r - u):R)*t^(r - u) *
          (if u≤s then a u (s - u) else 0))=0:=by
        rw[kH r hr2 s (by omega),mul_zero]
       rw[← wz,mul_sum]
       have qay:∀ u : ℕ,u≤s→u≤r →c u*(Nat.choose (2*m - u) (r - u):R) =
        t^(2*m - r)*((Nat.choose (2*m - u) (r - u):R) *
         t^(r - u)*a u (s - u)):=by
        intro u hus hur;dsimp only[c]
        have qbj:t^(2*m - u)=t^(2*m - r)*t^(r - u):=by
         rw[← pow_add];congr 1;omega
        rw[qbj];ring
       by_cases hsr:s≤r
       · refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hsr)) ?_).symm.trans
          (sum_congr rfl fun u hu => ?_) |> Eq.symm
         · intro u _ hun
           rw[mem_range] at hun;rw[if_neg (by omega),mul_zero,mul_zero]
         · rw[mem_range] at hu
           rw[qs,if_pos (by omega),if_pos (by omega),qay u (by omega) (by omega)]
       · refine (Finset.sum_subset (Finset.range_mono (show r+1≤s+1 by omega)) ?_).symm.trans
          (sum_congr rfl fun u hu => ?_)
         · intro u _ hun
           rw[mem_range] at hun;rw[qs,if_neg (by omega)]
         · rw[mem_range] at hu
           rw[qs,if_pos (by omega),if_pos (by omega),qay u (by omega) (by omega)]
     · refine sum_eq_zero fun u hu => ?_
       rw[mem_range] at hu;rw[qs]
       split_ifs with hur
       · rw[Nat.choose_eq_zero_of_lt (show 2*m - u < r - u by omega),Nat.cast_zero,mul_zero]
       · rfl
    have qfD:((1+X:R[X])^(2*m - s)).Monic:=by
     rw[add_comm];exact (monic_X_add_C 1).pow _
    have hG0:G=0:=by
     by_contra hG
     have:Nontrivial R[X]:=⟨⟨G,0,hG⟩⟩
     have:Nontrivial R:=Polynomial.nontrivial_iff.mp ‹_›
     have qd4:F.natDegree=((1+X:R[X])^(2*m - s)).natDegree+G.natDegree :=natDegree_mul' (by
       rw[qfD.leadingCoeff,one_mul];exact leadingCoeff_ne_zero.mpr hG)
     have h1deg:((1+X:R[X])^(2*m - s)).natDegree=2*m - s:=by
      have hx1:(1+X:R[X])=X+C 1:=by rw[add_comm,map_one]
      rw[hx1,(monic_X_add_C (1:R)).natDegree_pow,natDegree_X_add_C,mul_one]
     have hlc:F.leadingCoeff=0:=qbB F.natDegree (by omega)
     have hF0:F=0:=leadingCoeff_eq_zero.mp hlc
     have qeu:(F).coeff (((1+X:R[X])^(2*m - s)).natDegree+G.natDegree)=0:=by
      rw[hF0,coeff_zero]
     rw[← qd4] at qeu
     exact leadingCoeff_ne_zero.mpr hG (by
      have:F.leadingCoeff=G.leadingCoeff:=by
       show F.coeff F.natDegree=G.leadingCoeff
       rw[qd4];dsimp only[F];rw[coeff_mul_degree_add_degree,qfD.leadingCoeff,one_mul]
      rw[← this,hlc])
    have hc0:∀ u≤s,c u=0:=by
     intro u
     induction u using Nat.strong_induction_on with
     | h u ih =>
       intro hus;have hgu:G.coeff u=0:=by rw[hG0,coeff_zero]
       simp only[G,finsetSum_coeff] at hgu;rw[Finset.sum_eq_single u] at hgu
       · rw[mul_assoc,coeff_C_mul,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,
          add_comm (1:R[X]) X,coeff_X_add_one_pow,Nat.choose_zero_right,
          Nat.cast_one,mul_one] at hgu
         exact hgu
       · intro v hv hvu
         rw[mem_range] at hv;by_cases hlt:v < u
         · rw[ih v hlt (by omega),map_zero,zero_mul,zero_mul,coeff_zero]
         · rw[mul_assoc,coeff_C_mul,coeff_X_pow_mul',if_neg (by omega),mul_zero]
       · intro hu;exact absurd (mem_range.mpr (by omega)) hu
    intro u _ hus;exact hc0 u hus
  · intro u hu hus
    have hzero:∀ v≤2*m,v≤s→a v (s - v)=0:=by
     intro v
     induction v using Nat.strong_induction_on with
     | h v ih =>
       intro hv hvs;have h0:=kH v hv s (by omega)
       rw[sum_range_succ] at h0
       have qfe:∑ x∈range v,(Nat.choose (2*m - x) (v - x):R)*t^(v - x) *
         (if x≤s then a x (s - x) else 0)=0:=by
        refine sum_eq_zero fun x hx => ?_
        rw[mem_range] at hx;rw[if_pos (by omega),ih x hx (by omega) (by omega),mul_zero]
       rw[qfe,zero_add,Nat.sub_self,Nat.choose_zero_right,Nat.cast_one,
        pow_zero,one_mul,one_mul,if_pos hvs] at h0
       exact h0
    rw[hzero u hu hus,mul_zero]
 intro i hi d;have h1:=ha (2*m - i+d) (2*m - i) (by omega) (by omega)
 have vo:2*m - (2*m - i)=i:=by omega
 have qfG:2*m - i+d - (2*m - i)=d:=by omega
 simp only[a,vo,qfG] at h1
 have qbj:t^(2*m)=t^(2*m - i)*t^i:=by
  rw[← pow_add];congr 1;omega
 have qbt:(-1:R)^i*(-1:R)^i=1:=by
  rw[← mul_pow,neg_one_mul,neg_neg,one_pow]
 calc t^(2*m)*q i d
     = (-1:R)^i*(-1:R)^i*((t^(2*m - i)*t^i)*q i d):=by
         rw[qbt,one_mul,qbj]
   _ = (-1:R)^i*t^(2*m - i)*(t^i*((-1:R)^i*q i d)):=by ring
   _ = 0:=by rw[h1,mul_zero]
lemma vY (m : ℕ) : (1 / 4 : ℝ)*(m : ℝ)^2 ≤ ((∑ j∈(range (2*m+1)).filter (fun j=>3*m≤2*j),
   (2*j - 3*m+1) : ℕ) : ℝ):=by
 suffices h:m^2 ≤ 4*∑ j∈(range (2*m+1)).filter (fun j=>3*m≤2*j),
   (2*j - 3*m+1) by
  set S:=∑ j∈(range (2*m+1)).filter (fun j=>3*m≤2*j),(2*j - 3*m+1)
  have hr:((m^2 : ℕ) : ℝ)≤((4*S : ℕ) : ℝ):=Nat.cast_le.mpr h
  rw[Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] at hr
  linarith
 have qdb:∀ k : ℕ,(∑ j∈(range (2*(2*k)+1)).filter (fun j=>3*(2*k)≤2*j),
   (2*j - 3*(2*k)+1))=(k+1)^2:=by
  intro k
  have qbH:(range (2*(2*k)+1)).filter (fun j=>3*(2*k)≤2*j) =
   Icc (3*k) (4*k):=by
   ext j;simp only[mem_filter,mem_range,mem_Icc];omega
  rw[qbH]
  have qbb:∑ j∈Icc (3*k) (4*k),(2*j - 3*(2*k)+1) =
   ∑ r∈range (k+1),(2*r+1):=by
   refine Finset.sum_bij (fun j _=>j - 3*k) ?_ ?_ ?_ ?_
   · intro j hj;rw[mem_Icc] at hj;rw[mem_range];omega
   · intro j₁ hj₁ j₂ hj₂ _;rw[mem_Icc] at hj₁ hj₂;omega
   · intro r hr;rw[mem_range] at hr;exact ⟨3*k+r,mem_Icc.mpr (by omega),by omega⟩
   · intro j hj;rw[mem_Icc] at hj;omega
  rw[qbb]
  clear qbH qbb
  induction k with
  | zero=>simp
  | succ n ih=>rw[sum_range_succ,ih];ring
 have hodd:∀ k : ℕ,(∑ j∈(range (2*(2*k+1)+1)).filter (fun j=>3*(2*k+1)≤2*j),
   (2*j - 3*(2*k+1)+1))=(k+1)*(k+2):=by
  intro k
  have qbH:(range (2*(2*k+1)+1)).filter (fun j=>3*(2*k+1)≤2*j) =
   Icc (3*k+2) (4*k+2):=by
   ext j;simp only[mem_filter,mem_range,mem_Icc];omega
  rw[qbH]
  have qbb:∑ j∈Icc (3*k+2) (4*k+2),(2*j - 3*(2*k+1)+1) =
   ∑ r∈range (k+1),(2*r+2):=by
   refine Finset.sum_bij (fun j _=>j - (3*k+2)) ?_ ?_ ?_ ?_
   · intro j hj;rw[mem_Icc] at hj;rw[mem_range];omega
   · intro j₁ hj₁ j₂ hj₂ _;rw[mem_Icc] at hj₁ hj₂;omega
   · intro r hr;rw[mem_range] at hr;exact ⟨3*k+2+r,mem_Icc.mpr (by omega),by omega⟩
   · intro j hj;rw[mem_Icc] at hj;omega
  rw[qbb]
  clear qbH qbb
  induction k with
  | zero=>simp
  | succ n ih=>rw[sum_range_succ,ih];ring
 rcases Nat.even_or_odd' m with ⟨k,rfl | rfl⟩
 · rw[qdb k]
   have:4*(k+1)^2=(2*k)^2+(8*k+4):=by ring
   omega
 · rw[hodd k]
   have:4*((k+1)*(k+2))=(2*k+1)^2+(8*k+7):=by ring
   omega
end A1
open A1
open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial BigOperators
namespace A2
section DVR
variable (K:Type) [Field K]
lemma yG {f:PowerSeries K} (hf:f≠0) :
 ∃ (d : ℕ) (u:(PowerSeries K)ˣ),f=PowerSeries.X^d*(u:PowerSeries K) ∧
  f.order=(d : ℕ∞):=by
 have hfin:f.order≠⊤:=(PowerSeries.order_finite_iff_ne_zero.mpr hf).ne
 set d:=f.order.toNat
 have qaR:f.order=(d : ℕ∞):=(ENat.natCast_toNat hfin).symm
 obtain ⟨u,hu⟩:PowerSeries.X^d∣f:=PowerSeries.X_pow_order_dvd
 have hu0:constantCoeff u≠0:=by
  intro hc;obtain ⟨v,rfl⟩:=PowerSeries.X_dvd_iff.mpr hc
  have qfm:PowerSeries.X^(d+1)∣f:=⟨v,by rw[hu];ring⟩
  have hle:((d+1 : ℕ) : ℕ∞)≤f.order :=
   PowerSeries.le_order f _ (fun i hi=>PowerSeries.X_pow_dvd_iff.mp qfm i
     (ENat.natCast_lt_natCast.mp hi))
  rw[qaR] at hle;exact absurd (ENat.natCast_le_natCast.mp hle) (by omega)
 obtain ⟨u',rfl⟩:=isUnit_iff_constantCoeff.mpr (IsUnit.mk0 _ hu0);exact ⟨d,u',hu,qaR⟩
lemma vF:IsNoetherianRing (PowerSeries K):=by
 classical
 rw[isNoetherianRing_iff_ideal_fg];intro I;by_cases hI:I=⊥
 · rw[hI];exact ⟨∅,by simp⟩
 · have hex:∃ n : ℕ, ∃ f∈I,f≠0∧f.order=(n : ℕ∞):=by
    obtain ⟨f,hfI,hf0⟩:=exists_mem_ne_zero_of_ne_bot hI;obtain ⟨d,_,_,qaR⟩:=yG K hf0
    exact ⟨d,f,hfI,hf0,qaR⟩
   let d:=Nat.find hex;refine ⟨{PowerSeries.X^d},le_antisymm ?_ ?_⟩
   · rw[Finset.coe_singleton,Ideal.span_singleton_le_iff_mem]
     obtain ⟨f,hfI,hf0,qaR⟩:=Nat.find_spec hex;obtain ⟨d',u',hfu,hord'⟩:=yG K hf0
     have hdd:d'=d:=ENat.natCast_inj.mp (hord'.symm.trans qaR);subst hdd
     have hxeq:PowerSeries.X^d=(↑u'⁻¹:PowerSeries K)*f:=by
      rw[hfu]
      calc (PowerSeries.X:PowerSeries K)^d
          = (↑u'⁻¹ * ↑u')*PowerSeries.X^d:=by rw[Units.inv_mul,one_mul]
        _ = ↑u'⁻¹ * (PowerSeries.X^d * ↑u'):=by ring
     rw[hxeq];exact I.mul_mem_left _ hfI
   · intro g hg
     rw[Finset.coe_singleton,mem_span_singleton];by_cases hg0:g=0
     · rw[hg0];exact dvd_zero _
     · obtain ⟨dg,ug,hgu,qfC⟩:=yG K hg0
       have hle:d≤dg:=Nat.find_min' hex ⟨g,hg,hg0,qfC⟩
       exact (pow_dvd_pow PowerSeries.X hle).trans ⟨ug,hgu⟩
lemma v6 :
 IsField (Away (PowerSeries.X:PowerSeries K)) :=
 have hnt:Nontrivial (Away (PowerSeries.X:PowerSeries K)) :=
  ⟨⟨0,1,fun h01=>by
   have hmap:algebraMap (PowerSeries K) (Away (PowerSeries.X:PowerSeries K)) 0 =
    algebraMap (PowerSeries K) (Away (PowerSeries.X:PowerSeries K)) 1:=by
    rw[map_zero,map_one,h01]
   obtain ⟨⟨_,n,rfl⟩,hc⟩:=(eq_iff_exists (powers (PowerSeries.X:PowerSeries K))
    (Away (PowerSeries.X:PowerSeries K))).mp hmap
   rw[mul_zero,mul_one] at hc;exact pow_ne_zero n (PowerSeries.X_ne_zero (R:=K)) hc.symm⟩⟩
 { exists_pair_ne:=@exists_pair_ne _ hnt
   mul_comm:=mul_comm
   mul_inv_cancel:=fun {x} hx=>by
    obtain ⟨f,s,rfl⟩:=exists_mk'_eq (powers (PowerSeries.X:PowerSeries K)) x;obtain ⟨m,hsm⟩:=s.2
    have hf0:f≠0:=fun h=>hx (by rw[h,IsLocalization.mk'_zero])
    obtain ⟨d,u',hfu,_⟩:=yG K hf0
    let sd:powers (PowerSeries.X:PowerSeries K) :=
     ⟨PowerSeries.X^d,d,rfl⟩
    refine ⟨IsLocalization.mk' (Away (PowerSeries.X:PowerSeries K))
     (PowerSeries.X^m*(↑u'⁻¹:PowerSeries K)) sd, ?_⟩
    rw[← mk'_mul,mk'_eq_iff_eq_mul,one_mul];rw[eq_iff_exists (powers (PowerSeries.X:PowerSeries K))]
    refine ⟨1, ?_⟩
    simp only[OneMemClass.coe_one,one_mul,Submonoid.coe_mul,sd];rw[← hsm,hfu]
    calc PowerSeries.X^d*(u':PowerSeries K)*(PowerSeries.X^m * ↑u'⁻¹)
        = PowerSeries.X^m*PowerSeries.X^d*((u':PowerSeries K) * ↑u'⁻¹):=by ring
      _ = PowerSeries.X^m*PowerSeries.X^d:=by rw[Units.mul_inv,mul_one] }
noncomputable def v9:Spec (.of (PowerSeries K)) :=⟨Ideal.span {PowerSeries.X},
  (Ideal.span_singleton_prime PowerSeries.X_ne_zero).mpr PowerSeries.X_prime⟩
lemma wO {Z:Set (Spec (.of (PowerSeries K)))} (hZ:IsClosed Z)
 (qcq:v9 K ∉ Z):Z = ∅:=by
 obtain ⟨s,hs⟩:=(isClosed_iff_zeroLocus_ideal _).mp hZ;rw[Set.eq_empty_iff_forall_notMem];intro p hp
 rw[hs] at hp qcq
 have qct:¬ ((s:Set (PowerSeries K)) ⊆
  (Ideal.span ({PowerSeries.X}:Set (PowerSeries K)):Set (PowerSeries K))) :=
  fun hle=>qcq hle
 obtain ⟨f,hfs,hfX⟩:=Set.not_subset.mp qct
 have hc:constantCoeff f≠0:=fun h0 =>hfX (mem_span_singleton.mpr (PowerSeries.X_dvd_iff.mpr h0))
 have uz:IsUnit f:=isUnit_iff_constantCoeff.mpr (IsUnit.mk0 _ hc)
 exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal (hp hfs) uz)
abbrev xA (n : ℕ):Type:=K[X]⧸Ideal.span ({X^n}:Set K[X])
noncomputable def yg {m n : ℕ} (h:m≤n):xA K n →+* xA K m :=
 Ideal.Quotient.factor (span_singleton_le_span_singleton.mpr (pow_dvd_pow X h))
noncomputable def x9 (n : ℕ):PowerSeries K →+* xA K n where
 toFun f:=Ideal.Quotient.mk _ (∑ i∈range n,C (PowerSeries.coeff (R:=K) i f)*X^i)
 map_one':=by
  cases n with
  | zero =>
    have:Subsingleton (xA K 0) :=Ideal.Quotient.subsingleton_iff.mpr (by simp)
    exact elim _ _
  | succ n =>
    rw[Finset.sum_range_succ'];simp[PowerSeries.coeff_one]
 map_zero':=by simp
 map_add' f g:=by simp only[map_add,add_mul,Finset.sum_add_distrib]
 map_mul' f g:=by
  rw[← map_mul,Ideal.Quotient.eq,mem_span_singleton,X_pow_dvd_iff];intro k hk
  rw[coeff_sub,sub_eq_zero,finsetSum_coeff,Finset.sum_eq_single k]
  · rw[coeff_C_mul,coeff_X_pow,if_pos rfl,mul_one,PowerSeries.coeff_mul]
    symm;rw[mul_sum,finsetSum_coeff];simp only[Finset.sum_mul,finsetSum_coeff]
    calc ∑ i∈range n, ∑ j∈range n,
          (C ((PowerSeries.coeff (R:=K) j) f)*X^j *
            (C ((PowerSeries.coeff (R:=K) i) g)*X^i)).coeff k
        = ∑ p∈range n ×ˢ range n,
            if p.2+p.1=k then (PowerSeries.coeff (R:=K) p.2) f*(PowerSeries.coeff (R:=K) p.1) g
            else 0:=by
          rw[Finset.sum_product]
          refine sum_congr rfl fun i _=>sum_congr rfl fun j _ => ?_
          have wz:C ((PowerSeries.coeff (R:=K) j) f)*X^j *
              (C ((PowerSeries.coeff (R:=K) i) g)*X^i) =
              C ((PowerSeries.coeff (R:=K) j) f*(PowerSeries.coeff (R:=K) i) g)*X^(j+i):=by
            rw[map_mul,pow_add];ring
          rw[wz,coeff_C_mul,coeff_X_pow]
          by_cases h:j+i=k
          · rw[if_pos h.symm,if_pos h,mul_one]
          · rw[if_neg (Ne.symm h),if_neg h,mul_zero]
      _ = ∑ p∈Finset.antidiagonal k,
            (PowerSeries.coeff (R:=K) p.1) f*(PowerSeries.coeff (R:=K) p.2) g:=by
          rw[← Finset.sum_filter]
          refine Finset.sum_bij (fun p _=>(p.2,p.1)) ?_ ?_ ?_ (fun _ _=>rfl)
          · intro ⟨i,j⟩ hp
            simp only[mem_filter,Finset.mem_product,mem_range] at hp
            exact Finset.mem_antidiagonal.mpr hp.2
          · intro ⟨i₁,j₁⟩ _ ⟨i₂,j₂⟩ _ h
            simp only[Prod.mk.injEq] at h
            exact Prod.ext h.2 h.1
          · intro ⟨a,b⟩ hab
            rw[Finset.mem_antidiagonal] at hab
            refine ⟨(b,a), ?_,rfl⟩
            simp only[mem_filter,Finset.mem_product,mem_range]
            omega
  · intro i _ hik
    rw[coeff_C_mul,coeff_X_pow,if_neg hik.symm,mul_zero]
  · intro hkn;exact absurd (mem_range.mpr hk) hkn
lemma vU {m n : ℕ} (h:m≤n) :
 (yg K h).comp (x9 K n)=x9 K m:=by
 ext f
 simp only[RingHom.comp_apply,x9,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,
  yg,Ideal.Quotient.factor_mk,Ideal.Quotient.eq,mem_span_singleton,
  X_pow_dvd_iff]
 intro k hk
 simp only[coeff_sub,finsetSum_coeff,coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero,
  Finset.sum_ite_eq,if_pos (mem_range.mpr (show k < n by omega)),
  if_pos (mem_range.mpr hk),sub_self]
noncomputable def uF {n k : ℕ} (hk:k < n):xA K n →+ K :=
 ((Ideal.span ({X^n}:Set K[X])).restrictScalars K).liftQ (Polynomial.lcoeff K k)
  (fun p hp=>by
   change p.coeff k=0;have hp1:p∈Ideal.span ({X^n}:Set K[X]):=hp
   rw[mem_span_singleton,X_pow_dvd_iff] at hp1;exact hp1 k hk) |>.toAddMonoidHom
lemma zd {n k : ℕ} (hk:k < n) (p:K[X]) :
 uF K hk (Ideal.Quotient.mk _ p)=p.coeff k:=rfl
lemma zY {m n k : ℕ} (hk:k < m) (hmn:m≤n) (x:xA K n) :
 uF K hk (yg K hmn x)=uF K (lt_of_lt_of_le hk hmn) x:=by
 obtain ⟨p,rfl⟩:=mk_surjective x;rw[yg,Ideal.Quotient.factor_mk,zd,zd]
lemma uD {A:Type*} [CommRing A] (φ:∀ n : ℕ,A →+* xA K (n+1))
 (u1:∀ n : ℕ,(yg K (Nat.succ_le_succ (Nat.le_succ n))).comp (φ (n+1)) = φ n)
 {m r : ℕ} (h:m≤r) (a:A) :
 yg K (Nat.succ_le_succ h) (φ r a) = φ m a:=by
 induction h with
 | refl =>
   obtain ⟨p,hp⟩:=mk_surjective (φ m a);rw[← hp,yg,Ideal.Quotient.factor_mk]
 | @step s hms ih =>
   have hc:=RingHom.congr_fun (u1 s) a;rw[RingHom.comp_apply] at hc;rw[← ih,← hc]
   obtain ⟨p,hp⟩:=mk_surjective (φ (s+1) a)
   rw[← hp,yg,yg,yg,Ideal.Quotient.factor_mk,Ideal.Quotient.factor_mk,Ideal.Quotient.factor_mk]
noncomputable def zJ {A:Type*} [CommRing A] (φ:∀ n : ℕ,A →+* xA K (n+1))
 (u1:∀ n : ℕ,(yg K (Nat.succ_le_succ (Nat.le_succ n))).comp (φ (n+1)) = φ n) :
 A →+* PowerSeries K where
 toFun a:=PowerSeries.mk fun k=>uF K (Nat.lt_succ_self k) (φ k a)
 map_one':=PowerSeries.ext fun k=>by
  rw[coeff_mk,map_one,PowerSeries.coeff_one]
  exact (zd K (Nat.lt_succ_self k) 1).trans Polynomial.coeff_one
 map_zero':=PowerSeries.ext fun k=>by
  rw[coeff_mk,map_zero,map_zero,map_zero]
 map_add' a b:=PowerSeries.ext fun k=>by
  rw[coeff_mk,map_add,map_add,map_add,coeff_mk,coeff_mk]
 map_mul' a b:=PowerSeries.ext fun k=>by
  rw[coeff_mk,PowerSeries.coeff_mul,map_mul];obtain ⟨pa,hpa⟩:=mk_surjective (φ k a)
  obtain ⟨pb,hpb⟩:=mk_surjective (φ k b);rw[← hpa,← hpb,← map_mul,zd,coeff_mul]
  refine sum_congr rfl fun ij hij => ?_
  rw[Finset.mem_antidiagonal] at hij
  rw[coeff_mk,coeff_mk,
   ← uD K φ u1 (show ij.1≤k by omega) a,
   ← uD K φ u1 (show ij.2≤k by omega) b,
   zY,zY,← hpa,← hpb,zd,zd]
lemma uq {A:Type*} [CommRing A] (φ:∀ n : ℕ,A →+* xA K (n+1))
 (u1:∀ n : ℕ,(yg K (Nat.succ_le_succ (Nat.le_succ n))).comp (φ (n+1)) = φ n)
 (n : ℕ) :
 (x9 K (n+1)).comp (zJ K φ u1) = φ n:=by
 ext a;rw[RingHom.comp_apply];obtain ⟨p,hp⟩:=mk_surjective (φ n a);rw[← hp]
 change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ p
 rw[Ideal.Quotient.eq,mem_span_singleton,X_pow_dvd_iff];intro k hk
 simp only[coeff_sub,finsetSum_coeff,coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero,
  Finset.sum_ite_eq,if_pos (mem_range.mpr hk)]
 have hc:(PowerSeries.coeff (R:=K) k) (zJ K φ u1 a)=p.coeff k:=by
  rw[show zJ K φ u1 a=PowerSeries.mk (fun j=>uF K (Nat.lt_succ_self j) (φ j a)) from rfl,coeff_mk]
  rw[← uD K φ u1 (Nat.lt_succ_iff.mp hk) a,zY, ← hp,zd]
 rw[hc,sub_self]
lemma y2 (n : ℕ):Nontrivial (xA K (n+1)) :=
 Ideal.Quotient.nontrivial_iff.mpr fun h=>by
  rw[Ideal.span_singleton_eq_top] at h;have hd:=Polynomial.natDegree_eq_zero_of_isUnit h
  rw[natDegree_X_pow] at hd;omega
lemma ut (n : ℕ):Subsingleton (Spec (.of (xA K (n+1)))):=by
 refine ⟨fun p q=>PrimeSpectrum.ext ?_⟩
 have yz:∀ r:PrimeSpectrum (xA K (n+1)),
  Ideal.comap (Ideal.Quotient.mk (Ideal.span ({X^(n+1)}:Set K[X]))) r.asIdeal =
   Ideal.span ({X}:Set K[X]):=by
  intro r;have qbQ:(Ideal.comap (Ideal.Quotient.mk _) r.asIdeal).IsPrime:=r.isPrime.comap _
  have hx:(X:K[X])∈Ideal.comap (Ideal.Quotient.mk _) r.asIdeal:=by
   refine qbQ.mem_of_pow_mem (n+1) ?_
   have hz:(Ideal.Quotient.mk (Ideal.span ({X^(n+1)}:Set K[X]))) (X^(n+1))=0 :=
    eq_zero_iff_mem.mpr (subset_span rfl)
   change (Ideal.Quotient.mk (Ideal.span ({X^(n+1)}:Set K[X]))) (X^(n+1))∈r.asIdeal
   rw[hz];exact r.asIdeal.zero_mem
  have hmax:(Ideal.span ({X}:Set K[X])).IsMaximal :=
   PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
  exact (hmax.eq_of_le qbQ.ne_top (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))).symm
 have hsurj:=mk_surjective (I:=Ideal.span ({X^(n+1)}:Set K[X]));ext x;obtain ⟨P,rfl⟩:=hsurj x
 change P∈Ideal.comap _ p.asIdeal↔P∈Ideal.comap _ q.asIdeal;rw[yz p,yz q]
end DVR
section Lifting
variable {K:Type} [Field K]
lemma zG {R:Type} [CommRing R] {W:Scheme.{0}} (g:W⟶Spec (.of R)) (U:W.Opens) (hU:IsAffineOpen U) :
 hU.fromSpec≫g =
  Spec.map ((ΓSpecIso (.of R)).inv≫g.appLE ⊤ U (fun _ _=>trivial)):=by
 have h1:g=W.toSpecΓ ≫ Spec.map ((ΓSpecIso (.of R)).inv≫g.appTop):=by
  rw[Spec.map_comp,← assoc,← toSpecΓ_naturality];rw[assoc]
  have qdZ:(Spec (.of R)).toSpecΓ ≫ Spec.map (ΓSpecIso (.of R)).inv = 𝟙 _:=by
   rw[← Scheme.isoSpec_Spec_inv];exact (Spec (.of R)).isoSpec.hom_inv_id
  rw[qdZ,comp_id]
 conv_lhs=>rw[h1]
 rw[← assoc,IsAffineOpen.fromSpec_toSpecΓ,← Spec.map_comp,assoc];rfl
lemma uB {n : ℕ} {W:Scheme.{0}} (f:Spec (.of (xA K (n+1)))⟶W) (U:W.Opens) (hU:IsAffineOpen U)
 (zh:∀ x,f.base x∈U) :
 ∃ φ : Γ(W,U)⟶CommRingCat.of (xA K (n+1)),
  Spec.map φ ≫ hU.fromSpec=f:=by
 let fU:Spec (.of (xA K (n+1)))⟶U.toScheme :=
  IsOpenImmersion.lift U.ι f (by rintro _ ⟨x,rfl⟩;rw[Scheme.Opens.range_ι];exact zh x)
 obtain ⟨φ,hφ⟩:=Spec.map_surjective (fU≫hU.isoSpec.hom);refine ⟨φ, ?_⟩
 rw[hφ,IsAffineOpen.fromSpec,assoc,hom_inv_id_assoc];exact IsOpenImmersion.lift_fac U.ι f _
lemma w4 [IsAlgClosed K] (n : ℕ) {B:Type} [CommRing B] [Nontrivial B]
 (α:xA K (n+1) →+* B) (hα : α.Etale) :
 ∃ ψ:B →+* xA K (n+1), ψ.comp α = RingHom.id _:=by
 let R:=xA K (n+1);let mkR:K[X] →+* R:=Ideal.Quotient.mk (Ideal.span ({X^(n+1)}:Set K[X]))
 have qcN:mkR (X^(n+1))=0 :=eq_zero_iff_mem.mpr (subset_span rfl)
 obtain ⟨𝔪,h𝔪_max⟩:=Ideal.exists_maximal B;let _:Ideal.IsMaximal 𝔪:=h𝔪_max
 let _:Field (B ⧸ 𝔪):=Ideal.Quotient.field 𝔪;let qB:B →+* B ⧸ 𝔪:=Ideal.Quotient.mk 𝔪
 let qaP:K →+* R:=mkR.comp Polynomial.C;let _:Algebra R B := α.toAlgebra
 have _:Algebra.Etale R B:=hα;let _:Algebra K (B ⧸ 𝔪):=((qB.comp α).comp qaP).toAlgebra
 have hx0:qB (α (mkR X))=0 :=
  eq_zero_of_pow_eq_zero (n:=n+1) (by rw[← map_pow,← map_pow,← map_pow,qcN,map_zero,map_zero])
 have qeP:Algebra.FiniteType K (B ⧸ 𝔪):=by
  classical
  obtain ⟨S,hS⟩:=(inferInstance:Algebra.FiniteType R B).out
  refine ⟨⟨S.image qB,eq_top_iff.mpr fun y _ => ?_⟩⟩
  obtain ⟨b,rfl⟩:=mk_surjective y;have hb:b∈Algebra.adjoin R (S:Set B):=hS.symm▸trivial
  refine Algebra.adjoin_induction
   (fun s hs=>Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem qB hs)))
   (fun r => ?_)
   (fun _ _ _ _ ha hb=>by rw[map_add];exact Subalgebra.add_mem _ ha hb)
   (fun _ _ _ _ ha hb=>by rw[map_mul];exact Subalgebra.mul_mem _ ha hb) hb
  obtain ⟨P,rfl⟩:=mk_surjective r
  refine Polynomial.induction_on' P
   (fun _ _ ha hb=>by
    change qB (α (mkR _ + mkR _)) ∈ _;rw[map_add,map_add];exact Subalgebra.add_mem _ ha hb)
   fun d c => ?_
  rw[← C_mul_X_pow_eq_monomial]
  cases d with
  | zero=>rw[pow_zero,mul_one];exact Subalgebra.algebraMap_mem _ c
  | succ d =>
    change qB (α (qaP c*(mkR X)^(d+1))) ∈ _
    rw[map_mul,map_mul,map_pow,map_pow,hx0,zero_pow (Nat.succ_ne_zero d),mul_zero]
    exact Subalgebra.zero_mem _
 have qeK:Bijective (algebraMap K (B ⧸ 𝔪)):=by
  refine ⟨RingHom.injective _, ?_⟩
  obtain ⟨T,hT⟩:=qeP.out;let evT:MvPolynomial T K →ₐ[K] B ⧸ 𝔪:=aeval (fun t:T=>(t:B ⧸ 𝔪))
  have qeY:Function.Surjective evT:=fun y=>by
   have hy:y∈(Algebra.adjoin K (T:Set (B ⧸ 𝔪)):Set (B ⧸ 𝔪)):=hT.symm▸trivial
   change y∈(evT.range:Set (B ⧸ 𝔪))
   have wU:evT.range=Algebra.adjoin K (T:Set (B ⧸ 𝔪)) :=
    (Algebra.adjoin_range_eq_range_aeval K (fun t:T=>(t:B ⧸ 𝔪))).symm.trans
     (congrArg (Algebra.adjoin K) (Subtype.range_coe (s:=(T:Set (B ⧸ 𝔪)))))
   rwa[wU]
  have qeD:(ker evT.toRingHom).IsMaximal :=Ideal.Quotient.maximal_of_isField _
    (MulEquiv.isField (Field.toIsField _) (RingHom.quotientKerEquivOfSurjective qeY).toMulEquiv)
  obtain ⟨pt,hpt⟩:=MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal (k:=K) (K:=K) (σ:=T) qeD
  intro y;obtain ⟨P,rfl⟩:=qeY y;refine ⟨MvPolynomial.eval pt P, ?_⟩
  have zh:P - MvPolynomial.C (MvPolynomial.eval pt P)∈ker evT.toRingHom:=by
   rw[hpt,MvPolynomial.mem_vanishingIdeal_singleton_iff,map_sub,MvPolynomial.aeval_C,
    Algebra.algebraMap_self,RingHom.id_apply,sub_eq_zero];rfl
  have hz:evT (P - MvPolynomial.C (MvPolynomial.eval pt P))=0:=zh
  rw[map_sub,MvPolynomial.aeval_C,sub_eq_zero] at hz;exact hz.symm
 obtain ⟨ψK,hψK⟩:∃ ψK:B →+* K, ∀ c:K, ψK (α (qaP c))=c ∧ ψK (α (mkR X))=0:=by
  let eK:K ≃+* B ⧸ 𝔪:=RingEquiv.ofBijective (algebraMap K (B ⧸ 𝔪)) qeK
  refine ⟨eK.symm.toRingHom.comp qB,fun c=>⟨eK.symm_apply_apply c, ?_⟩⟩
  show eK.symm (qB (α (mkR X)))=0
  rw[hx0,map_zero]
 let I:Ideal R:=Ideal.span {mkR X}
 have qdB:IsNilpotent I:=⟨n+1,by
  rw[Submodule.zero_eq_bot,span_singleton_pow,← map_pow,qcN,Ideal.span_singleton_zero]⟩
 let qI:R →+* R⧸I:=Ideal.Quotient.mk I;have hqIX:qI (mkR X)=0:=eq_zero_iff_mem.mpr (subset_span rfl)
 let f₀hom:B →+* R⧸I:=(qI.comp qaP).comp ψK
 have hf₀_comm:∀ r:R,f₀hom (α r)=qI r:=by
  have hC:f₀hom.comp (α.comp (mkR.comp C))=(qI.comp mkR).comp C :=
   RingHom.ext fun c=>congrArg (fun z=>qI (qaP z)) (hψK c).1
  have hX:(f₀hom.comp (α.comp mkR)) X=(qI.comp mkR) X:=by
   show qI (qaP (ψK (α (mkR X))))=qI (mkR X)
   rw[(hψK 0).2,map_zero,map_zero,hqIX]
  have heq:f₀hom.comp (α.comp mkR)=qI.comp mkR:=Polynomial.ringHom_ext' hC hX;intro r
  obtain ⟨P,rfl⟩:=mk_surjective r;exact DFunLike.congr_fun heq P
 let f₀:B →ₐ[R] R⧸I:={ f₀hom with commutes':=hf₀_comm }
 obtain ⟨ψ,_⟩:=Algebra.FormallySmooth.exists_lift I qdB f₀
 exact ⟨ψ.toRingHom,RingHom.ext ψ.commutes⟩
lemma u6 [IsAlgClosed K] (n : ℕ) {W:Scheme.{0}}
 (g:W⟶Spec (.of (xA K (n+1)))) [Etale g] [Surjective g] :
 ∃ s:Spec (.of (xA K (n+1)))⟶W,s≫g = 𝟙 _:=by
 let R:=xA K (n+1)
 have:Nontrivial R:=y2 K n
 obtain ⟨x₀⟩:Nonempty (Spec (.of R)):=inferInstance;obtain ⟨w₀,_⟩:=g.surjective x₀
 obtain ⟨U,hU,hwU,_⟩:=exists_isAffineOpen_mem_and_subset (x:=w₀) (U := ⊤) trivial
 have hne:Nonempty (Spec Γ(W,U)):=⟨hU.isoSpec.hom.base ⟨w₀,hwU⟩⟩
 have:Nontrivial Γ(W,U):=(PrimeSpectrum.nonempty_iff_nontrivial (R := Γ(W,U))).mp hne
 let αhom:CommRingCat.of R ⟶ Γ(W,U) :=
  (ΓSpecIso (.of R)).inv≫g.appLE ⊤ U (fun _ _=>trivial)
 have hα_et : αhom.hom.Etale :=(RingHom.Etale.respectsIso.cancel_left_isIso
   (ΓSpecIso (.of R)).inv (g.appLE ⊤ U (fun _ _=>trivial))).mpr
   (Etale.etale_appLE g (isAffineOpen_top _) hU (fun _ _=>trivial))
 obtain ⟨ψ,hψ⟩:=w4 n αhom.hom hα_et;refine ⟨Spec.map (ofHom ψ)≫hU.fromSpec, ?_⟩
 rw[assoc,zG g U hU,← Spec.map_comp,← Spec.map_id];congr 1;apply hom_ext;exact hψ
lemma qk (n : ℕ) {W:Scheme.{0}} (g:W⟶Spec (.of (xA K (n+2)))) [Smooth g]
 (wn:Spec (.of (xA K (n+1)))⟶W)
 (hwn:wn≫g=Spec.map (ofHom (yg K (Nat.succ_le_succ (Nat.le_succ n))))) :
 ∃ wn1:Spec (.of (xA K (n+2)))⟶W,wn1≫g = 𝟙 _ ∧
  Spec.map (ofHom (yg K (Nat.succ_le_succ (Nat.le_succ n))))≫wn1=wn:=by
 let R1:=xA K (n+2);let R0:=xA K (n+1);let π:R1 →+* R0:=yg K (Nat.succ_le_succ (Nat.le_succ n))
 have:Subsingleton (Spec (.of R0)):=ut K n
 have:Nontrivial R0:=y2 K n
 obtain ⟨x₀⟩:Nonempty (Spec (.of R0)):=inferInstance
 obtain ⟨U,hU,hwU,_⟩:=exists_isAffineOpen_mem_and_subset (x:=wn.base x₀) (U := ⊤) trivial
 obtain ⟨φ₀,hφ₀⟩:=uB wn U hU (fun x=>elim x x₀ ▸ hwU);let B:Type := Γ(W,U)
 let αhom:CommRingCat.of R1 ⟶ Γ(W,U) :=
  (ΓSpecIso (.of R1)).inv≫g.appLE ⊤ U (fun _ _=>trivial)
 have hα_sm : αhom.hom.Smooth :=(RingHom.Smooth.respectsIso.cancel_left_isIso
   (ΓSpecIso (.of R1)).inv (g.appLE ⊤ U (fun _ _=>trivial))).mpr
   (Smooth.smooth_appLE g (isAffineOpen_top _) hU (fun _ _=>trivial))
 let _:Algebra R1 B := αhom.hom.toAlgebra
 have:Algebra.Smooth R1 B:=hα_sm
 let _:Algebra R1 R0 := π.toAlgebra
 have hπ_surj:Function.Surjective (ofId R1 R0):=Ideal.Quotient.factor_surjective
   (span_singleton_le_span_singleton.mpr (pow_dvd_pow X (Nat.succ_le_succ (Nat.le_succ n))))
 have qfg:IsNilpotent (ker (ofId R1 R0).toRingHom):=⟨2,by
  rw[Submodule.zero_eq_bot,eq_bot_iff]
  have hle:ker π ≤ Ideal.span {Ideal.Quotient.mk _ (X^(n+1))}:=by
   intro r hr;obtain ⟨P,rfl⟩:=mk_surjective r;change Ideal.Quotient.mk _ P=0 at hr
   rw[eq_zero_iff_mem,mem_span_singleton] at hr;obtain ⟨Q,rfl⟩:=hr
   exact mem_span_singleton.mpr ⟨Ideal.Quotient.mk _ Q,map_mul _ _ _⟩
  refine (Ideal.pow_right_mono hle 2).trans ?_
  rw[span_singleton_pow,← map_pow,← pow_mul,
   (eq_zero_iff_mem.mpr (mem_span_singleton.mpr (pow_dvd_pow X (show n+2≤(n+1)*2 by omega))) :
    (Ideal.Quotient.mk (Ideal.span ({X^(n+2)}:Set K[X]))) (X^((n+1)*2))=0),
   Ideal.span_singleton_zero]⟩
 have qaJ : φ₀.hom.comp αhom.hom = π:=by
  have wG:Spec.map (αhom ≫ φ₀)=Spec.map (ofHom π):=by
   rw[Spec.map_comp,← zG g U hU,← assoc,hφ₀,hwn]
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective wG)
 let f₀:B →ₐ[R1] R0:={ toRingHom := φ₀.hom,commutes':=RingHom.congr_fun qaJ }
 let ψ:B →ₐ[R1] R1 :=
  Algebra.FormallySmooth.liftOfSurjective f₀ (ofId R1 R0) hπ_surj qfg
 have hψ:(ofId R1 R0).comp ψ = f₀ :=
  Algebra.FormallySmooth.comp_liftOfSurjective f₀ (ofId R1 R0) hπ_surj qfg
 refine ⟨Spec.map (ofHom ψ.toRingHom)≫hU.fromSpec, ?_, ?_⟩
 · rw[assoc,zG g U hU,← Spec.map_comp,← Spec.map_id]
   congr 1;apply hom_ext;exact RingHom.ext ψ.commutes
 · rw[← assoc,← Spec.map_comp,← hφ₀]
   congr 2;apply hom_ext;exact RingHom.ext (AlgHom.congr_fun hψ)
end Lifting
end A2
open A2
open AlgebraicGeometry CategoryTheory Limits Opposite TensorProduct
namespace A3
def vT {B:Type*} [CommRing B] (b:B):Ideal B where
 carrier:={a:B | a*b=0}
 add_mem' ha hb:=by show (_ + _)*b=0;rw[add_mul,ha,hb,add_zero]
 zero_mem':=zero_mul b
 smul_mem' r a ha:=by show (r*a)*b=0;rw[mul_assoc,ha,mul_zero]
lemma vw {B C:Type*} [CommRing B] [CommRing C] (φ:B →+* C) (hφ : φ.Flat) (b:B) :
 Ideal.map φ (vT b)=vT (φ b):=by
 let _:Algebra B C := φ.toAlgebra;have _:Module.Flat B C:=hφ;apply le_antisymm
 · rw[Ideal.map_le_iff_le_comap]
   intro a (ha:a*b=0)
   show φ a * φ b=0
   rw[← map_mul,ha,map_zero]
 · intro y (hy:y * φ b=0)
   let qb4:B →ₗ[B] B:=LinearMap.mulRight B b;have qaT:LinearMap.ker qb4=vT b:=rfl
   have qda:Function.Exact (vT b).subtype qb4 :=LinearMap.exact_subtype_ker_map qb4
   have qdH:=Module.Flat.lTensor_exact C qda
   have qcK:y ⊗ₜ[B] (1:B) ∈
    LinearMap.ker (qb4.lTensor C):=by
    rw[LinearMap.mem_ker,LinearMap.lTensor_tmul];change y ⊗ₜ[B] (1*b)=0;rw[one_mul]
    have:y ⊗ₜ[B] b=(y * φ b) ⊗ₜ[B] (1:B) :=
     calc y ⊗ₜ[B] b=y ⊗ₜ[B] (b • (1:B)):=by rw[smul_eq_mul,mul_one]
       _ = (b • y) ⊗ₜ[B] (1:B):=(smul_tmul b y (1:B)).symm
       _ = (y * φ b) ⊗ₜ[B] (1:B):=by change (φ b*y) ⊗ₜ[B] (1:B) = _;rw[mul_comm]
    rw[this,hy,zero_tmul]
   rw[qdH.linearMap_ker_eq] at qcK;obtain ⟨z,hz⟩:=qcK
   let mC:C ⊗[B] B →ₗ[B] C :=
    TensorProduct.lift
     { toFun:=fun c =>
        { toFun:=fun a=>c * φ a
          map_add':=fun a₁ a₂=>by rw[map_add,mul_add]
          map_smul':=fun r a=>by
           show c * φ (r*a)=r • (c * φ a)
           change c * φ (r*a) = φ r*(c * φ a);rw[map_mul];ring }
       map_add':=fun c₁ c₂=>LinearMap.ext fun a=>add_mul c₁ c₂ (φ a)
       map_smul':=fun r c=>LinearMap.ext fun a=>by
        show (r • c) * φ a=r • (c * φ a)
        change (φ r*c) * φ a = φ r*(c * φ a);ring }
   have hmz:mC ((vT b).subtype.lTensor C z)=y:=by
    rw[hz];show y * φ 1=y;rw[map_one,mul_one]
   rw[← hmz]
   refine TensorProduct.induction_on z (by simp) (fun c a => ?_)
    (fun u v hu hv=>by rw[map_add,map_add];exact Ideal.add_mem _ hu hv)
   exact Ideal.mul_mem_left _ c (mem_map_of_mem φ a.2)
lemma qj {A D:Type*} [CommRing A] [CommRing D] [Algebra A D] [Module.FaithfullyFlat A D] (K:Ideal D)
 (hcoc:Ideal.map (Algebra.TensorProduct.includeLeftRingHom (R:=A) (A:=D) (B:=D)) K =
  Ideal.map (Algebra.TensorProduct.includeRight (R:=A) (A:=D) (B:=D)).toRingHom K) :
 Ideal.map (algebraMap A D) (Ideal.comap (algebraMap A D) K)=K:=by
 let I:Ideal A:=Ideal.comap (algebraMap A D) K;apply le_antisymm Ideal.map_comap_le;intro k hk
 let qbu:A →ₗ[A] D⧸K :=
  (Submodule.mkQ (K.restrictScalars A)).comp (Algebra.linearMap A D)
 have hex:Function.Exact I.subtype qbu:=fun a =>
  ⟨fun h=>⟨⟨a,(eq_zero_iff_mem (I:=K)).mp h⟩,rfl⟩,
   fun ⟨x,hx⟩=>hx▸(eq_zero_iff_mem (I:=K)).mpr x.2⟩
 have qdH:=Module.Flat.lTensor_exact D hex
 have qbd:k ⊗ₜ[A] (1:A)∈LinearMap.ker (qbu.lTensor D):=by
  rw[LinearMap.mem_ker,LinearMap.lTensor_tmul]
  change k ⊗ₜ[A] (Ideal.Quotient.mk K (algebraMap A D 1))=0;rw[map_one]
  let qR:D ⊗[A] D →ₗ[A] D ⊗[A] (D⧸K):=(Submodule.mkQ (K.restrictScalars A)).lTensor D
  have qaU:∀ z∈Ideal.map
   (Algebra.TensorProduct.includeRight (R:=A) (A:=D) (B:=D)).toRingHom K,
   qR z=0:=by
   intro z hz
   refine Submodule.span_induction ?_ (map_zero qR)
    (fun _ _ _ _ hu hv=>by rw[map_add,hu,hv,add_zero])
    (fun t u _ hu => ?_) hz
   · rintro _ ⟨x,hx,rfl⟩
     show (1:D) ⊗ₜ[A] (Ideal.Quotient.mk K x)=0
     rw[eq_zero_iff_mem.mpr hx,tmul_zero]
   · refine TensorProduct.induction_on t (by rw[zero_smul,map_zero]) (fun d₁ d₂ => ?_)
      (fun t₁ t₂ h₁ h₂=>by rw[add_smul,map_add,h₁,h₂,add_zero])
     have qfE:∀ w:D ⊗[A] D,qR ((d₁ ⊗ₜ[A] d₂)*w) = (LinearMap.rTensor (D⧸K) (LinearMap.mul A D d₁))
        ((LinearMap.lTensor D
         { toFun:=fun q:D⧸K=>Ideal.Quotient.mk K d₂ * q
           map_add':=mul_add _
           map_smul':=fun r q=>by
            obtain ⟨x,rfl⟩:=mk_surjective q
            show Ideal.Quotient.mk K d₂ * Ideal.Quotient.mk K (r • x) =
             r • (Ideal.Quotient.mk K d₂ * Ideal.Quotient.mk K x)
            rw[← map_mul,Algebra.smul_def,← map_mul]
            show Ideal.Quotient.mk K (d₂ * (algebraMap A D r*x)) =
             Ideal.Quotient.mk K (r • (d₂ * x))
            rw[Algebra.smul_def];congr 1;ring }) (qR w)):=by
      intro w
      refine TensorProduct.induction_on w (by rw[mul_zero,map_zero,map_zero,map_zero])
       (fun x₁ x₂=>by
        rw[Algebra.TensorProduct.tmul_mul_tmul]
        exact congrArg (fun q=>(d₁ * x₁) ⊗ₜ[A] q) (map_mul (Ideal.Quotient.mk K) d₂ x₂))
       (fun _ _ h₁ h₂=>by rw[mul_add,map_add,map_add,map_add,map_add,h₁,h₂])
     change qR ((d₁ ⊗ₜ[A] d₂)*u)=0;rw[qfE u,hu,map_zero,map_zero]
  have qfl:(k ⊗ₜ[A] (1:D))∈Ideal.map
   (Algebra.TensorProduct.includeLeftRingHom (R:=A) (A:=D) (B:=D)) K :=
   mem_map_of_mem _ hk
  rw[hcoc] at qfl;exact qaU (k ⊗ₜ[A] (1:D)) qfl
 rw[qdH.linearMap_ker_eq] at qbd;obtain ⟨z,hz⟩:=qbd
 let mD:D ⊗[A] A →ₗ[A] D:=(TensorProduct.rid A D).toLinearMap
 have hmz:mD (I.subtype.lTensor D z)=k:=by rw[hz];exact one_smul A k
 rw[← hmz]
 refine TensorProduct.induction_on z (by simp) (fun d a => ?_)
  (fun _ _ hu hv=>by rw[map_add,map_add];exact Ideal.add_mem _ hu hv)
 show a.1 • d∈Ideal.map (algebraMap A D) I
 rw[Algebra.smul_def];exact Ideal.mul_mem_right d _ (mem_map_of_mem _ a.2)
lemma z5 {C D:Type*} [CommRing C] [CommRing D] (φ:C →+* D) (hφ : φ.Etale) :
 ringKrullDim D≤ringKrullDim C:=by
 let _:Algebra C D := φ.toAlgebra;have _:Algebra.Etale C D:=hφ
 have _:Algebra.Unramified C D:=inferInstance;have _:Algebra.QuasiFinite C D:=inferInstance
 refine Order.krullDim_le_of_strictMono (fun p:PrimeSpectrum D =>
  (⟨Ideal.comap φ p.asIdeal,p.isPrime.comap φ⟩:PrimeSpectrum C)) fun p q hpq => ?_
 have hle:Ideal.comap φ p.asIdeal≤Ideal.comap φ q.asIdeal:=Ideal.comap_mono hpq.le
 refine lt_of_le_of_ne hle fun heq=>hpq.ne ?_
 have hcom:Ideal.comap (algebraMap C D) p.asIdeal=Ideal.comap (algebraMap C D) q.asIdeal :=
  congrArg PrimeSpectrum.asIdeal heq
 exact PrimeSpectrum.ext (Algebra.QuasiFinite.eq_of_le_of_under_eq p.asIdeal q.asIdeal hpq.le hcom)
lemma um (F:Type*) [Field F] (C:Type*) [CommRing C] [Algebra F C] [Algebra.FiniteType F C] :
 ringKrullDim C < ⊤:=by
 classical
 obtain ⟨s,hs⟩ := ‹Algebra.FiniteType F C›.out
 let ev:MvPolynomial s F →ₐ[F] C:=aeval (fun x:s=>(x:C))
 have hev:Function.Surjective ev:=fun c=>by
  have hc:c∈(Algebra.adjoin F (s:Set C):Set C):=hs.symm▸trivial
  have hr:ev.range=Algebra.adjoin F (s:Set C) :=
   (Algebra.adjoin_range_eq_range_aeval F (fun x:s=>(x:C))).symm.trans
    (congrArg (Algebra.adjoin F) (Subtype.range_coe (s:=(s:Set C))))
  rw[← hr] at hc;exact hc
 have hle:ringKrullDim C≤ringKrullDim (MvPolynomial s F) :=
  ringKrullDim_le_of_surjective ev.toRingHom hev
 refine lt_of_le_of_lt hle ?_
 rw[MvPolynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field,zero_add]
 exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _)
lemma yC {X:Type*} [TopologicalSpace X] {ι:Type*}
 (U : ι → TopologicalSpace.Opens X) (w1:∀ x:X, ∃ i,x∈U i)
 (d:WithBot ℕ∞) (hd:∀ i,topologicalKrullDim (U i)≤d) :
 topologicalKrullDim X≤d:=by
 unfold topologicalKrullDim
 by_cases kj:IsEmpty X
 · have:IsEmpty (IrreducibleCloseds X) :=
    ⟨fun Z=>let ⟨x,_⟩:=Z.isIrreducible.nonempty;kj.false x⟩
   rw[Order.krullDim_eq_bot];exact bot_le
 · rw[not_isEmpty_iff] at kj
   have:Nonempty (IrreducibleCloseds X) :=
    let ⟨x⟩:=kj;⟨⟨closure {x},isIrreducible_singleton.closure,isClosed_closure⟩⟩
   rw[Order.krullDim_eq_iSup_length]
   cases d with
   | bot =>
     obtain ⟨x⟩:=kj;obtain ⟨i,hxi⟩:=w1 x
     have hne:Nonempty (IrreducibleCloseds (U i)) :=
      ⟨⟨closure {⟨x,hxi⟩},isIrreducible_singleton.closure,isClosed_closure⟩⟩
     exact absurd (le_bot_iff.mp (hd i))
      (Order.krullDim_eq_bot_iff.not.mpr (not_isEmpty_iff.mpr hne))
   | coe d₀ =>
   rw[WithBot.coe_le_coe];refine iSup_le fun (l:LTSeries (IrreducibleCloseds X)) => ?_
   obtain ⟨x,hx⟩:=(l 0).isIrreducible.nonempty;obtain ⟨i,hxi⟩:=w1 x
   let wf:{Z:IrreducibleCloseds X // x∈Z.carrier} →
    IrreducibleCloseds (U i):=fun ⟨Z,hxZ⟩ =>
    ⟨(Subtype.val:U i→X) ⁻¹' Z.carrier,
     ⟨⟨⟨x,hxi⟩,hxZ⟩,fun u v hu hv h1 h2=>by
      obtain ⟨U',hU',rfl⟩:=isOpen_induced_iff.mp hu;obtain ⟨V',hV',rfl⟩:=isOpen_induced_iff.mp hv
      have ha:(Z.carrier ∩ ((U i:Set X) ∩ U')).Nonempty :=
       let ⟨⟨y,hyU⟩,hyZ,hyU'⟩:=h1;⟨y,hyZ,hyU,hyU'⟩
      have hb:(Z.carrier ∩ ((U i:Set X) ∩ V')).Nonempty :=
       let ⟨⟨y,hyU⟩,hyZ,hyV'⟩:=h2;⟨y,hyZ,hyU,hyV'⟩
      obtain ⟨y,hyZ,⟨hyU,hyU'⟩,_,hyV'⟩:=Z.isIrreducible.isPreirreducible
       ((U i:Set X) ∩ U') ((U i:Set X) ∩ V')
       ((U i).isOpen.inter hU') ((U i).isOpen.inter hV') ha hb
      exact ⟨⟨y,hyU⟩,hyZ,⟨hyU',hyV'⟩⟩⟩,
     Z.isClosed.preimage continuous_subtype_val⟩
   let l':LTSeries (IrreducibleCloseds (U i)) :=
    { length:=l.length
      toFun:=fun k=>wf ⟨l k,(l.monotone (Fin.zero_le k)) hx⟩
      step:=fun k=>by
       have hlt:l k.castSucc < l k.succ:=l.step k
       have hle':wf ⟨l k.castSucc,(l.monotone (Fin.zero_le k.castSucc)) hx⟩ ≤
        wf ⟨l k.succ,(l.monotone (Fin.zero_le k.succ)) hx⟩ :=
        fun y hy=>hlt.le hy
       refine lt_of_le_of_ne hle' fun heq=>hlt.ne ?_
       apply SetLike.ext';refine le_antisymm hlt.le fun z hz => ?_
       by_contra hzn
       have h1:((l k.succ).carrier ∩ (U i:Set X)).Nonempty :=
        ⟨x,(l.monotone (Fin.zero_le k.succ)) hx,hxi⟩
       have h2:((l k.succ).carrier ∩ (l k.castSucc).carrierᶜ).Nonempty:=⟨z,hz,hzn⟩
       obtain ⟨w,hw1,hwU,hwn⟩:=(l k.succ).isIrreducible.isPreirreducible
        (U i:Set X) (l k.castSucc).carrierᶜ (U i).isOpen
        (l k.castSucc).isClosed.isOpen_compl h1 h2
       have qeC:(⟨w,hwU⟩:U i) ∈
        (wf ⟨l k.succ,(l.monotone (Fin.zero_le k.succ)) hx⟩).carrier:=hw1
       rw[← heq] at qeC;exact hwn qeC }
   have:Nonempty (IrreducibleCloseds (U i)):=⟨l' 0⟩
   have hdi:topologicalKrullDim (U i)≤(d₀:WithBot ℕ∞):=hd i
   rw[topologicalKrullDim,Order.krullDim_eq_iSup_length,WithBot.coe_le_coe] at hdi
   exact le_trans (le_iSup (fun s:LTSeries (IrreducibleCloseds (U i)) =>(s.length : ℕ∞)) l') hdi
lemma uf {A B:Type*} [CommRing A] [CommRing B]
 (φ:A →+* B) (hfl:RingHom.Flat φ) (hsurj:Function.Surjective (PrimeSpectrum.comap φ)) :
 ringKrullDim A≤ringKrullDim B:=by
 let _:Algebra A B := φ.toAlgebra;have _:Module.Flat A B:=hfl
 unfold ringKrullDim
 by_cases kj:IsEmpty (PrimeSpectrum A)
 · rw[Order.krullDim_eq_bot];exact bot_le
 · rw[not_isEmpty_iff] at kj
   have _:Nonempty (PrimeSpectrum A):=kj
   have _:Nonempty (PrimeSpectrum B):=let ⟨p⟩:=kj;let ⟨q,_⟩:=hsurj p;⟨q⟩
   rw[Order.krullDim_eq_iSup_length,Order.krullDim_eq_iSup_length,WithBot.coe_le_coe]
   refine iSup_le fun (l:LTSeries (PrimeSpectrum A)) => ?_
   have qc3:∀ k : ℕ,(hk:k≤l.length) →
    ∃ q:PrimeSpectrum B,PrimeSpectrum.comap φ q=l ⟨l.length - k,by omega⟩ ∧
     ∃ (s:LTSeries (PrimeSpectrum B)),s.length=k∧s 0=q:=by
    intro k hk;induction k with
    | zero =>
      obtain ⟨q,hq⟩:=hsurj (l ⟨l.length,by omega⟩)
      exact ⟨q,by simpa using hq,RelSeries.singleton _ q,rfl,rfl⟩
    | succ k ih =>
      obtain ⟨q,hq,s,hsl,hs0⟩:=ih (by omega)
      let qeJ:PrimeSpectrum A:=l ⟨l.length - k,by omega⟩
      let qcj:PrimeSpectrum A:=l ⟨l.length - (k+1),by omega⟩
      have hlt:qcj < qeJ:=by
       have hst:l ⟨l.length - (k+1),by omega⟩ < l ⟨l.length - (k+1)+1,by omega⟩ :=
        l.step ⟨l.length - (k+1),by omega⟩
       have he:(⟨l.length - (k+1)+1,by omega⟩:Fin (l.length+1))=⟨l.length - k,by
         omega⟩:=Fin.ext (by dsimp;omega)
       rwa[he] at hst
      have _:qcj.asIdeal.IsPrime:=qcj.isPrime;have _:q.asIdeal.IsPrime:=q.isPrime
      have _:q.asIdeal.LiesOver qeJ.asIdeal:=⟨congrArg PrimeSpectrum.asIdeal hq.symm⟩
      obtain ⟨Q,hQq,hQp,qdo⟩ :=
       Ideal.exists_ideal_le_liesOver_of_le (R:=A) q.asIdeal (le_of_lt hlt)
      let q':PrimeSpectrum B:=⟨Q,hQp⟩
      have kq:PrimeSpectrum.comap φ q'=qcj :=PrimeSpectrum.ext qdo.over.symm
      have qdh:q' < q:=lt_of_le_of_ne hQq fun heq =>hlt.ne (by rw[← kq,heq];exact hq)
      exact ⟨q',kq,s.cons q' (show q' < s 0 by rw[hs0];exact qdh),(RelSeries.cons_length _ _
        _).trans (congrArg (· + 1) hsl),rfl⟩
   obtain ⟨_,_,s,hsl,_⟩:=qc3 l.length le_rfl;rw[← hsl]
   exact le_iSup (fun t:LTSeries (PrimeSpectrum B)=>(t.length : ℕ∞)) s
end A3
open A3
open AlgebraicGeometry CategoryTheory Limits Opposite BigOperators
namespace A4
section SegreFamily
variable (R:Type) [CommRing R] (t:R)
abbrev xO:Type:=Fin 2×Fin 3
noncomputable abbrev uT (i:Fin 2) (j:Fin 3):MvPolynomial xO R :=MvPolynomial.X (i,j)
noncomputable def km:Set (MvPolynomial xO R) :=(Set.range fun p:Fin 3×Fin 3 =>
  uT R 0 p.1*uT R 1 p.2 - uT R 0 p.2*uT R 1 p.1) ∪
 (Set.range fun p:Fin 2×Fin 3×Fin 3 =>uT R p.1 0*uT R 0 p.2.1*uT R 0 p.2.2 +
   MvPolynomial.C t*uT R p.1 1*uT R 1 p.2.1*uT R 0 p.2.2 +
   uT R p.1 2*uT R 1 p.2.1*uT R 1 p.2.2)
noncomputable def xw:Ideal (MvPolynomial xO R) :=Ideal.span (km R t)
lemma uy {g:MvPolynomial xO R} (hg:g∈km R t) :
 ∃ d : ℕ,2≤d∧MvPolynomial.IsHomogeneous g d:=by
 rcases hg with ⟨⟨j₁,j₂⟩,rfl⟩ | ⟨⟨i,a,b⟩,rfl⟩
 · exact ⟨2,le_rfl,((isHomogeneous_X R (0,j₁)).mul (isHomogeneous_X R (1,j₂))).sub
     ((isHomogeneous_X R (0,j₂)).mul (isHomogeneous_X R (1,j₁)))⟩
 · refine ⟨3,by omega, ?_⟩
   have hx:=fun i' j'=>isHomogeneous_X R ((i',j'):xO)
   have h1:MvPolynomial.IsHomogeneous (uT R i 0*uT R 0 a*uT R 0 b) 3 :=
    ((hx i 0).mul (hx 0 a)).mul (hx 0 b)
   have h2:MvPolynomial.IsHomogeneous
    (MvPolynomial.C t*uT R i 1*uT R 1 a*uT R 0 b) 3:=by
    have hc:MvPolynomial.IsHomogeneous (MvPolynomial.C t*uT R i 1) (0+1) :=
     (isHomogeneous_C xO t).mul (hx i 1)
    rw[zero_add] at hc;exact (hc.mul (hx 1 a)).mul (hx 0 b)
   have h3:MvPolynomial.IsHomogeneous (uT R i 2*uT R 1 a*uT R 1 b) 3 :=
    ((hx i 2).mul (hx 1 a)).mul (hx 1 b)
   exact (h1.add h2).add h3
abbrev xH:Type:=MvPolynomial xO R⧸xw R t
noncomputable def xo (i:Fin 2) (j:Fin 3):xH R t :=Ideal.Quotient.mk (xw R t) (uT R i j)
lemma y1 (j₁ j₂:Fin 3) :
 xo R t 0 j₁ * xo R t 1 j₂ = xo R t 0 j₂ * xo R t 1 j₁:=by
 rw[← sub_eq_zero];exact eq_zero_iff_mem.mpr (subset_span (Or.inl ⟨(j₁,j₂),rfl⟩))
lemma qo (i₁ i₂:Fin 2) (j₁ j₂:Fin 3) :
 xo R t i₁ j₁ * xo R t i₂ j₂ = xo R t i₁ j₂ * xo R t i₂ j₁:=by
 fin_cases i₁ <;> fin_cases i₂ <;> dsimp
 · exact mul_comm _ _
 · exact y1 R t j₁ j₂
 · rw[mul_comm (xo R t 1 j₁),y1 R t j₂ j₁,mul_comm]
 · exact mul_comm _ _
lemma zR (i:Fin 2) (a b:Fin 3) : xo R t i 0*xo R t 0 a*xo R t 0 b +
  algebraMap R (xH R t) t*xo R t i 1*xo R t 1 a*xo R t 0 b +
  xo R t i 2*xo R t 1 a*xo R t 1 b=0 :=
 eq_zero_iff_mem.mpr (subset_span (Or.inr ⟨(i,a,b),rfl⟩))
noncomputable def xa (d : ℕ):Submodule R (xH R t) :=
 Submodule.map (Ideal.Quotient.mkₐ R (xw R t)).toLinearMap
  (MvPolynomial.homogeneousSubmodule xO R d)
lemma yQ {d : ℕ} (p:MvPolynomial xO R) (hp:MvPolynomial.IsHomogeneous p d) :
 Ideal.Quotient.mk (xw R t) p∈xa R t d :=
 ⟨p,hp,rfl⟩
lemma xN (i:Fin 2) (j:Fin 3) :
 xo R t i j∈xa R t 1 :=
 yQ R t (uT R i j) (isHomogeneous_X R (i,j))
lemma v3 {p:MvPolynomial xO R} (hp:p∈xw R t) :
 ∀ d : ℕ,MvPolynomial.homogeneousComponent d p∈xw R t:=by
 refine Submodule.span_induction ?_ (fun _=>by rw[map_zero];exact (xw R t).zero_mem)
  (fun _ _ _ _ hu hv d=>by rw[map_add];exact (xw R t).add_mem (hu d) (hv d))
  (fun r u _ hu d => ?_) hp
 · intro g hg d
   obtain ⟨dg,_,hgh⟩:=uy R t hg;rw[MvPolynomial.homogeneousComponent_of_mem hgh]
   split_ifs
   · exact subset_span hg
   · exact (xw R t).zero_mem
 · change MvPolynomial.homogeneousComponent d (r*u)∈xw R t
   rw[← MvPolynomial.sum_homogeneousComponent r,← MvPolynomial.sum_homogeneousComponent u,
    Finset.sum_mul]
   simp only[mul_sum,map_sum];refine Submodule.sum_mem _ fun a _=>Submodule.sum_mem _ fun b _ => ?_
   have wz:MvPolynomial.IsHomogeneous
    (MvPolynomial.homogeneousComponent a r*MvPolynomial.homogeneousComponent b u) (a+b) :=
    (MvPolynomial.homogeneousComponent_isHomogeneous a r).mul
     (MvPolynomial.homogeneousComponent_isHomogeneous b u)
   rw[MvPolynomial.homogeneousComponent_of_mem wz]
   split_ifs
   · exact (xw R t).mul_mem_left _ (hu b)
   · exact (xw R t).zero_mem
lemma wC {p:MvPolynomial xO R} (hp:p∈xw R t) :
 MvPolynomial.constantCoeff p=0:=by
 refine Submodule.span_induction ?_ (map_zero _) (fun _ _ _ _ ha hb=>by rw[map_add,ha,hb,add_zero])
  (fun r _ _ hu=>by change MvPolynomial.constantCoeff (r * _)=0;rw[map_mul,hu,mul_zero])
  hp
 intro g hg;obtain ⟨dg,hdg,hgh⟩:=uy R t hg
 have h0:(0:Fin 2×Fin 3 →₀ ℕ).degree≠dg:=by rw[map_zero];omega
 exact hgh.coeff_eq_zero h0
noncomputable def xV (d : ℕ) (f:MvPolynomial xO R):xa R t d :=
 ⟨Ideal.Quotient.mk (xw R t) (MvPolynomial.homogeneousComponent d f),
  yQ R t _ (MvPolynomial.homogeneousComponent_isHomogeneous d f)⟩
lemma zA {d : ℕ} {f:MvPolynomial xO R} (h:f.totalDegree < d) :
 xV R t d f=0 :=
 Subtype.ext (by
  show Ideal.Quotient.mk (xw R t) (MvPolynomial.homogeneousComponent d f)=0
  rw[MvPolynomial.homogeneousComponent_eq_zero d f h,map_zero])
noncomputable def ka :
 xH R t →ₗ[R] DirectSum (ι := ℕ) fun d=>xa R t d :=
 ((xw R t).restrictScalars R).liftQ
  { toFun:=fun p =>∑ d∈range (p.totalDegree+1),lof R ℕ (fun d=>xa R t d) d (xV R t d p)
    map_add':=fun p q=>by
     let N:=max p.totalDegree q.totalDegree+1
     have qdX:∀ f:MvPolynomial xO R,f.totalDegree < N →∑ d∈range (f.totalDegree+1),
       lof R ℕ (fun d=>xa R t d) d (xV R t d f) =
      ∑ d∈range N,
       lof R ℕ (fun d=>xa R t d) d (xV R t d f) :=
      fun f hf =>
       Finset.sum_subset (Finset.range_mono (by omega)) fun d _ hd=>by
        rw[mem_range] at hd;rw[zA R t (by omega),map_zero]
     have hpq:(p+q).totalDegree < N :=
      lt_of_le_of_lt (MvPolynomial.totalDegree_add p q) (Nat.lt_succ_self _)
     rw[qdX (p+q) hpq,qdX p (by omega),qdX q (by omega),← Finset.sum_add_distrib]
     refine sum_congr rfl fun d _ => ?_
     rw[← map_add];congr 1;apply Subtype.ext
     show Ideal.Quotient.mk _ (MvPolynomial.homogeneousComponent d (p+q)) = _
     rw[map_add,map_add];rfl
    map_smul':=fun r p=>by
     simp only[RingHom.id_apply,Finset.smul_sum]
     have hle:(r • p).totalDegree+1≤p.totalDegree+1 :=
      Nat.succ_le_succ (MvPolynomial.totalDegree_smul_le r p)
     refine (Finset.sum_subset (Finset.range_mono hle) fun d _ hd => ?_).trans
      (sum_congr rfl fun d _ => ?_)
     · rw[mem_range] at hd
       rw[zA R t (by omega),map_zero]
     · rw[← map_smul];congr 1;apply Subtype.ext
       show Ideal.Quotient.mk _ (MvPolynomial.homogeneousComponent d (r • p)) = _
       rw[LinearMap.map_smul];rfl }
  fun p hp=>by
   change ∑ d∈range (p.totalDegree+1),lof R ℕ (fun d=>xa R t d) d (xV R t d p)=0
   refine sum_eq_zero fun d _ => ?_
   have h0:xV R t d p=0:=Subtype.ext (eq_zero_iff_mem.mpr (v3 R t hp d));rw[h0,map_zero]
noncomputable instance v5:Decomposition (xa R t) where
 decompose':=ka R t
 left_inv x:=by
  obtain ⟨p,rfl⟩:=mk_surjective x
  change coeAddMonoidHom (xa R t) (∑ d∈range (p.totalDegree+1),
    lof R ℕ (fun d=>xa R t d) d (xV R t d p)) = _
  rw[map_sum]
  trans ∑ d∈range (p.totalDegree+1),
   Ideal.Quotient.mk (xw R t) (MvPolynomial.homogeneousComponent d p)
  · exact sum_congr rfl fun d _=>DirectSum.coeAddMonoidHom_of (xa R t) d _
  · rw[← map_sum,MvPolynomial.sum_homogeneousComponent]
 right_inv y:=by
  refine DirectSum.induction_on y (map_zero _) (fun d ⟨_,q,hq,rfl⟩ => ?_)
   (fun a b ha hb=>by rw[map_add,map_add,ha,hb])
  rw[DirectSum.coeAddMonoidHom_of]
  change ∑ e∈range (q.totalDegree+1),lof R ℕ (fun e=>xa R t e) e (xV R t e q) =
   DirectSum.of (fun e=>xa R t e) d ⟨_,yQ R t q hq⟩
  by_cases hq0:q=0
  · subst hq0
    have h1:(⟨Ideal.Quotient.mk (xw R t) 0,yQ R t 0 hq⟩ :
     xa R t d)=0:=Subtype.ext (map_zero _)
    rw[h1,map_zero];refine sum_eq_zero fun e _ => ?_
    have h2:xV R t e 0=0:=Subtype.ext (by
     show Ideal.Quotient.mk _ (MvPolynomial.homogeneousComponent e 0)=0
     rw[map_zero,map_zero])
    rw[h2,map_zero]
  · have qd4:q.totalDegree=d:=hq.totalDegree hq0
    rw[Finset.sum_eq_single d]
    · change DirectSum.of (fun e=>xa R t e) d (xV R t d q) = _
      congr 1;apply Subtype.ext
      show Ideal.Quotient.mk _ (MvPolynomial.homogeneousComponent d q) = _
      rw[MvPolynomial.homogeneousComponent_of_mem hq,if_pos rfl]
    · intro e _ hed
      have h0:xV R t e q=0:=Subtype.ext (by
       show Ideal.Quotient.mk _ (MvPolynomial.homogeneousComponent e q)=0
       rw[MvPolynomial.homogeneousComponent_of_mem hq,if_neg hed,map_zero])
      rw[h0,map_zero]
    · intro hd;exact absurd (mem_range.mpr (by omega)) hd
instance wm:GradedMonoid (xa R t) where
 one_mem:=⟨1,MvPolynomial.isHomogeneous_one xO R,map_one (Ideal.Quotient.mk _)⟩
 mul_mem _ _ _ _:=by
  rintro ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
  exact ⟨p*q,hp.mul hq,map_mul (Ideal.Quotient.mk _) p q⟩
noncomputable instance kA:GradedAlgebra (xa R t) where
 toGradedMonoid:=wm R t
 toDecomposition:=v5 R t
noncomputable def yq:(xa R t 0) ≃+* R where
 toFun x:=(Ideal.Quotient.lift (xw R t) MvPolynomial.constantCoeff (fun _ hp=>wC R t hp)) x.1
 invFun r:=⟨Ideal.Quotient.mk _ (MvPolynomial.C r),yQ R t (MvPolynomial.C r) (isHomogeneous_C xO r)⟩
 left_inv:=by
  rintro ⟨_,p,hp,rfl⟩
  apply Subtype.ext
  show Ideal.Quotient.mk (xw R t) (MvPolynomial.C (MvPolynomial.constantCoeff p)) =
   Ideal.Quotient.mk (xw R t) p
  congr 1;ext m;by_cases hm:m=0
  · subst hm
    rw[MvPolynomial.coeff_C,if_pos rfl,MvPolynomial.constantCoeff_eq]
  · rw[MvPolynomial.coeff_C,if_neg (Ne.symm hm)]
    have hdm:m.degree≠0:=fun h0=>hm (Finsupp.ext fun v=>by
     change m v=0;by_contra hv
     have hle:m v≤m.degree :=
      Finset.single_le_sum (f:=fun w=>m w) (fun _ _=>Nat.zero_le _) (Finsupp.mem_support_iff.mpr hv)
     omega)
    exact (hp.coeff_eq_zero hdm).symm
 right_inv r:=MvPolynomial.constantCoeff_C _ r
 map_mul' x y :=map_mul (Ideal.Quotient.lift (xw R t) MvPolynomial.constantCoeff _) x.1 y.1
 map_add' x y :=map_add (Ideal.Quotient.lift (xw R t) MvPolynomial.constantCoeff _) x.1 y.1
instance k5:Algebra.FiniteType (xa R t 0) (xH R t):=by
 classical
 refine ⟨⟨Finset.univ.image (fun v:xO =>(Ideal.Quotient.mk (xw R t) (MvPolynomial.X v):xH R t)),
  eq_top_iff.mpr fun x _ => ?_⟩⟩
 obtain ⟨p,rfl⟩:=mk_surjective x
 refine MvPolynomial.induction_on (motive:=fun q =>(Ideal.Quotient.mk (xw R t) q:xH R t) ∈
   Algebra.adjoin (xa R t 0) _) p
  (fun r=>Subalgebra.algebraMap_mem _ ((yq R t).symm r))
  (fun a b ha hb=>by rw[map_add];exact Subalgebra.add_mem _ ha hb)
  (fun a v ha=>by
   rw[map_mul]
   exact Subalgebra.mul_mem _ ha (Algebra.subset_adjoin
     (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (mem_univ v)))))
noncomputable abbrev xg:Scheme.{0}:=Proj (xa R t)
noncomputable def x6:xg R t⟶Spec (.of R) :=toSpecZero (xa R t) ≫
  Spec.map (ofHom (yq R t).symm.toRingHom)
lemma wV :
 IsIso (Spec.map (ofHom (yq R t).symm.toRingHom)) :=
 ⟨Spec.map (ofHom (yq R t).toRingHom),
  by rw[← Spec.map_comp,← Spec.map_id];congr 1;apply hom_ext;ext x
     exact congrArg Subtype.val ((yq R t).left_inv x),
  by rw[← Spec.map_comp,← Spec.map_id];congr 1;apply hom_ext;ext r
     exact (yq R t).right_inv r⟩
instance qbX:IsProper (x6 R t):=by
 have _:=wV R t
 exact MorphismProperty.comp_mem @IsProper (toSpecZero (xa R t))
  (Spec.map (ofHom (yq R t).symm.toRingHom))
  inferInstance inferInstance
def xt:Fin 4→xO
 | 0=>(0,1)
 | 1=>(0,2)
 | 2=>(1,1)
 | 3=>(1,0)
noncomputable def xd (c:Fin 4):xH R t :=xo R t (xt c).1 (xt c).2
lemma xF (c:Fin 4):xd R t c∈xa R t 1 :=xN R t (xt c).1 (xt c).2
noncomputable def xe (c:Fin 4):(xg R t).Opens :=basicOpen (xa R t) (xd R t c)
lemma yp:(⨆ c:Fin 4,xe R t c)=⊤:=by
 classical
 rw[eq_top_iff];intro x _;rw[mem_iSup];by_contra hall
 push Not at hall
 have zh:∀ c:Fin 4,xd R t c∈x.asHomogeneousIdeal.toIdeal:=fun c =>not_not.mp (hall c)
 have hI:∀ i:Fin 2, ∀ j:Fin 3,xo R t i j∈x.asHomogeneousIdeal.toIdeal:=by
  have h01:xo R t 0 1∈x.asHomogeneousIdeal.toIdeal:=zh 0
  have h02:xo R t 0 2∈x.asHomogeneousIdeal.toIdeal:=zh 1
  have h11:xo R t 1 1∈x.asHomogeneousIdeal.toIdeal:=zh 2
  have h10:xo R t 1 0∈x.asHomogeneousIdeal.toIdeal:=zh 3
  have qch:xo R t 0 0^3∈x.asHomogeneousIdeal.toIdeal:=by
   have hc:=zR R t 0 0 0
   have heq:xo R t 0 0^3 = -(algebraMap R (xH R t) t*xo R t 1 0*xo R t 0 0)*xo R t 0 1 +
    (-(xo R t 1 0^2))*xo R t 0 2:=by linear_combination hc
   rw[heq];exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h01) (Ideal.mul_mem_left _ _ h02)
  have qb1:xo R t 1 2^3∈x.asHomogeneousIdeal.toIdeal:=by
   have hc:=zR R t 1 2 2
   have heq:xo R t 1 2^3 = (-(xo R t 0 2^2))*xo R t 1 0 +
    (-(algebraMap R (xH R t) t*xo R t 1 2*xo R t 0 2)) *
     xo R t 1 1:=by linear_combination hc
   rw[heq];exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h10) (Ideal.mul_mem_left _ _ h11)
  have h00:=x.isPrime.mem_of_pow_mem 3 qch;have h12:=x.isPrime.mem_of_pow_mem 3 qb1;intro i j
  fin_cases i <;> fin_cases j <;> assumption
 apply x.not_irrelevant_le;intro a ha;change a∈x.asHomogeneousIdeal.toIdeal
 rw[HomogeneousIdeal.mem_irrelevant_iff] at ha;obtain ⟨q,rfl⟩:=mk_surjective a
 rw[← MvPolynomial.sum_homogeneousComponent q,map_sum];refine Ideal.sum_mem _ fun d _ => ?_
 by_cases hd0:d=0
 · subst hd0
   have qdk:DirectSum.decompose (xa R t) (Ideal.Quotient.mk (xw R t) q) 0 =
    xV R t 0 q:=by
    change (∑ e∈range (q.totalDegree+1),DirectSum.of (fun e=>xa R t e) e (xV R t e q)) 0 = _
    rw[DFinsupp.finsetSum_apply,Finset.sum_eq_single 0]
    · exact DirectSum.of_eq_same _ _
    · intro e _ he0;exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm he0)
    · intro h0;exact absurd (mem_range.mpr (Nat.zero_lt_succ _)) h0
   have hz:(xV R t 0 q).1=0:=(congrArg Subtype.val qdk.symm).trans ha;change (xV R t 0 q).1 ∈ _
   rw[hz];exact Ideal.zero_mem _
 · let p:=MvPolynomial.homogeneousComponent d q
   have hp:MvPolynomial.IsHomogeneous p d:=MvPolynomial.homogeneousComponent_isHomogeneous d q
   change Ideal.Quotient.mk (xw R t) p∈x.asHomogeneousIdeal.toIdeal;rw[p.as_sum,map_sum]
   refine Ideal.sum_mem _ fun m hm => ?_
   have hdm:(Finsupp.weight 1) m=d:=hp (MvPolynomial.mem_support_iff.mp hm)
   obtain ⟨v,hv⟩:∃ v:xO,0 < m v:=by
    by_contra hnv;push Not at hnv;have h0:m=0:=Finsupp.ext fun w=>Nat.eq_zero_of_le_zero (hnv w)
    rw[h0,map_zero] at hdm;exact hd0 hdm.symm
   rw[MvPolynomial.monomial_eq,map_mul];refine Ideal.mul_mem_left _ _ ?_
   rw[Finsupp.prod,map_prod]
   obtain ⟨u,hu⟩:=Finset.dvd_prod_of_mem
    (fun w:xO=>Ideal.Quotient.mk (xw R t) (MvPolynomial.X w^m w))
    (Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hv))
   rw[hu,map_pow,mul_comm]
   exact Ideal.mul_mem_left _ u (Ideal.pow_mem_of_mem _ (hI v.1 v.2) (m v) hv)
noncomputable def xE (c:Fin 4) (v:xO):MvPolynomial (Fin 2) R :=
 let u₀:MvPolynomial (Fin 2) R:=MvPolynomial.X 0;let u₁:MvPolynomial (Fin 2) R:=MvPolynomial.X 1
 match c with
 | 0 =>
   (if v.1=0 then 1 else u₀) *
    (match v.2 with | 0=>-MvPolynomial.C t*u₀ - u₀ ^ 2*u₁ | 1=>1 | 2=>u₁)
 | 1 =>
   (if v.1=0 then 1 else u₀) *
    (match v.2 with | 0=>-MvPolynomial.C t*u₀ * u₁ - u₀ ^ 2 | 1=>u₁ | 2=>1)
 | 2 =>
   (if v.1=0 then u₀ else 1) *
    (match v.2 with | 0=>u₁ | 1=>1 | 2=>-MvPolynomial.C t*u₀ - u₀ ^ 2*u₁)
 | 3 =>
   (if v.1=0 then u₀ else 1) *
    (match v.2 with | 0=>1 | 1=>u₁ | 2=>-MvPolynomial.C t*u₀ * u₁ - u₀ ^ 2)
noncomputable def xf (c:Fin 4):xH R t →+* MvPolynomial (Fin 2) R :=
 Ideal.Quotient.lift (xw R t) (eval₂Hom MvPolynomial.C (xE R t c))
  fun p hp=>by
   refine Submodule.span_induction ?_ (map_zero _)
    (fun _ _ _ _ ha hb=>by rw[map_add,ha,hb,add_zero])
    (fun r _ _ hu=>by
     change (eval₂Hom MvPolynomial.C (xE R t c)) (r * _)=0;rw[map_mul,hu,mul_zero]) hp
   rintro g (⟨⟨j₁,j₂⟩,rfl⟩ | ⟨⟨i,a,b⟩,rfl⟩)
   · simp only[map_sub,map_mul]
     fin_cases c <;> fin_cases j₁ <;> fin_cases j₂ <;> simp[xE] <;> ring
   · simp only[map_add,map_mul,eval₂Hom_C]
     fin_cases c <;> fin_cases i <;> fin_cases a <;> fin_cases b <;> simp[xE] <;> ring
lemma xW (c:Fin 4):xf R t c (xd R t c)=1:=by
 fin_cases c <;>
  simp[xf,xd,xo,xt,xE]
lemma yI (c:Fin 4) (r:R) :
 xf R t c (algebraMap R (xH R t) r)=MvPolynomial.C r :=
 eval₂Hom_C MvPolynomial.C (xE R t c) r
noncomputable def yj (S:Submonoid (xH R t)) :
 HomogeneousLocalization (xa R t) S →+* Localization S where
 toFun:=HomogeneousLocalization.val
 map_one':=HomogeneousLocalization.val_one
 map_mul' _ _:=HomogeneousLocalization.val_mul _ _
 map_zero':=val_zero
 map_add' _ _:=HomogeneousLocalization.val_add _ _
noncomputable def yk (c:Fin 4) :
 HomogeneousLocalization.Away (xa R t) (xd R t c) →+* MvPolynomial (Fin 2) R :=
 (IsLocalization.Away.lift (S:=Away (xd R t c)) (xd R t c) ((xW R t c).symm▸isUnit_one)).comp
  (yj R t (powers (xd R t c)))
noncomputable def xq (c:Fin 4) (i:Fin 2) (j:Fin 3) :
 HomogeneousLocalization.Away (xa R t) (xd R t c) :=
 HomogeneousLocalization.Away.mk (xa R t) (xF R t c) 1 (xo R t i j)
  (by rw[one_smul];exact xN R t i j)
noncomputable def yW (c:Fin 4) :
 Fin 2→HomogeneousLocalization.Away (xa R t) (xd R t c) :=
 match c with
 | 0 => ![xq R t 0 1 1,xq R t 0 0 2]
 | 1 => ![xq R t 1 1 2,xq R t 1 0 1]
 | 2 => ![xq R t 2 0 1,xq R t 2 1 0]
 | 3 => ![xq R t 3 0 0,xq R t 3 1 1]
noncomputable def yi (c:Fin 4) :
 R →+* HomogeneousLocalization.Away (xa R t) (xd R t c) :=
 (fromZeroRingHom (xa R t) (powers (xd R t c))).comp (yq R t).symm.toRingHom
noncomputable def xm (c:Fin 4) :
 MvPolynomial (Fin 2) R →+* HomogeneousLocalization.Away (xa R t) (xd R t c) :=
 eval₂Hom (yi R t c) (yW R t c)
lemma zk (c:Fin 4) (i:Fin 2) (j:Fin 3) : (xq R t c i j).val =
  Localization.mk (xo R t i j) ⟨xd R t c,Submonoid.mem_powers _⟩:=by
 rw[xq,HomogeneousLocalization.Away.val_mk];congr 1;exact Subtype.ext (pow_one _)
lemma u5 (c:Fin 4) (r:R) :
 (yi R t c r).val=Localization.mk (algebraMap R (xH R t) r) 1:=rfl
lemma yx (c:Fin 4) (n : ℕ) (x:xH R t) {u:HomogeneousLocalization.Away (xa R t) (xd R t c)}
 (hu:u.val=Localization.mk x ⟨xd R t c^n,pow_mem (Submonoid.mem_powers _) n⟩) :
 yk R t c u=xf R t c x:=by
 let uz:IsUnit (xf R t c (xd R t c)) :=
  (xW R t c).symm▸isUnit_one
 let L:=IsLocalization.Away.lift (S:=Away (xd R t c)) (xd R t c) uz;change L u.val=xf R t c x
 have wz:u.val*algebraMap _ (Away (xd R t c)) (xd R t c^n) =
  algebraMap _ (Away (xd R t c)) x:=by
  rw[hu,mk_eq_mk',mk'_spec]
 have hL:=congrArg L wz;rw[map_mul,lift_eq,lift_eq,map_pow,xW,one_pow,mul_one] at hL;exact hL
lemma yL (c:Fin 4) :
 (yk R t c).comp (xm R t c)=RingHom.id (MvPolynomial (Fin 2) R):=by
 apply MvPolynomial.ringHom_ext
 · intro r
   rw[RingHom.comp_apply,RingHom.id_apply,xm,eval₂Hom_C,yx R t c 0 (algebraMap R (xH R t) r)
     (by rw[u5];rfl),
    yI]
 · intro k
   rw[RingHom.comp_apply,RingHom.id_apply,xm,eval₂Hom_X']
   fin_cases c <;> fin_cases k <;> dsimp[yW,xq] <;>
    rw[yx R t _ 1 _ (HomogeneousLocalization.Away.val_mk _ _ _ _ _)] <;>
    simp[xf,xo,xE]
lemma qr {A:Type*} [CommRing A] {S:Submonoid A} {a:A} (s:S) (h:a=s.1) :
 Localization.mk a s=1:=by
 rw[← Localization.mk_one,mk_eq_mk_iff,r_iff_exists];exact ⟨1,by simp[h]⟩
lemma yH (c:Fin 4) (i₁:Fin 2) (j₁:Fin 3) (i₂:Fin 2) (j₂:Fin 3) (i₃:Fin 2) (j₃:Fin 3)
 (h:xo R t i₁ j₁ * xo R t i₂ j₂ = xo R t i₃ j₃ * xd R t c) :
 xq R t c i₁ j₁ * xq R t c i₂ j₂ = xq R t c i₃ j₃:=by
 rw[ext_iff_val,HomogeneousLocalization.val_mul,zk,zk,zk,Localization.mk_mul,
  mk_eq_mk_iff,r_iff_exists]
 exact ⟨1,by
  simp only[Submonoid.coe_mul,OneMemClass.coe_one,one_mul];linear_combination h*xd R t c⟩
lemma ua (c:Fin 4) :
 xq R t c (xt c).1 (xt c).2=1:=by
 rw[ext_iff_val,zk,HomogeneousLocalization.val_one];exact qr _ rfl
lemma ve (c:Fin 4) (i₁:Fin 2) (j₁:Fin 3) (i₂:Fin 2) (j₂:Fin 3) (i₃:Fin 2) (j₃:Fin 3)
 (h:xo R t i₃ j₃ * xd R t c^2 + algebraMap R (xH R t) t*xo R t i₁ j₁ * xd R t c^2 +
  xo R t i₁ j₁ ^ 2*xo R t i₂ j₂ = 0) :
 -(yi R t c t)*xq R t c i₁ j₁ -
  xq R t c i₁ j₁ ^ 2*xq R t c i₂ j₂ = xq R t c i₃ j₃:=by
 symm;apply eq_of_sub_eq_zero;rw[ext_iff_val,val_zero]
 change (yj R t (powers (xd R t c))) (xq R t c i₃ j₃ - (-(yi R t c t)*xq R t c i₁ j₁ -
    xq R t c i₁ j₁ ^ 2*xq R t c i₂ j₂))=0
 simp only[sub_eq_add_neg,neg_mul,neg_add_rev,neg_neg,map_add,map_neg,map_mul,map_pow]
 simp only[yj,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,
  u5,zk,sq,Localization.mk_mul,Localization.add_mk,
  ← Localization.mk_zero (1:powers (xd R t c)),
  mk_eq_mk_iff,r_iff_exists]
 exact ⟨1,by
  simp only[Submonoid.coe_mul,OneMemClass.coe_one,one_mul,mul_zero];linear_combination h*xd R t c^2⟩
lemma u9 (c:Fin 4) (i₁:Fin 2) (j₁:Fin 3) (i₂:Fin 2) (j₂:Fin 3) (i₃:Fin 2) (j₃:Fin 3)
 (h:xo R t i₃ j₃ * xd R t c^2 + algebraMap R (xH R t) t*xo R t i₁ j₁ * xo R t i₂ j₂ * xd R t c +
  xo R t i₁ j₁ ^ 2*xd R t c=0) :
 -(yi R t c t)*xq R t c i₁ j₁ * xq R t c i₂ j₂ -
  xq R t c i₁ j₁ ^ 2=xq R t c i₃ j₃:=by
 symm;apply eq_of_sub_eq_zero;rw[ext_iff_val,val_zero]
 change (yj R t (powers (xd R t c))) (xq R t c i₃ j₃ -
   (-(yi R t c t)*xq R t c i₁ j₁ * xq R t c i₂ j₂ - xq R t c i₁ j₁ ^ 2))=0
 simp only[sub_eq_add_neg,neg_mul,neg_add_rev,neg_neg,map_add,map_neg,map_mul,map_pow]
 simp only[yj,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,u5,zk,sq,Localization.mk_mul,
  Localization.add_mk,← Localization.mk_zero (1:powers (xd R t c)),
  mk_eq_mk_iff,r_iff_exists]
 exact ⟨1,by
  simp only[Submonoid.coe_mul,OneMemClass.coe_one,one_mul,mul_zero];linear_combination h*xd R t c^2⟩
lemma vz (c:Fin 4) (i:Fin 2) (j:Fin 3) :
 xm R t c (xE R t c (i,j))=xq R t c i j:=by
 have hc0:-(yi R t 0 t)*xq R t 0 1 1 -
  xq R t 0 1 1^2*xq R t 0 0 2=xq R t 0 0 0 :=
  ve R t 0 1 1 0 2 0 0 (by dsimp[xd,xt];linear_combination zR R t 0 1 1)
 have hc1:-(yi R t 1 t)*xq R t 1 1 2*xq R t 1 0 1 -
  xq R t 1 1 2^2=xq R t 1 0 0 :=
  u9 R t 1 1 2 0 1 0 0 (by dsimp[xd,xt];linear_combination zR R t 0 2 2)
 have hc2:-(yi R t 2 t)*xq R t 2 0 1 -
  xq R t 2 0 1^2*xq R t 2 1 0=xq R t 2 1 2 :=
  ve R t 2 0 1 1 0 1 2 (by dsimp[xd,xt];linear_combination zR R t 1 1 1)
 have hc3:-(yi R t 3 t)*xq R t 3 0 0*xq R t 3 1 1 -
  xq R t 3 0 0^2=xq R t 3 1 2 :=
  u9 R t 3 0 0 1 1 1 2 (by dsimp[xd,xt];linear_combination zR R t 1 0 0)
 fin_cases c <;> fin_cases i <;> fin_cases j <;>
  simp only[Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,xE,Fin.isValue, ↓reduceIte,
   one_ne_zero,one_mul,mul_one,xm,map_mul,map_sub,map_neg,map_pow,map_one,
   eval₂Hom_C,eval₂Hom_X',yW,
   Matrix.cons_val_zero,Matrix.cons_val_one]
 · exact hc0
 · exact (ua R t 0).symm
 · rw[hc0];exact yH R t 0 1 1 0 0 1 0 (by dsimp[xd,xt];linear_combination y1 R t 0 1)
 · exact yH R t 0 1 1 0 2 1 2 (by dsimp[xd,xt];linear_combination -(y1 R t 1 2))
 · exact hc1
 · exact (ua R t 1).symm
 · rw[hc1];exact yH R t 1 1 2 0 0 1 0 (by dsimp[xd,xt];linear_combination y1 R t 0 2)
 · exact yH R t 1 1 2 0 1 1 1 (by dsimp[xd,xt];linear_combination y1 R t 1 2)
 · exact yH R t 2 0 1 1 0 0 0 (by dsimp[xd,xt];linear_combination -(y1 R t 0 1))
 · rw[hc2];exact yH R t 2 0 1 1 2 0 2 (by dsimp[xd,xt];linear_combination y1 R t 1 2)
 · exact (ua R t 2).symm
 · exact hc2
 · exact yH R t 3 0 0 1 1 0 1 (by dsimp[xd,xt];linear_combination y1 R t 0 1)
 · rw[hc3];exact yH R t 3 0 0 1 2 0 2 (by dsimp[xd,xt];linear_combination y1 R t 0 2)
 · exact (ua R t 3).symm
 · exact hc3
lemma zy (c:Fin 4) :
 (xm R t c).comp (yk R t c)=RingHom.id _:=by
 ext u;rw[RingHom.comp_apply,RingHom.id_apply]
 obtain ⟨⟨d,⟨num,p,hp,rfl⟩,⟨den,hden⟩,⟨n,hn⟩⟩,rfl⟩ :=HomogeneousLocalization.mk_surjective u
 change _ at hn
 have qcs:(HomogeneousLocalization.mk
  ⟨d,⟨Ideal.Quotient.mk (xw R t) p,p,hp,rfl⟩,⟨den,hden⟩,⟨n,hn⟩⟩ :
  HomogeneousLocalization.Away (xa R t) (xd R t c)).val =
  Localization.mk (Ideal.Quotient.mk (xw R t) p) ⟨xd R t c^n,pow_mem (Submonoid.mem_powers _) n⟩:=by
  change Localization.mk _ ⟨den,_⟩ = _;congr 1;exact Subtype.ext hn.symm
 have qag:yk R t c (HomogeneousLocalization.mk ⟨d,⟨Ideal.Quotient.mk (xw R t) p,p,hp,rfl⟩,
   ⟨den,hden⟩,⟨n,hn⟩⟩) =
  xf R t c (Ideal.Quotient.mk (xw R t) p) :=
  yx R t c n _ qcs
 have hmk:(xm R t c (xf R t c (Ideal.Quotient.mk (xw R t) p))).val =
  Localization.mk (Ideal.Quotient.mk (xw R t) p) ⟨xd R t c^d,pow_mem (Submonoid.mem_powers _) d⟩:=by
  classical
  conv_lhs=>rw[p.as_sum]
  change (yj R t _) _ = _;simp only[map_sum]
  trans ∑ m∈p.support,Localization.mk
    (Ideal.Quotient.mk (xw R t) (MvPolynomial.monomial m (p.coeff m)))
    (⟨xd R t c^d,pow_mem (Submonoid.mem_powers _) d⟩:powers (xd R t c))
  · refine sum_congr rfl fun m hm => ?_
    have hdm:∑ v∈m.support,m v=d:=by
     have:=hp (MvPolynomial.mem_support_iff.mp hm)
     change m.sum (fun _ n=>n • 1)=d at this;simpa[Finsupp.sum] using this
    change (xm R t c (xf R t c
     (Ideal.Quotient.mk (xw R t) (MvPolynomial.monomial m (p.coeff m))))).val = _
    rw[MvPolynomial.monomial_eq,map_mul,map_mul,map_mul]
    change (xm R t c (xf R t c (algebraMap R _ (p.coeff m))) * _).val = _;rw[yI]
    have hC:xm R t c (MvPolynomial.C (p.coeff m))=yi R t c (p.coeff m) :=eval₂Hom_C _ _ _
    rw[hC,Finsupp.prod,map_prod,map_prod,map_prod];change (yj R t _) (yi R t c (p.coeff m) * _) = _
    rw[map_mul,map_prod,show (yj R t _) (yi R t c (p.coeff m)) =
     Localization.mk (algebraMap R (xH R t) (p.coeff m)) 1 from rfl]
    have qfA:∀ s:Finset xO,∏ v∈s,(yj R t (powers (xd R t c))) (xm R t c (xf R t c
       (Ideal.Quotient.mk (xw R t) (MvPolynomial.X v^m v)))) =
     Localization.mk (∏ v∈s,xo R t v.1 v.2^m v)
      ⟨xd R t c^(∑ v∈s,m v),pow_mem (Submonoid.mem_powers _) _⟩:=fun s=>by
     refine Finset.induction_on s (by
      simp only[Finset.prod_empty,Finset.sum_empty,pow_zero]
      exact Localization.mk_one.symm) fun v s hvs ih => ?_
     rw[Finset.prod_insert hvs,Finset.prod_insert hvs,Finset.sum_insert hvs,ih,
      map_pow,map_pow,map_pow,map_pow]
     have hv:xm R t c (xf R t c (Ideal.Quotient.mk (xw R t) (MvPolynomial.X v))) =
      xq R t c v.1 v.2:=by
      simpa only[xf,Ideal.Quotient.lift_mk,eval₂Hom_X'] using vz R t c v.1 v.2
     rw[hv];change (xq R t c v.1 v.2).val^m v * _ = _;rw[zk,Localization.mk_pow,Localization.mk_mul]
     congr 1;exact Subtype.ext (by change xd R t c^m v*xd R t c ^ _ = _;rw[← pow_add])
    rw[qfA,Localization.mk_mul]
    have qcx:algebraMap R (xH R t) (p.coeff m) * ∏ v∈m.support,xo R t v.1 v.2^m v =
     Ideal.Quotient.mk (xw R t) (MvPolynomial.monomial m (p.coeff m)):=by
     rw[MvPolynomial.monomial_eq,Finsupp.prod,map_mul,map_prod];congr 1
    rw[qcx];refine congrArg₂ Localization.mk (by rw[MvPolynomial.monomial_eq,Finsupp.prod,map_mul,
                                                  map_prod]) (Subtype.ext ?_)
    exact (@one_mul (xH R t) _ (xd R t c^∑ v∈m.support,m v)).trans (congrArg (xd R t c ^ ·) hdm)
  · have qb5:∀ (S:Finset (xO →₀ ℕ)) (f:(xO →₀ ℕ)→xH R t) (den0:powers (xd R t c)),
     ∑ m∈S,Localization.mk (f m) den0=Localization.mk (∑ m∈S,f m) den0 :=
     fun S f den0=>Finset.induction_on S (by simp[Localization.mk_zero])
      (fun a S ha ih=>by rw[Finset.sum_insert ha,Finset.sum_insert ha,ih,Localization.add_mk_self])
    rw[qb5,← map_sum,← p.as_sum]
 have qeM:(xm R t c (yk R t c
  (HomogeneousLocalization.mk ⟨d,⟨Ideal.Quotient.mk (xw R t) p,p,hp,rfl⟩,⟨den,hden⟩,⟨n,hn⟩⟩))).val =
  Localization.mk (Ideal.Quotient.mk (xw R t) p)
   ⟨xd R t c^d,pow_mem (Submonoid.mem_powers _) d⟩:=by
  exact (congrArg (fun z=>(xm R t c z).val) qag).trans hmk
 refine qeM.trans (Eq.trans ?_ qcs.symm)
 rw[mk_eq_mk_iff,r_iff_exists];by_cases hdn:d=n
 · subst hdn;exact ⟨1,rfl⟩
 · refine ⟨⟨xd R t c^n,pow_mem (Submonoid.mem_powers _) n⟩, ?_⟩
   have hzn:xd R t c^n∈xa R t n:=by
    simpa using pow_mem_graded n (xF R t c)
   have qcU:xd R t c^n=0:=by
    have h1:(DirectSum.decompose (xa R t) den d:xH R t)=den:=by
     rw[DirectSum.decompose_of_mem_same (xa R t) hden]
    have h2:(DirectSum.decompose (xa R t) (xd R t c^n) d :
     xH R t)=0:=by
     rw[DirectSum.decompose_of_mem_ne (xa R t) hzn (Ne.symm hdn)]
    have hn':xd R t c^n=den:=hn;rw[← hn'] at h1;exact h1.symm.trans h2
   have hz1:xd R t c^n *
    (xd R t c^d*Ideal.Quotient.mk (xw R t) p)=0:=by
    rw[qcU,zero_mul]
   have hz2:xd R t c^n *
    (xd R t c^n*Ideal.Quotient.mk (xw R t) p)=0:=by
    rw[qcU,zero_mul]
   exact hz2.trans hz1.symm
noncomputable def zj (c:Fin 4) :
 HomogeneousLocalization.Away (xa R t) (xd R t c) ≃+* MvPolynomial (Fin 2) R :=
 { toFun:=yk R t c
   invFun:=xm R t c
   left_inv:=DFunLike.congr_fun (zy R t c)
   right_inv:=DFunLike.congr_fun (yL R t c)
   map_mul':=map_mul (yk R t c)
   map_add':=map_add (yk R t c) }
noncomputable def xu (c:Fin 4) :
 (xe R t c:Scheme.{0})≅Spec (.of (MvPolynomial (Fin 2) R)) :=
 basicOpenIsoSpec (xa R t) (xd R t c) (xF R t c) Nat.one_pos ≪≫
  Scheme.Spec.mapIso (zj R t c).symm.toCommRingCatIso.op
lemma yn (c:Fin 4) : (xe R t c).ι ≫ x6 R t = (xu R t c).hom ≫
   Spec.map (ofHom (MvPolynomial.C:R →+* MvPolynomial (Fin 2) R)):=by
 have h1:(xu R t c).hom ≫Spec.map (ofHom (MvPolynomial.C:R →+* MvPolynomial (Fin 2) R)) =
  basicOpenToSpec (xa R t) (xd R t c) ≫
   Spec.map (ofHom (yi R t c)):=by
  have kW:(xu R t c).hom = basicOpenToSpec (xa R t) (xd R t c) ≫
    Spec.map (ofHom (xm R t c)):=by
   exact congrArg (· ≫ Scheme.Spec.map (zj R t c).symm.toCommRingCatIso.op.hom)
    (basicOpenIsoSpec_hom (xa R t) (xd R t c) (xF R t c) Nat.one_pos)
  refine (congrArg (· ≫ Spec.map (ofHom MvPolynomial.C)) kW).trans ?_
  refine (assoc _ _ _).trans (congrArg _ ((Spec.map_comp _ _).symm.trans ?_))
  congr 1;apply hom_ext;apply RingHom.ext;intro r;exact eval₂Hom_C _ _ r
 rw[h1]
 have h2:(xe R t c).ι ≫ toSpecZero (xa R t) = basicOpenToSpec (xa R t) (xd R t c) ≫
   Spec.map (ofHom (fromZeroRingHom (xa R t)
    (powers (xd R t c)))):=by
  unfold toSpecZero basicOpenToSpec
  simp only[assoc];have hb1:basicOpen (xa R t) 1=⊤ :=ProjectiveSpectrum.basicOpen_one (xa R t)
  have hle:xe R t c≤basicOpen (xa R t) 1:=fun _ _ =>hb1.symm▸trivial
  have wu:(xe R t c).ι ≫ (Proj (xa R t)).topIso.inv ≫((Proj (xa R t)).isoOfEq hb1).inv =
   (Proj (xa R t)).homOfLE hle:=by
   refine (cancel_mono (basicOpen (xa R t) 1).ι).mp ?_
   simp
  have qc2:(xe R t c).ι ≫ (Proj (xa R t)).topIso.inv ≫((Proj (xa R t)).isoOfEq hb1).inv ≫
   (basicOpen (xa R t) 1).toSpecΓ ≫
   Spec.map (awayToSection (xa R t) 1) ≫
   Spec.map (ofHom (fromZeroRingHom (xa R t) (powers 1))) =
   ((xe R t c).ι ≫ (Proj (xa R t)).topIso.inv ≫((Proj (xa R t)).isoOfEq hb1).inv) ≫
    (basicOpen (xa R t) 1).toSpecΓ ≫
    Spec.map (awayToSection (xa R t) 1) ≫
    Spec.map (ofHom (fromZeroRingHom (xa R t)
     (powers 1))):=by simp only[assoc]
  rw[qc2,wu]
  have hnat:(Proj (xa R t)).homOfLE hle≫(basicOpen (xa R t) 1).toSpecΓ = (xe R t c).toSpecΓ ≫
    Spec.map ((Proj (xa R t)).presheaf.map (homOfLE hle).op):=by
   dsimp only[Scheme.Opens.toSpecΓ]
   change (Proj (xa R t)).homOfLE hle ≫Scheme.toSpecΓ (basicOpen (xa R t) 1) ≫
     Spec.map (basicOpen (xa R t) 1).topIso.inv =
    Scheme.toSpecΓ (xe R t c)≫Spec.map (xe R t c).topIso.inv ≫
     Spec.map ((Proj (xa R t)).presheaf.map (homOfLE hle).op)
   rw[Scheme.toSpecΓ_naturality_assoc,← Spec.map_comp,← Spec.map_comp];congr 2
   rw[topIso_inv,topIso_inv,Scheme.Hom.appTop,Scheme.homOfLE_app]
   exact (((Proj (xa R t)).presheaf.map_comp _ _).symm.trans
    (congrArg (Proj (xa R t)).presheaf.map (elim _ _))).trans
    ((Proj (xa R t)).presheaf.map_comp _ _)
  refine (assoc ((Proj (xa R t)).homOfLE hle) _ _).symm.trans ((congrArg (· ≫ _) hnat).trans ?_)
  refine (assoc _ _ _).trans (congrArg _ ?_)
  refine (assoc _ _ _).trans
   ((congrArg _ (Spec.map_comp _ _).symm).trans ((Spec.map_comp _ _).symm.trans ?_))
  refine (congrArg Spec.map ?_).trans (Spec.map_comp _ _)
  apply hom_ext;ext a;exact Subtype.ext (funext fun _=>(ext_iff_val _ _).mpr rfl)
 calc (xe R t c).ι ≫ x6 R t
     = ((xe R t c).ι ≫ toSpecZero (xa R t)) ≫
         Spec.map (ofHom (yq R t).symm.toRingHom) :=(assoc _ _ _).symm
   _ = _:=by rw[h2];exact (assoc _ _ _).trans (congrArg _ (Spec.map_comp _ _).symm)
noncomputable def y3:(xg R t).OpenCover where
 I₀:=Fin 4
 X _:=Spec (.of (MvPolynomial (Fin 2) R))
 f c:=(xu R t c).inv≫(xe R t c).ι
 mem₀:=by
  rw[Scheme.presieve₀_mem_precoverage_iff];refine ⟨fun x => ?_,fun c=>inferInstance⟩
  have hx:x∈(⨆ c:Fin 4,xe R t c:(xg R t).Opens):=by
   rw[yp];trivial
  obtain ⟨c,hxc⟩:=mem_iSup.mp hx;obtain ⟨y,hy⟩:=(inferInstance:Surjective (xu R t c).inv).1 ⟨x,hxc⟩
  exact ⟨c,y,by show (xe R t c).ι.base ((xu R t c).inv.base y)=x;rw[hy];rfl⟩
instance kM (c:(y3 R t).I₀) :
 IsAffine ((y3 R t).X c) :=
 inferInstanceAs (IsAffine (Spec (.of (MvPolynomial (Fin 2) R))))
instance qcB:Flat (x6 R t) :=
 of_source_openCover (P:=@Flat) (y3 R t) fun c=>by
  let c':Fin 4:=c
  have hcomp:(y3 R t).f c≫x6 R t =
   Spec.map (ofHom (MvPolynomial.C:R →+* MvPolynomial (Fin 2) R)):=by
   change (xu R t c').inv≫(xe R t c').ι ≫ x6 R t = _;rw[yn,inv_hom_id_assoc]
  have qbC:RingHom.Flat (MvPolynomial.C:R →+* MvPolynomial (Fin 2) R):=by
   have:(MvPolynomial.C:R →+* MvPolynomial (Fin 2) R) =
    algebraMap R (MvPolynomial (Fin 2) R):=rfl
   rw[this,RingHom.flat_algebraMap_iff];infer_instance
  have hfl:Flat ((y3 R t).f c≫x6 R t):=by
   rw[hcomp];exact (HasRingHomProperty.Spec_iff (P:=@Flat)).mpr qbC
  exact appTop (@Flat) _ hfl
instance qbG:LocallyOfFinitePresentation (x6 R t) :=
 of_source_openCover (P:=@LocallyOfFinitePresentation)
  (y3 R t) fun c=>by
  let c':Fin 4:=c
  have hcomp:(y3 R t).f c≫x6 R t =
   Spec.map (ofHom (MvPolynomial.C:R →+* MvPolynomial (Fin 2) R)):=by
   change (xu R t c').inv≫(xe R t c').ι ≫ x6 R t = _;rw[yn,inv_hom_id_assoc]
  have hfp:RingHom.FinitePresentation (MvPolynomial.C:R →+* MvPolynomial (Fin 2) R):=by
   have:(MvPolynomial.C:R →+* MvPolynomial (Fin 2) R) =
    algebraMap R (MvPolynomial (Fin 2) R):=rfl
   rw[this,RingHom.finitePresentation_algebraMap];infer_instance
  have hfpl:LocallyOfFinitePresentation ((y3 R t).f c≫x6 R t):=by
   rw[hcomp];exact (HasRingHomProperty.Spec_iff (P:=@LocallyOfFinitePresentation)).mpr hfp
  exact appTop (@LocallyOfFinitePresentation) _ hfpl
section BaseChange
variable {R t} {R':Type} [CommRing R'] {t':R'}
noncomputable def xU (σ:R →+* R') (hσ : σ t=t'):xH R t →+* xH R' t' :=Ideal.Quotient.lift (xw R t)
  ((Ideal.Quotient.mk (xw R' t')).comp (MvPolynomial.map σ)) fun p hp=>by
   refine Submodule.span_induction ?_ (map_zero _)
    (fun _ _ _ _ ha hb=>by rw[map_add,ha,hb,add_zero])
    (fun r _ _ hu=>by
     show Ideal.Quotient.mk (xw R' t') (MvPolynomial.map σ (r * _))=0
     rw[map_mul,map_mul];change _ * ((Ideal.Quotient.mk (xw R' t')).comp (MvPolynomial.map σ) _)=0
     rw[hu,mul_zero]) hp
   rintro g (⟨⟨j₁,j₂⟩,rfl⟩ | ⟨⟨i,a,b⟩,rfl⟩)
   · simp only[RingHom.comp_apply,map_sub,map_mul,MvPolynomial.map_X]
     exact eq_zero_iff_mem.mpr (subset_span (Or.inl ⟨(j₁,j₂),rfl⟩))
   · simp only[RingHom.comp_apply,map_add,map_mul,MvPolynomial.map_X,MvPolynomial.map_C,hσ]
     exact eq_zero_iff_mem.mpr (subset_span (Or.inr ⟨(i,a,b),rfl⟩))
noncomputable def yK (σ:R →+* R') (hσ : σ t=t'):xa R t →+*ᵍ xa R' t' where
 toRingHom:=xU σ hσ
 map_mem:=by
  rintro d _ ⟨p,hp,rfl⟩
  refine ⟨MvPolynomial.map σ p, ?_,rfl⟩
  intro m hm;have hms:p.coeff m≠0:=fun h0=>hm (by rw[MvPolynomial.coeff_map,h0,map_zero])
  exact hp hms
lemma zO (σ:R →+* R') (hσ : σ t=t') : HomogeneousIdeal.irrelevant (xa R' t') ≤
  HomogeneousIdeal.map (yK σ hσ)
   (HomogeneousIdeal.irrelevant (xa R t)):=by
 classical
 intro a ha;change a∈Ideal.map (xU σ hσ) (HomogeneousIdeal.irrelevant (xa R t)).toIdeal
 rw[HomogeneousIdeal.mem_irrelevant_iff] at ha;obtain ⟨q,rfl⟩:=mk_surjective a
 rw[← MvPolynomial.sum_homogeneousComponent q,map_sum];refine Ideal.sum_mem _ fun d _ => ?_
 by_cases hd0:d=0
 · subst hd0
   have qdk:DirectSum.decompose (xa R' t')
    (Ideal.Quotient.mk (xw R' t') q) 0=xV R' t' 0 q:=by
    change (∑ e∈range (q.totalDegree+1),DirectSum.of (fun e=>xa R' t' e) e (xV R' t' e q)) 0 = _
    rw[DFinsupp.finsetSum_apply,Finset.sum_eq_single 0]
    · exact DirectSum.of_eq_same _ _
    · intro e _ he0;exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm he0)
    · intro h0;exact absurd (mem_range.mpr (Nat.zero_lt_succ _)) h0
   have hz:(xV R' t' 0 q).1=0:=(congrArg Subtype.val qdk.symm).trans ha;change (xV R' t' 0 q).1 ∈ _
   rw[hz];exact Ideal.zero_mem _
 · let p:=MvPolynomial.homogeneousComponent d q
   have hp:MvPolynomial.IsHomogeneous p d :=MvPolynomial.homogeneousComponent_isHomogeneous d q
   change Ideal.Quotient.mk (xw R' t') p ∈ _;rw[p.as_sum,map_sum]
   refine Ideal.sum_mem _ fun m hm => ?_
   have hdm:(Finsupp.weight 1) m=d:=hp (MvPolynomial.mem_support_iff.mp hm)
   obtain ⟨v,hv⟩:∃ v:xO,0 < m v:=by
    by_contra hnv;push Not at hnv;have h0:m=0:=Finsupp.ext fun w=>Nat.eq_zero_of_le_zero (hnv w)
    rw[h0,map_zero] at hdm;exact hd0 hdm.symm
   rw[MvPolynomial.monomial_eq,map_mul];refine Ideal.mul_mem_left _ _ ?_
   rw[Finsupp.prod,map_prod]
   obtain ⟨u,hu⟩:=Finset.dvd_prod_of_mem
    (fun w:xO=>Ideal.Quotient.mk (xw R' t') (MvPolynomial.X w^m w))
    (Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hv))
   rw[hu,map_pow,mul_comm];refine Ideal.mul_mem_left _ u (Ideal.pow_mem_of_mem _ ?_ (m v) hv)
   have hzv:xo R' t' v.1 v.2=xU σ hσ (xo R t v.1 v.2):=by
    simp[xU,xo,MvPolynomial.map_X]
   change xo R' t' v.1 v.2 ∈ _;rw[hzv];refine mem_map_of_mem _ ?_
   change xo R t v.1 v.2∈HomogeneousIdeal.irrelevant (xa R t)
   rw[HomogeneousIdeal.mem_irrelevant_iff]
   exact DirectSum.decompose_of_mem_ne (xa R t) (xN R t v.1 v.2) Nat.one_ne_zero
noncomputable def yh (σ:R →+* R') (hσ : σ t=t'):xg R' t'⟶xg R t :=Proj.map (yK σ hσ) (zO σ hσ)
lemma zW (σ:R →+* R') (hσ : σ t=t') (i:Fin 2) (j:Fin 3) :
 xU σ hσ (xo R t i j)=xo R' t' i j:=by
 simp[xU,xo,MvPolynomial.map_X]
lemma ym (σ:R →+* R') (hσ : σ t=t') (c:Fin 4) :
 xU σ hσ (xd R t c)=xd R' t' c :=
 zW σ hσ _ _
lemma xI (σ:R →+* R') (hσ : σ t=t') (c:Fin 4) :
 (yh σ hσ) ⁻¹ᵁ xe R t c=xe R' t' c :=
 (Proj.map_preimage_basicOpen (yK σ hσ) (zO σ hσ) (xd R t c)).trans (congrArg (basicOpen (xa R' t'))
   (ym σ hσ c))
lemma uQ (σ:R →+* R') (hσ : σ t=t') (c:Fin 4) : (xf R' t' c).comp (xU σ hσ) =
  (MvPolynomial.map σ).comp (xf R t c):=by
 apply RingHom.ext;intro x;obtain ⟨p,rfl⟩:=mk_surjective x
 refine MvPolynomial.induction_on (motive:=fun q =>
  ((xf R' t' c).comp (xU σ hσ)) (Ideal.Quotient.mk _ q) =
   ((MvPolynomial.map σ).comp (xf R t c)) (Ideal.Quotient.mk _ q)) p
  (fun r=>by
   simp only[RingHom.comp_apply,xU,Ideal.Quotient.lift_mk,MvPolynomial.map_C]
   exact (yI R' t' c (σ r)).trans
    (by change _ = MvPolynomial.map σ (xf R t c (algebraMap R _ r));rw[yI,MvPolynomial.map_C]))
  (fun a b ha hb=>by rw[map_add,map_add,map_add,ha,hb])
  (fun a v ha=>by
   rw[map_mul,map_mul,map_mul,ha];congr 1
   change xf R' t' c (xU σ hσ (xo R t v.1 v.2)) = MvPolynomial.map σ (xf R t c (xo R t v.1 v.2))
   rw[zW σ hσ];rcases v with ⟨vi,vj⟩
   fin_cases c <;> fin_cases vi <;> fin_cases vj <;>
    simp[xf,xo,xE,hσ,map_sub,map_neg,map_mul,map_pow])
lemma wq (σ:R →+* R') (hσ : σ t=t') {s:xH R t} {s':xH R' t'} (hs:xU σ hσ s=s') :
 awayToSection (xa R t) s ≫(yh σ hσ).appLE (basicOpen (xa R t) s) (basicOpen (xa R' t') s') (by
    have hp:=Proj.map_preimage_basicOpen (yK σ hσ) (zO σ hσ) s;rw[show (yK σ hσ) s=s' from hs] at hp
    exact hp.ge) =
 ofHom (HomogeneousLocalization.map (yK σ hσ)
  (by rintro _ ⟨k,rfl⟩;exact ⟨k,by show s'^k=xU σ hσ (s^k);rw[map_pow,hs]⟩)) ≫
  awayToSection (xa R' t') s':=by
 apply hom_ext;ext u;obtain ⟨⟨d,num,den,hden⟩,rfl⟩:=HomogeneousLocalization.mk_surjective u
 exact Subtype.ext (funext fun _=>(ext_iff_val _ _).mpr rfl)
lemma zF (σ:R →+* R') (hσ : σ t=t') (c:Fin 4) : (xe R' t' c).ι ≫ yh σ hσ = (xu R' t' c).hom ≫
   Spec.map (ofHom (MvPolynomial.map σ)) ≫
    (xu R t c).inv≫(xe R t c).ι:=by
 have hle:xe R' t' c≤(yh σ hσ) ⁻¹ᵁ xe R t c :=(xI σ hσ c).ge
 let g:(xe R' t' c:Scheme.{0})⟶(xe R t c:Scheme.{0}) :=
  (yh σ hσ).resLE (xe R t c) (xe R' t' c) hle
 suffices hg:g≫(xu R t c).hom =
  (xu R' t' c).hom≫Spec.map (ofHom (MvPolynomial.map σ)) by
  have hgi:g≫(xe R t c).ι = (xe R' t' c).ι ≫ yh σ hσ :=resLE_comp_ι _ _
  rw[← hgi,← assoc (xu R' t' c).hom, ← assoc ((xu R' t' c).hom ≫ _),← hg,assoc g,
   Iso.hom_inv_id,comp_id]
 have qeF:(xu R t c).hom = basicOpenToSpec (xa R t) (xd R t c) ≫
   Spec.map (ofHom (xm R t c)):=by
  exact congrArg (· ≫ Scheme.Spec.map (zj R t c).symm.toCommRingCatIso.op.hom)
   (basicOpenIsoSpec_hom (xa R t) (xd R t c) (xF R t c) Nat.one_pos)
 have qd9:(xu R' t' c).hom = basicOpenToSpec (xa R' t') (xd R' t' c) ≫
   Spec.map (ofHom (xm R' t' c)) :=
  congrArg (· ≫ Scheme.Spec.map (zj R' t' c).symm.toCommRingCatIso.op.hom)
   (basicOpenIsoSpec_hom (xa R' t') (xd R' t' c) (xF R' t' c) Nat.one_pos)
 rw[qeF,qd9]
 have hmap:g≫basicOpenToSpec (xa R t) (xd R t c) = basicOpenToSpec (xa R' t') (xd R' t' c) ≫
   Spec.map (ofHom (HomogeneousLocalization.map (yK σ hσ)
    (by rintro _ ⟨k,rfl⟩;exact ⟨k,by show _ = xU σ hσ _;rw[map_pow,ym]⟩))):=by
  unfold basicOpenToSpec
  have hnat:g≫(xe R t c).toSpecΓ = (xe R' t' c).toSpecΓ ≫
    Spec.map ((yh σ hσ).appLE (xe R t c) (xe R' t' c) hle):=by
   change g≫Scheme.toSpecΓ (xe R t c)≫Spec.map (xe R t c).topIso.inv =
    Scheme.toSpecΓ (xe R' t' c)≫Spec.map (xe R' t' c).topIso.inv ≫
     Spec.map ((yh σ hσ).appLE (xe R t c) (xe R' t' c) hle)
   rw[Scheme.toSpecΓ_naturality_assoc,← Spec.map_comp,← Spec.map_comp];congr 2
   have qdO:g.appTop =
    ((yh σ hσ) ∣_ xe R t c).appTop≫((xg R' t').homOfLE hle).appTop :=
    comp_appTop _ _
   rw[qdO,Scheme.Hom.appTop,morphismRestrict_app',Scheme.Hom.appTop,
    Scheme.homOfLE_app,topIso_inv,topIso_inv]
   refine (assoc _ _ _).symm.trans ?_
   exact (congrArg (· ≫ _) ((yh σ hσ).map_appLE _ _)).trans
    (((yh σ hσ).appLE_map _ _).trans ((yh σ hσ).appLE_map _ _).symm)
  refine (assoc g _ _).symm.trans ((congrArg (· ≫ _) hnat).trans ?_)
  refine (assoc _ _ _).trans ((congrArg _ ?_).trans (assoc _ _ _).symm)
  exact (Spec.map_comp _ _).symm.trans ((congrArg Spec.map (wq σ hσ (ym σ hσ c))).trans
    (Spec.map_comp _ _))
 refine (assoc g _ _).symm.trans ((congrArg (· ≫ _) hmap).trans ?_)
 refine (assoc _ _ _).trans ?_
 refine (congrArg _ ((Spec.map_comp _ _).symm.trans
  ((congrArg Spec.map ?_).trans (Spec.map_comp _ _)))).trans (assoc _ _ _).symm
 apply hom_ext;apply RingHom.ext;intro p;apply (zj R' t' c).injective
 have vo:powers (xd R t c) ≤
  Submonoid.comap (yK σ hσ) (powers (xd R' t' c)) :=
  fun _ h=>let ⟨k,hk⟩:=h;⟨k,by rw[← hk];show _ = xU σ hσ _;rw[map_pow,ym]⟩
 refine Eq.trans ?_ ((zj R' t' c).apply_symm_apply (MvPolynomial.map σ p)).symm
 change yk R' t' c (HomogeneousLocalization.map (yK σ hσ) vo (xm R t c p))=MvPolynomial.map σ p
 obtain ⟨⟨d,num,den,⟨n,hn⟩⟩,hmk⟩ :=HomogeneousLocalization.mk_surjective (xm R t c p);rw[← hmk]
 change _ at hn
 have hv1:(HomogeneousLocalization.mk ⟨d,num,den,⟨n,hn⟩⟩ :
  HomogeneousLocalization.Away (xa R t) (xd R t c)).val =
  Localization.mk num.1 ⟨xd R t c^n,pow_mem (Submonoid.mem_powers _) n⟩:=by
  change Localization.mk _ ⟨den.1,_⟩ = _;congr 1;exact Subtype.ext hn.symm
 have hv2:(HomogeneousLocalization.map (yK σ hσ) vo
  (HomogeneousLocalization.mk ⟨d,num,den,(⟨n,hn⟩:den.1∈powers (xd R t c))⟩)).val =
  Localization.mk (xU σ hσ num.1) ⟨xd R' t' c^n,pow_mem (Submonoid.mem_powers _) n⟩:=by
  change Localization.mk _ ⟨xU σ hσ den.1,_⟩ = _
  congr 1;exact Subtype.ext (by
   have hn':xd R t c^n=den.1:=hn
   show xU σ hσ den.1=xd R' t' c^n
   rw[← hn',map_pow,ym])
 have hds:xf R' t' c (xU σ hσ num.1) =
  MvPolynomial.map σ (xf R t c num.1) :=
  DFunLike.congr_fun (uQ σ hσ c) num.1
 rw[yx R' t' c n _ hv2,hds,← yx R t c n _ hv1,hmk]
 change MvPolynomial.map σ ((yk R t c).comp (xm R t c) p) = _;rw[yL,RingHom.id_apply]
lemma wL (σ:R →+* R') (hσ : σ t=t') :
 yh σ hσ ≫ x6 R t=x6 R' t'≫Spec.map (ofHom σ):=by
 refine Scheme.Cover.hom_ext ((xg R' t').openCoverOfIsOpenCover _ (yp R' t')) _ _ fun c => ?_
 change (xe R' t' c).ι ≫ _ = (xe R' t' c).ι ≫ _
 calc ((xe R' t' c).ι ≫ yh σ hσ)≫x6 R t
     = (xu R' t' c).hom≫Spec.map (ofHom (MvPolynomial.map σ)) ≫
         (xu R t c).inv≫((xe R t c).ι ≫ x6 R t):=by
           rw[zF σ hσ c];simp only[assoc]
   _ = (xu R' t' c).hom ≫
         (Spec.map (ofHom (MvPolynomial.map σ)) ≫
           Spec.map (ofHom MvPolynomial.C)):=by
           rw[yn R t c,inv_hom_id_assoc]
   _ = ((xe R' t' c).ι ≫ x6 R' t')≫Spec.map (ofHom σ):=by
           rw[yn R' t' c,assoc,← Spec.map_comp,← Spec.map_comp]
           congr 2;apply hom_ext;apply RingHom.ext;intro r
           exact MvPolynomial.map_C σ r
   _ = _:=assoc _ _ _
lemma wb (σ:R →+* R') : IsPullback
  (Spec.map (ofHom (MvPolynomial.C:R' →+* MvPolynomial (Fin 2) R')))
  (Spec.map (ofHom (MvPolynomial.map σ)))
  (Spec.map (ofHom σ))
  (Spec.map (ofHom (MvPolynomial.C:R →+* MvPolynomial (Fin 2) R))):=by
 apply IsPullback.flip;let i₁:CommRingCat.of R⟶CommRingCat.of R':=ofHom σ
 let i₂:CommRingCat.of R⟶CommRingCat.of (MvPolynomial (Fin 2) R) :=
  ofHom MvPolynomial.C
 let j₁:CommRingCat.of R'⟶CommRingCat.of (MvPolynomial (Fin 2) R') :=
  ofHom MvPolynomial.C
 let j₂:CommRingCat.of (MvPolynomial (Fin 2) R)⟶CommRingCat.of (MvPolynomial (Fin 2) R') :=
  ofHom (MvPolynomial.map σ)
 have wW:i₁ ≫ j₁ = i₂ ≫ j₂:=by
  apply hom_ext;apply RingHom.ext;intro r;exact (MvPolynomial.map_C σ r).symm
 let wI:IsColimit (PushoutCocone.mk j₁ j₂ wW) :=
  PushoutCocone.IsColimit.mk wW (fun s=>ofHom
    (eval₂Hom s.inl.hom (fun k=>s.inr.hom (MvPolynomial.X k))))
   (fun s=>by apply hom_ext;ext r;exact eval₂Hom_C _ _ r)
   (fun s=>by
    apply hom_ext;apply MvPolynomial.ringHom_ext
    · intro r
      change eval₂Hom s.inl.hom _ (MvPolynomial.map σ (MvPolynomial.C r)) = (i₂ ≫ s.inr).hom r
      rw[MvPolynomial.map_C,eval₂Hom_C,← s.condition];rfl
    · intro k
      change eval₂Hom s.inl.hom _ (MvPolynomial.map σ (MvPolynomial.X k)) = _
      rw[MvPolynomial.map_X,eval₂Hom_X'])
   (fun s m hm₁ hm₂=>by
    apply hom_ext;apply MvPolynomial.ringHom_ext
    · intro r
      change (j₁ ≫ m).hom r = _;rw[hm₁];exact (eval₂Hom_C _ _ r).symm
    · intro k
      have hk:=congrArg (fun u=>u.hom (MvPolynomial.X k)) hm₂
      change m.hom (MvPolynomial.map σ (MvPolynomial.X k))=s.inr.hom (MvPolynomial.X k) at hk
      rw[MvPolynomial.map_X] at hk
      exact hk.trans (eval₂Hom_X' s.inl.hom (fun j=>s.inr.hom (MvPolynomial.X j)) k).symm)
 let zE:∀ {A:CommRingCat.{0}} {T:Scheme.{0}},(T⟶Spec A) ≃ (A ⟶ Γ(T, ⊤)) :=
  fun {A T} =>
   { toFun:=fun g=>(ΓSpecIso A).inv≫g.appTop
     invFun:=fun φ=>T.toSpecΓ ≫ Spec.map φ
     left_inv:=fun g=>by
      dsimp only;rw[Spec.map_comp,← Scheme.toSpecΓ_naturality_assoc g];simp
     right_inv:=fun φ=>by
      dsimp only
      rw[comp_appTop,← assoc,← ΓSpecIso_inv_naturality,
       assoc,Scheme.toSpecΓ_appTop,Iso.inv_hom_id,comp_id] }
 have wa:∀ {A:CommRingCat.{0}} {T:Scheme.{0}} (φ:A ⟶ Γ(T, ⊤)),
  zE (zE.symm φ) = φ:=fun φ=>zE.apply_symm_apply φ
 have zU:∀ {A B:CommRingCat.{0}} {T:Scheme.{0}} (g:T⟶Spec B) (u:A⟶B),
  zE (g≫Spec.map u)=u≫zE g:=fun g u=>by
  dsimp only[zE,Equiv.coe_fn_mk];rw[comp_appTop,← assoc,← ΓSpecIso_inv_naturality,assoc]
 have kX:Spec.map j₂ ≫ Spec.map i₂ = Spec.map j₁ ≫ Spec.map i₁:=by
  rw[← Spec.map_comp,← Spec.map_comp,wW]
 have _:=wI
 refine ⟨⟨kX⟩,⟨PullbackCone.IsLimit.mk kX
  (fun s=>zE.symm (wI.desc (PushoutCocone.mk (zE s.snd) (zE s.fst)
   (by rw[← zU,← zU,s.condition.symm]))))
  (fun s=>zE.injective (by
   exact (zU _ _).trans ((congrArg (j₂ ≫ ·) (wa _)).trans (wI.fac _ WalkingSpan.right))))
  (fun s=>zE.injective (by
   exact (zU _ _).trans ((congrArg (j₁ ≫ ·) (wa _)).trans (wI.fac _ WalkingSpan.left))))
  (fun s m h₁ h₂=>zE.injective (Eq.trans (by
   refine PushoutCocone.IsColimit.hom_ext wI ?_ ?_
   · change j₁ ≫ zE m = _;rw[← zU,h₂]
     exact (wI.fac (PushoutCocone.mk (zE s.snd) (zE s.fst) _) WalkingSpan.left).symm
   · change j₂ ≫ zE m = _;rw[← zU,h₁]
     exact (wI.fac (PushoutCocone.mk (zE s.snd) (zE s.fst) _) WalkingSpan.right).symm)
   (wa _).symm))⟩⟩
lemma vv (σ:R →+* R') (hσ : σ t=t') :
 IsPullback (x6 R' t') (yh σ hσ) (Spec.map (ofHom σ)) (x6 R t):=by
 let S':=Spec (.of R');let S:=Spec (.of R);let gS:S'⟶S:=Spec.map (ofHom σ);have zI:=(wL σ hσ).symm
 let φ:xg R' t'⟶pullback gS (x6 R t) :=
  pullback.lift (x6 R' t') (yh σ hσ) zI
 suffices hφ:IsIso φ from IsPullback.of_iso_pullback ⟨zI⟩ (asIso φ)
  (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
 let V:Fin 4→(pullback gS (x6 R t)).Opens :=
  fun c=>(pullback.snd gS (x6 R t)) ⁻¹ᵁ xe R t c
 have qfI:(⨆ c:Fin 4,V c)=⊤:=by
  rw[eq_top_iff];intro x _;rw[mem_iSup]
  have hx:(pullback.snd gS (x6 R t)).base x∈(⨆ c,xe R t c) :=(yp R t).symm▸trivial
  obtain ⟨c,hc⟩:=mem_iSup.mp hx;exact ⟨c,hc⟩
 change MorphismProperty.isomorphisms Scheme φ
 rw[IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P:=MorphismProperty.isomorphisms Scheme) _ qfI]
 intro c
 have k3 : φ ⁻¹ᵁ V c=xe R' t' c:=by
  show (φ ≫ pullback.snd gS (x6 R t)) ⁻¹ᵁ xe R t c=xe R' t' c
  rw[pullback.lift_snd];exact xI σ hσ c
 have qeE:IsPullback ((V c).ι ≫ pullback.fst gS (x6 R t)) ((pullback.snd gS (x6 R t)) ∣_ xe R t c)
  gS ((xe R t c).ι ≫ x6 R t):=by
  have h1:IsPullback (V c).ι ((pullback.snd gS (x6 R t)) ∣_ xe R t c)
   (pullback.snd gS (x6 R t)) (xe R t c).ι :=
   (isPullback_morphismRestrict (pullback.snd gS (x6 R t)) (xe R t c)).flip
  exact (h1.flip.paste_vert (of_hasPullback gS (x6 R t)).flip).flip
 have qeH:IsPullback ((xe R' t' c).ι ≫ x6 R' t') ((yh σ hσ).resLE (xe R t c) (xe R' t' c)
   (xI σ hσ c).ge)
  gS ((xe R t c).ι ≫ x6 R t):=by
  have h0:=wb σ
  refine IsPullback.of_iso h0 (xu R' t' c).symm (Iso.refl S')
   (xu R t c).symm (Iso.refl S) ?_ ?_ (by rw[Iso.refl_hom,Iso.refl_hom,comp_id,id_comp]) ?_
  · rw[Iso.symm_hom,Iso.refl_hom,comp_id,yn,inv_hom_id_assoc]
  · refine (cancel_mono (xe R t c).ι).mp ?_
    simp only[Iso.symm_hom,assoc,resLE_comp_ι,zF σ hσ c,inv_hom_id_assoc]
  · rw[Iso.symm_hom,Iso.refl_hom,comp_id,yn,inv_hom_id_assoc]
 let eU:(↑(φ ⁻¹ᵁ V c):Scheme.{0}) ≅ ↑(xe R' t' c) :=
  (xg R' t').isoOfEq k3
 let ψ:(↑(xe R' t' c):Scheme.{0}) ⟶ ↑(V c) :=
  eU.inv≫(φ ∣_ V c)
 suffices hψ:IsIso ψ by
  have heq:(φ ∣_ V c)=eU.hom ≫ ψ:=by simp[ψ]
  rw[heq];change IsIso (eU.hom ≫ ψ);infer_instance
 let ψinv:(↑(V c):Scheme.{0}) ⟶ ↑(xe R' t' c) :=
  qeH.lift ((V c).ι ≫ pullback.fst gS (x6 R t)) ((pullback.snd gS (x6 R t)) ∣_ xe R t c) qeE.w
 have hψ1 : ψ ≫ (V c).ι ≫ pullback.fst gS (x6 R t) =
  (xe R' t' c).ι ≫ x6 R' t':=by
  simp only[ψ,eU, φ,assoc,morphismRestrict_ι_assoc,Scheme.isoOfEq_inv_ι_assoc,pullback.lift_fst]
 have hψ2 : ψ ≫ ((pullback.snd gS (x6 R t)) ∣_ xe R t c) = (yh σ hσ).resLE (xe R t c) (xe R' t' c)
   (xI σ hσ c).ge:=by
  refine (cancel_mono (xe R t c).ι).mp ?_
  dsimp only[ψ,eU]
  rw[assoc,assoc,morphismRestrict_ι,← assoc (φ ∣_ V c),morphismRestrict_ι,assoc,pullback.lift_snd,
   Scheme.isoOfEq_inv_ι_assoc,resLE_comp_ι]
 exact ⟨ψinv,qeH.hom_ext (by rw[assoc,lift_fst,hψ1,id_comp]) (by rw[assoc,lift_snd,hψ2,id_comp]),
  qeE.hom_ext (by dsimp only[ψinv];rw[assoc,hψ1,lift_fst,id_comp])
   (by dsimp only[ψinv];rw[assoc,hψ2,lift_snd,id_comp])⟩
end BaseChange
lemma ye (c d:Fin 4) : xe R t c⊓xe R t d =
  basicOpen (xa R t) (xd R t c*xd R t d) :=
 (Proj.basicOpen_mul (xa R t) (xd R t c) (xd R t d)).symm
lemma xx (c d:Fin 4) :
 xd R t c*xd R t d∈xa R t 2 :=
 SetLike.GradedMul.mul_mem (xF R t c) (xF R t d)
noncomputable def qM (c d:Fin 4) :
 HomogeneousLocalization.Away (xa R t) (xd R t c*xd R t d) :=
 HomogeneousLocalization.Away.mk (xa R t) (xx R t c d) 3 (xo R t (xt d).1 (xt c).2^5*xd R t d)
  (SetLike.GradedMul.mul_mem (pow_mem_graded 5 (xN R t _ _)) (xF R t d))
noncomputable def yo (c d:Fin 4) :
 Γ(xg R t,xe R t c⊓xe R t d) :=
 (xg R t).presheaf.map (eqToHom (ye R t c d)).op
  ((awayToSection (xa R t) (xd R t c*xd R t d)).hom (qM R t c d))
lemma uI (c:Fin 4):yo R t c c=1:=by
 apply Subtype.ext;funext x
 refine (ext_iff_val _ _).mpr ?_
 rw[show (1 : Γ(xg R t,xe R t c⊓xe R t c)).1 x=1 from rfl,HomogeneousLocalization.val_one]
 refine (qr _ ?_)
 show xo R t (xt c).1 (xt c).2^5*xd R t c = (xd R t c*xd R t c)^3
 simp only[xd];ring
lemma zL (c d e:Fin 4) :
 let W:=xe R t c⊓xe R t d⊓xe R t e
 ((xg R t).presheaf.map (homOfLE (show W≤xe R t d⊓xe R t e from
  le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op (yo R t d e)) *
  ((xg R t).presheaf.map (homOfLE (show W≤xe R t c⊓xe R t d from inf_le_left)).op (yo R t c d)) =
 (xg R t).presheaf.map (homOfLE (show W≤xe R t c⊓xe R t e from
  le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op (yo R t c e):=by
 apply Subtype.ext;funext x
 refine (ext_iff_val _ _).mpr ?_
 rw[show (_ * _ : Γ(xg R t,_)).1 x = _ * _ from rfl,HomogeneousLocalization.val_mul]
 have _:x.1.asHomogeneousIdeal.toIdeal.IsPrime:=x.1.isPrime
 have hde:(xd R t d*xd R t e)^3∈x.1.asHomogeneousIdeal.toIdeal.primeCompl :=
  x.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem
   (x.1.asHomogeneousIdeal.toIdeal.primeCompl.mul_mem x.2.1.2 x.2.2) 3
 have hcd:(xd R t c*xd R t d)^3∈x.1.asHomogeneousIdeal.toIdeal.primeCompl :=
  x.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem
   (x.1.asHomogeneousIdeal.toIdeal.primeCompl.mul_mem x.2.1.1 x.2.1.2) 3
 have hce:(xd R t c*xd R t e)^3∈x.1.asHomogeneousIdeal.toIdeal.primeCompl :=
  x.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem
   (x.1.asHomogeneousIdeal.toIdeal.primeCompl.mul_mem x.2.1.1 x.2.2) 3
 change Localization.mk (xo R t (xt e).1 (xt d).2^5*xd R t e) ⟨_,hde⟩ *
  Localization.mk (xo R t (xt d).1 (xt c).2^5*xd R t d) ⟨_,hcd⟩ =
  Localization.mk (xo R t (xt e).1 (xt c).2^5*xd R t e) ⟨_,hce⟩
 rw[Localization.mk_mul,mk_eq_mk_iff,r_iff_exists];refine ⟨1, ?_⟩
 simp only[Submonoid.coe_mul,OneMemClass.coe_one,one_mul]
 have hm:=qo R t (xt e).1 (xt d).1 (xt d).2 (xt c).2
 have h1:(xd R t c*xd R t e)^3 * (xo R t (xt e).1 (xt d).2^5*xd R t e *
   (xo R t (xt d).1 (xt c).2^5*xd R t d)) =
  (xo R t (xt e).1 (xt d).2 * xo R t (xt d).1 (xt c).2)^5 *
   (xd R t c^3*xd R t d*xd R t e^4):=by ring
 rw[h1,hm];simp only[xd];ring
lemma zD {R:Type} [CommRing R] {t:R} {R':Type} [CommRing R'] {t':R'} (σ:R →+* R') (hσ : σ t=t')
 (c d:Fin 4) :
 (yh σ hσ).appLE (xe R t c⊓xe R t d) (xe R' t' c⊓xe R' t' d) (by
   intro x ⟨hxc,hxd⟩;have hc:x∈(yh σ hσ) ⁻¹ᵁ xe R t c :=(xI σ hσ c).ge hxc
   have hd:x∈(yh σ hσ) ⁻¹ᵁ xe R t d :=(xI σ hσ d).ge hxd;exact ⟨hc,hd⟩)
  (yo R t c d)=yo R' t' c d:=by
 apply Subtype.ext;funext x
 refine (ext_iff_val _ _).mpr ?_
 have _:x.1.asHomogeneousIdeal.toIdeal.IsPrime:=x.1.isPrime
 have hm':(xd R' t' c*xd R' t' d)^3∈x.1.asHomogeneousIdeal.toIdeal.primeCompl :=
  x.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem
   (x.1.asHomogeneousIdeal.toIdeal.primeCompl.mul_mem x.2.1 x.2.2) 3
 have qao:xU σ hσ ((xd R t c*xd R t d)^3) =
  (xd R' t' c*xd R' t' d)^3:=by
  rw[map_pow,map_mul,ym σ hσ,ym σ hσ]
 have qb3:xU σ hσ (xo R t (xt d).1 (xt c).2^5*xd R t d) =
  xo R' t' (xt d).1 (xt c).2^5*xd R' t' d:=by
  rw[map_mul,map_pow,zW σ hσ,ym σ hσ]
 change Localization.mk (xU σ hσ _) ⟨xU σ hσ _,qao.symm▸hm'⟩ = Localization.mk _ ⟨_,hm'⟩
 rw[mk_eq_mk_iff,r_iff_exists]
 exact ⟨1,by simp only[OneMemClass.coe_one,one_mul,GradedRingHom.id_apply,qb3,qao]⟩
private lemma v4 (m : ℕ) (f₀ f₂ g:MvPolynomial (Fin 2) R) (h:eval₂Hom (algebraMap R (Away g))
  (fun k:Fin 2=>match k with
   | 0=>algebraMap (MvPolynomial (Fin 2) R) (Away g) 1 *
      invSelf g
   | 1=>algebraMap (MvPolynomial (Fin 2) R) (Away g)
      (g*(-MvPolynomial.C t*MvPolynomial.X 0 - MvPolynomial.X 0^2*MvPolynomial.X 1)) *
      invSelf g) (f₂) =
  (algebraMap (MvPolynomial (Fin 2) R) (Away g) (g^6) * (invSelf g)^3)^m *
   algebraMap (MvPolynomial (Fin 2) R) (Away g) (f₀)) :
 eval₂Hom (algebraMap R (Away g)) ![invSelf g, -algebraMap R (Away g) t *
    algebraMap (MvPolynomial (Fin 2) R) (Away g) (MvPolynomial.X 0) -
    algebraMap (MvPolynomial (Fin 2) R) (Away g) (MvPolynomial.X 0)^2 *
     algebraMap (MvPolynomial (Fin 2) R) (Away g) (MvPolynomial.X 1)] f₂ =
  algebraMap (MvPolynomial (Fin 2) R) (Away g) g^(3*m) *
   algebraMap (MvPolynomial (Fin 2) R) (Away g) f₀:=by
 rw[pow_mul];refine Eq.trans ?_ (h.trans ?_)
 · congr 2;funext k;fin_cases k
   · simp
   · simp only[Fin.mk_one,Fin.isValue,Matrix.cons_val_one,map_mul,map_sub,map_neg,map_pow]
     have hc:∀ a b c:Away g,a*c=1→a*b*c=b:=fun a b c h=>by
      calc a*b*c=(a*c)*b:=by ring
        _ = b:=by rw[h,one_mul]
     rw[hc _ _ _ (mul_invSelf g)];rfl
 · refine congrArg (· * _) (congrArg (· ^ m) ?_)
   rw[map_pow]
   calc algebraMap (MvPolynomial (Fin 2) R) (Away g) g^6 *
           invSelf g^3
       = algebraMap (MvPolynomial (Fin 2) R) (Away g) g^3 *
           (algebraMap (MvPolynomial (Fin 2) R) (Away g) g *
             invSelf g)^3:=by ring
     _ = algebraMap (MvPolynomial (Fin 2) R) (Away g) g^3:=by
           rw[mul_invSelf,one_pow,mul_one]
lemma ux (m : ℕ) (f:Fin 4→MvPolynomial (Fin 2) R) (htr:∀ c d:Fin 4,
  let s:Fin 4 → Γ(xg R t,xe R t c⊓xe R t d):=fun k =>
   if _:k=c then (xg R t).presheaf.map (homOfLE inf_le_left).op
     ((awayToSection (xa R t) (xd R t c)).hom (xm R t c (f c)))
   else (xg R t).presheaf.map (homOfLE inf_le_right).op ((awayToSection (xa R t) (xd R t d)).hom
      (xm R t d (f d)))
  s d=(yo R t c d)^m*s c) :
 (let A01:=Away (MvPolynomial.X 1:MvPolynomial (Fin 2) R)
  let qcS:A01:=invSelf (MvPolynomial.X 1:MvPolynomial (Fin 2) R)
  eval₂Hom (algebraMap R A01)
   ![algebraMap (MvPolynomial (Fin 2) R) A01 (MvPolynomial.X 0),qcS] (f 1) =
  qcS^(2*m)*algebraMap (MvPolynomial (Fin 2) R) A01 (f 0)) ∧
 (let A23:=Away (MvPolynomial.X 1:MvPolynomial (Fin 2) R)
  let qcW:A23:=invSelf (MvPolynomial.X 1:MvPolynomial (Fin 2) R)
  eval₂Hom (algebraMap R A23)
   ![algebraMap (MvPolynomial (Fin 2) R) A23 (MvPolynomial.X 0),qcW] (f 3) =
  qcW^(2*m)*algebraMap (MvPolynomial (Fin 2) R) A23 (f 2)) ∧
 (let A02:=Away (MvPolynomial.X 0:MvPolynomial (Fin 2) R)
  let x0:A02:=algebraMap (MvPolynomial (Fin 2) R) A02 (MvPolynomial.X 0)
  let v0:A02:=algebraMap (MvPolynomial (Fin 2) R) A02 (MvPolynomial.X 1)
  let qe2:A02:=invSelf (MvPolynomial.X 0:MvPolynomial (Fin 2) R)
  eval₂Hom (algebraMap R A02) ![qe2,-(algebraMap R A02 t)*x0 - x0^2*v0] (f 2) =
  x0^(3*m)*algebraMap (MvPolynomial (Fin 2) R) A02 (f 0)):=by
 have hcd:∀ (c d:Fin 4),c≠d →
  let g:=xf R t c (xd R t d);let Ag:=Away g
  let qA:xH R t →+* Ag:=(algebraMap (MvPolynomial (Fin 2) R) Ag).comp (xf R t c)
  have z4:IsUnit (qA (xd R t c*xd R t d)):=by
   show IsUnit (algebraMap (MvPolynomial (Fin 2) R) Ag (xf R t c (xd R t c*xd R t d)))
   rw[map_mul,xW,one_mul];exact algebraMap_isUnit g
  let zZ:HomogeneousLocalization.Away (xa R t)
   (xd R t c*xd R t d) →+* Ag :=
   (IsLocalization.Away.lift (S:=Away (xd R t c*xd R t d)) (xd R t c*xd R t d) z4).comp (yj R t _)
  eval₂Hom (algebraMap R Ag) (fun k=>zZ (HomogeneousLocalization.Away.mk (xa R t) (xx R t c d) 1
    (xo R t (match d,k with
     | 0,0=>((1,1):xO) | 0,1=>(0,2)
     | 1,0=>(1,2) | 1,1=>(0,1)
     | 2,0=>(0,1) | 2,1=>(1,0)
     | 3,0=>(0,0) | 3,1=>(1,1)).1
     (match d,k with
      | 0,0=>((1,1):xO) | 0,1=>(0,2)
      | 1,0=>(1,2) | 1,1=>(0,1)
      | 2,0=>(0,1) | 2,1=>(1,0)
      | 3,0=>(0,0) | 3,1=>(1,1)).2*xd R t c)
    (SetLike.GradedMul.mul_mem (xN R t _ _) (xF R t c))))
   (f d) =
  (zZ (qM R t c d))^m*algebraMap (MvPolynomial (Fin 2) R) Ag (f c):=by
  intro c d hne g Ag qA z4 zZ
  have qdZ:IsIso (awayToSection (xa R t) (xd R t c*xd R t d)):=by
   have wG:IsIso (Spec.map
    (awayToSection (xa R t) (xd R t c*xd R t d))):=by
    have h1:IsIso (basicOpenToSpec (xa R t) (xd R t c*xd R t d)):=by
     rw[← basicOpenIsoSpec_hom (xa R t) _ (xx R t c d) (by omega)]
     infer_instance
    have _:IsAffine (basicOpen (xa R t) (xd R t c*xd R t d)) :=
     Proj.isAffineOpen_basicOpen (xa R t) _ (xx R t c d) (by omega)
    have _:IsIso (basicOpen (xa R t) (xd R t c*xd R t d)).toSpecΓ :=
     by unfold Scheme.Opens.toSpecΓ;infer_instance
    exact @IsIso.of_isIso_comp_left _ _ _ _ _
     (basicOpen (xa R t) (xd R t c*xd R t d)).toSpecΓ _ _ h1
   have _:IsIso (Scheme.Spec.map
    (awayToSection (xa R t) (xd R t c*xd R t d)).op):=wG
   have _:IsIso (awayToSection (xa R t) (xd R t c*xd R t d)).op :=
    isIso_of_fully_faithful Scheme.Spec (awayToSection (xa R t) (xd R t c*xd R t d)).op
   exact isIso_of_op _
  let aw:=awayToSection (xa R t) (xd R t c*xd R t d);have _:IsIso aw:=qdZ
  let emb:CommRingCat.of (HomogeneousLocalization.Away (xa R t)
   (xd R t c*xd R t d)) ⟶ Γ(xg R t,xe R t c⊓xe R t d) :=
   aw≫(xg R t).presheaf.map (eqToHom (ye R t c d)).op
  have _:IsIso emb:=inferInstance
  let y8 : Γ(xg R t,xe R t c⊓xe R t d) →+*
   HomogeneousLocalization.Away (xa R t) (xd R t c*xd R t d) :=
   (inv emb).hom
  have u3:∀ u,y8 ((xg R t).presheaf.map (eqToHom (ye R t c d)).op
   ((awayToSection (xa R t) (xd R t c*xd R t d)).hom u))=u :=
   fun u=>by change (emb≫inv emb).hom u=u;rw[IsIso.hom_inv_id];rfl
  have qaQ:∀ (u:HomogeneousLocalization.Away (xa R t) (xd R t c)),
   zZ (y8 ((xg R t).presheaf.map (homOfLE inf_le_left).op
    ((awayToSection (xa R t) (xd R t c)).hom u))) =
   algebraMap (MvPolynomial (Fin 2) R) Ag (yk R t c u):=by
   intro u;obtain ⟨⟨deg,num,den,⟨n,hn⟩⟩,rfl⟩:=HomogeneousLocalization.mk_surjective u;change _ at hn
   let u':HomogeneousLocalization.Away (xa R t) (xd R t c*xd R t d) :=
    HomogeneousLocalization.mk ⟨deg+n,⟨num.1*xd R t d^n,SetLike.GradedMul.mul_mem num.2
       (by simpa using pow_mem_graded n (xF R t d))⟩,
      ⟨den.1*xd R t d^n,SetLike.GradedMul.mul_mem den.2
        (by simpa using pow_mem_graded n (xF R t d))⟩,
      ⟨n,by dsimp only at hn ⊢;rw[mul_pow,hn]⟩⟩
   have qco:(xg R t).presheaf.map (homOfLE inf_le_left).op ((awayToSection (xa R t) (xd R t c)).hom
     (HomogeneousLocalization.mk ⟨deg,num,den,⟨n,hn⟩⟩)) =
    (xg R t).presheaf.map (eqToHom (ye R t c d)).op
     ((awayToSection (xa R t) (xd R t c*xd R t d)).hom u'):=by
    apply Subtype.ext;funext x
    rw[ext_iff_val]
    change Localization.mk num.1 ⟨den.1,_⟩ = Localization.mk (num.1*xd R t d^n) ⟨den.1*xd R t d^n,_⟩
    rw[mk_eq_mk_iff,r_iff_exists];exact ⟨1,by simp only[OneMemClass.coe_one];ring⟩
   exact (congrArg (fun z=>zZ (y8 z)) qco).trans (by
    rw[u3]
    have hvu:(HomogeneousLocalization.mk ⟨deg,num,den,⟨n,hn⟩⟩ :
     HomogeneousLocalization.Away (xa R t) (xd R t c)).val =
     Localization.mk num.1 ⟨xd R t c^n,pow_mem (Submonoid.mem_powers _) n⟩:=by
     change Localization.mk _ ⟨den.1,_⟩ = _;congr 1;exact Subtype.ext hn.symm
    rw[yx R t c n num.1 hvu]
    change IsLocalization.Away.lift _ z4 (Localization.mk (num.1*xd R t d^n)
     ⟨den.1*xd R t d^n,_⟩)=qA num.1
    have qd6:u'.val*algebraMap _ _ ((xd R t c*xd R t d)^n) =
     algebraMap _ _ (num.1*xd R t d^n):=by
     change Localization.mk _ _ * _ = _;rw[mk_eq_mk']
     have qas:den.1*xd R t d^n=(xd R t c*xd R t d)^n:=by
      dsimp only at hn;rw[mul_pow,hn]
     convert mk'_spec (Away (xd R t c*xd R t d))
      (num.1*xd R t d^n) (⟨den.1*xd R t d^n,n,qas.symm⟩:powers (xd R t c*xd R t d)) using 2
     exact congrArg (algebraMap _ _) qas.symm
    have hL:=congrArg (IsLocalization.Away.lift (xd R t c*xd R t d) z4) qd6
    rw[map_mul,lift_eq,lift_eq,map_pow,map_mul] at hL
    have hzc1:qA (xd R t c)=1:=by
     show algebraMap (MvPolynomial (Fin 2) R) Ag (xf R t c (xd R t c))=1
     rw[xW,map_one]
    rw[hzc1,one_mul] at hL
    have qa7:qA (xd R t d)^n*(invSelf g)^n=1:=by
     rw[← mul_pow];change (algebraMap (MvPolynomial (Fin 2) R) Ag g * _)^n=1;rw[mul_invSelf,one_pow]
    have hL2:(IsLocalization.Away.lift (xd R t c*xd R t d) z4) u'.val *
     qA (xd R t d)^n*(invSelf g)^n =
     qA (num.1*xd R t d^n)*(invSelf g)^n :=
     congrArg (· * (invSelf g)^n) hL
    rw[map_mul,map_pow,mul_assoc,qa7,mul_one,mul_assoc,qa7,mul_one] at hL2;exact hL2)
  have k9:∀ (p:MvPolynomial (Fin 2) R),zZ (y8 ((xg R t).presheaf.map (homOfLE inf_le_right).op
    ((awayToSection (xa R t) (xd R t d)).hom (xm R t d p)))) =
   eval₂Hom (algebraMap R Ag) (fun k=>zZ (HomogeneousLocalization.Away.mk (xa R t) (xx R t c d) 1
     (xo R t (match d,k with
      | 0,0=>((1,1):xO) | 0,1=>(0,2)
      | 1,0=>(1,2) | 1,1=>(0,1)
      | 2,0=>(0,1) | 2,1=>(1,0)
      | 3,0=>(0,0) | 3,1=>(1,1)).1
      (match d,k with
       | 0,0=>((1,1):xO) | 0,1=>(0,2)
       | 1,0=>(1,2) | 1,1=>(0,1)
       | 2,0=>(0,1) | 2,1=>(1,0)
       | 3,0=>(0,0) | 3,1=>(1,1)).2*xd R t c)
     (SetLike.GradedMul.mul_mem (xN R t _ _) (xF R t c))))
    p:=by
   have kW:zZ.comp (y8.comp (((xg R t).presheaf.map (homOfLE inf_le_right).op).hom.comp
     ((awayToSection (xa R t) (xd R t d)).hom.comp (xm R t d))))=(eval₂Hom (algebraMap R Ag)
    (fun k=>zZ (HomogeneousLocalization.Away.mk (xa R t) (xx R t c d) 1
     (xo R t (match d,k with
      | 0,0=>((1,1):xO) | 0,1=>(0,2)
      | 1,0=>(1,2) | 1,1=>(0,1)
      | 2,0=>(0,1) | 2,1=>(1,0)
      | 3,0=>(0,0) | 3,1=>(1,1)).1
      (match d,k with
       | 0,0=>((1,1):xO) | 0,1=>(0,2)
       | 1,0=>(1,2) | 1,1=>(0,1)
       | 2,0=>(0,1) | 2,1=>(1,0)
       | 3,0=>(0,0) | 3,1=>(1,1)).2*xd R t c)
     (SetLike.GradedMul.mul_mem (xN R t _ _) (xF R t c))))):=by
    apply MvPolynomial.ringHom_ext
    · intro r
      refine (congrArg (fun u=>zZ (y8 (((xg R t).presheaf.map (homOfLE inf_le_right).op).hom
        ((awayToSection (xa R t) (xd R t d)).hom u))))
       (eval₂Hom_C (yi R t d) (yW R t d) r)).trans
       (Eq.trans ?_ (eval₂Hom_C _ _ r).symm)
      let r':HomogeneousLocalization.Away (xa R t) (xd R t c*xd R t d) :=
       HomogeneousLocalization.Away.mk (xa R t) (xx R t c d) 0 (algebraMap R _ r)
        (yQ R t _ (isHomogeneous_C xO r))
      have heq:(xg R t).presheaf.map (homOfLE inf_le_right).op
       ((awayToSection (xa R t) (xd R t d)).hom (yi R t d r)) =
       (xg R t).presheaf.map (eqToHom (ye R t c d)).op
        ((awayToSection (xa R t) (xd R t c*xd R t d)).hom r') :=
       Subtype.ext (funext fun _=>(ext_iff_val _ _).mpr rfl)
      refine (congrArg (fun u=>zZ (y8 u)) heq).trans ?_
      rw[u3];change IsLocalization.Away.lift _ z4 r'.val = _
      have hr':r'.val=algebraMap (xH R t) _ (algebraMap R (xH R t) r):=by
       rw[HomogeneousLocalization.Away.val_mk];rfl
      rw[hr',lift_eq]
      show algebraMap (MvPolynomial (Fin 2) R) Ag (xf R t c (algebraMap R _ r))=algebraMap R Ag r
      rw[yI];rfl
    · intro k
      refine (congrArg (fun u=>zZ (y8 (((xg R t).presheaf.map (homOfLE inf_le_right).op).hom
        ((awayToSection (xa R t) (xd R t d)).hom u))))
       (eval₂Hom_X' (yi R t d) (yW R t d) k)).trans
       (Eq.trans ?_ (eval₂Hom_X' _ _ k).symm)
      let v:xO:=match d,k with
       | 0,0=>((1,1):xO) | 0,1=>(0,2)
       | 1,0=>(1,2) | 1,1=>(0,1)
       | 2,0=>(0,1) | 2,1=>(1,0)
       | 3,0=>(0,0) | 3,1=>(1,1)
      have k6:yW R t d k=xq R t d v.1 v.2:=by
       fin_cases d <;> fin_cases k <;> rfl
      refine (congrArg (fun u=>zZ (y8 (((xg R t).presheaf.map (homOfLE inf_le_right).op).hom
        ((awayToSection (xa R t) (xd R t d)).hom u)))) k6).trans ?_
      let x':=HomogeneousLocalization.Away.mk (xa R t)
       (xx R t c d) 1 (xo R t v.1 v.2*xd R t c)
       (SetLike.GradedMul.mul_mem (xN R t _ _) (xF R t c))
      have heq:(xg R t).presheaf.map (homOfLE inf_le_right).op
       ((awayToSection (xa R t) (xd R t d)).hom (xq R t d v.1 v.2)) =
       (xg R t).presheaf.map (eqToHom (ye R t c d)).op
        ((awayToSection (xa R t) (xd R t c*xd R t d)).hom x'):=by
       apply Subtype.ext;funext x
       rw[ext_iff_val];have _:x.1.asHomogeneousIdeal.toIdeal.IsPrime:=x.1.isPrime
       have hmd:xd R t d^1∈x.1.asHomogeneousIdeal.toIdeal.primeCompl :=
        x.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem x.2.2 1
       have hmcd:(xd R t c*xd R t d)^1 ∈
        x.1.asHomogeneousIdeal.toIdeal.primeCompl :=
        x.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem
         (x.1.asHomogeneousIdeal.toIdeal.primeCompl.mul_mem x.2.1 x.2.2) 1
       change Localization.mk (xo R t v.1 v.2) ⟨_,hmd⟩ =
        Localization.mk (xo R t v.1 v.2*xd R t c) ⟨_,hmcd⟩
       rw[mk_eq_mk_iff,r_iff_exists];exact ⟨1,by simp only[OneMemClass.coe_one];ring⟩
      exact (congrArg (fun z=>zZ (y8 z)) heq).trans (congrArg zZ (u3 x'))
   exact fun p=>DFunLike.congr_fun kW p
  have heq:=htr c d;dsimp only at heq;rw[dif_pos rfl,dif_neg hne.symm] at heq
  have qd0:=congrArg (fun z=>zZ (y8 z)) heq;rw[map_mul,map_mul,map_pow,map_pow,k9,qaQ,yo,u3] at qd0
  have hfc:yk R t c (xm R t c (f c))=f c :=DFunLike.congr_fun (yL R t c) (f c);rw[hfc] at qd0
  exact qd0
 have ur:∀ (c d:Fin 4) (n : ℕ) (x:xH R t) (hx:x∈xa R t (n • 2)),
  let g:=xf R t c (xd R t d);let Ag:=Away g
  let z4:IsUnit (((algebraMap (MvPolynomial (Fin 2) R) Ag).comp (xf R t c))
   (xd R t c*xd R t d)):=by
   show IsUnit (algebraMap (MvPolynomial (Fin 2) R) Ag (xf R t c (xd R t c*xd R t d)))
   rw[map_mul,xW,one_mul];exact algebraMap_isUnit g
  (IsLocalization.Away.lift (S:=Away (xd R t c*xd R t d)) (xd R t c*xd R t d) z4)
   (HomogeneousLocalization.Away.mk (xa R t) (xx R t c d) n x hx).val =
  algebraMap (MvPolynomial (Fin 2) R) Ag (xf R t c x)*(invSelf g)^n:=by
  intro c d n x hx g Ag z4
  set v:=(HomogeneousLocalization.Away.mk (xa R t) (xx R t c d) n x hx).val
  have hv:v*algebraMap _ _ ((xd R t c*xd R t d)^n)=algebraMap _ _ x:=by
   dsimp only[v];rw[HomogeneousLocalization.Away.val_mk,mk_eq_mk',mk'_spec]
  have hL:=congrArg (IsLocalization.Away.lift (xd R t c*xd R t d) z4) hv
  rw[map_mul,lift_eq,lift_eq] at hL
  have h1:((algebraMap (MvPolynomial (Fin 2) R) Ag).comp (xf R t c))
   ((xd R t c*xd R t d)^n)*(invSelf g)^n=1:=by
   show algebraMap (MvPolynomial (Fin 2) R) Ag (xf R t c _) * _ = 1
   rw[map_pow,map_mul,xW,one_mul,map_pow,← mul_pow,mul_invSelf,one_pow]
  have hL2:=congrArg (· * (invSelf g)^n) hL;rw[mul_assoc,h1,mul_one] at hL2;exact hL2
 have qa4:∀ (g:MvPolynomial (Fin 2) R) (fa fb:MvPolynomial (Fin 2) R),
  eval₂Hom (algebraMap R (Away g))
   (fun k:Fin 2=>match k with
    | 0=>algebraMap (MvPolynomial (Fin 2) R) (Away g) (MvPolynomial.X 0*g) *
       invSelf g
    | 1=>algebraMap (MvPolynomial (Fin 2) R) (Away g) 1*invSelf g) fb =
  (algebraMap (MvPolynomial (Fin 2) R) (Away g) g*(invSelf g)^3)^m *
   algebraMap (MvPolynomial (Fin 2) R) (Away g) fa →
  eval₂Hom (algebraMap R (Away g))
   ![algebraMap (MvPolynomial (Fin 2) R) (Away g) (MvPolynomial.X 0),invSelf g] fb =
  (invSelf g)^(2*m)*algebraMap (MvPolynomial (Fin 2) R) (Away g) fa:=by
  intro g fa fb h;rw[pow_mul];refine Eq.trans ?_ (h.trans ?_)
  · congr 2;funext k;fin_cases k <;>
     simp[map_mul,mul_assoc,mul_invSelf]
  · congr 1;congr 1
    calc algebraMap (MvPolynomial (Fin 2) R) (Away g) g*invSelf g^3
        = (algebraMap (MvPolynomial (Fin 2) R) (Away g) g*invSelf g) *
            invSelf g^2:=by ring
      _ = invSelf g^2:=by
            rw[mul_invSelf,one_mul]
 refine ⟨?_, ?_, ?_⟩
 · have h01:=hcd 0 1 (by omega)
   have hg:xf R t 0 (xd R t 1)=MvPolynomial.X 1:=by
    simp[xf,xd,xt,xo,xE]
   dsimp only at h01 ⊢
   have hx0:xf R t 0 (xo R t 1 2*xd R t 0) =
    MvPolynomial.X 0*xf R t 0 (xd R t 1):=by
    simp[xf,xd,xt,xo,xE]
   have hx1:xf R t 0 (xo R t 0 1*xd R t 0)=1:=by
    simp[xf,xd,xt,xo,xE]
   have hxg:xf R t 0 (xo R t 0 1^5*xd R t 1) =
    xf R t 0 (xd R t 1):=by
    simp[xf,xd,xt,xo,xE]
   have qef:=qa4 (xf R t 0 (xd R t 1)) (f 0) (f 1) (by
    refine Eq.trans ?_ (h01.trans ?_)
    · refine congrArg (fun u=>eval₂Hom _ u _) (funext fun k => ?_);fin_cases k
      · exact ((ur 0 1 1 _ _).trans (by rw[pow_one,hx0])).symm
      · exact ((ur 0 1 1 _ _).trans (by rw[pow_one,hx1])).symm
    · refine congrArg (· * _) (congrArg (· ^ m) ?_)
      exact (ur 0 1 3 _ _).trans (by dsimp[xt];rw[hxg]))
   rw[hg] at qef;exact qef
 · have h23:=hcd 2 3 (by omega)
   have hg:xf R t 2 (xd R t 3)=MvPolynomial.X 1:=by
    simp[xf,xd,xt,xo,xE]
   dsimp only at h23 ⊢
   have hx0:xf R t 2 (xo R t 0 0*xd R t 2) =
    MvPolynomial.X 0*xf R t 2 (xd R t 3):=by
    simp[xf,xd,xt,xo,xE]
   have hx1:xf R t 2 (xo R t 1 1*xd R t 2)=1:=by
    simp[xf,xd,xt,xo,xE]
   have hxg:xf R t 2 (xo R t 1 1^5*xd R t 3) =
    xf R t 2 (xd R t 3):=by
    simp[xf,xd,xt,xo,xE]
   have qfu:=qa4 (xf R t 2 (xd R t 3)) (f 2) (f 3) (by
    refine Eq.trans ?_ (h23.trans ?_)
    · refine congrArg (fun u=>eval₂Hom _ u _) (funext fun k => ?_);fin_cases k
      · exact ((ur 2 3 1 _ _).trans (by rw[pow_one,hx0])).symm
      · exact ((ur 2 3 1 _ _).trans (by rw[pow_one,hx1])).symm
    · refine congrArg (· * _) (congrArg (· ^ m) ?_)
      exact (ur 2 3 3 _ _).trans (by dsimp[xt];rw[hxg]))
   rw[hg] at qfu;exact qfu
 · have h02:=hcd 0 2 (by omega)
   have hg:xf R t 0 (xd R t 2)=MvPolynomial.X 0:=by
    simp[xf,xd,xt,xo,xE]
   dsimp only at h02 ⊢
   have hx0:xf R t 0 (xo R t 0 1*xd R t 0)=1:=by
    simp[xf,xd,xt,xo,xE]
   have hx1:xf R t 0 (xo R t 1 0*xd R t 0) = xf R t 0 (xd R t 2) *
     (-MvPolynomial.C t*MvPolynomial.X 0 - MvPolynomial.X 0^2*MvPolynomial.X 1):=by
    simp[xf,xd,xt,xo,xE]
   have hxg:xf R t 0 (xo R t 1 1^5*xd R t 2) =
    xf R t 0 (xd R t 2)^6:=by
    simp[xf,xd,xt,xo,xE];ring
   have qe9:=v4 R t m (f 0) (f 2) (xf R t 0 (xd R t 2)) (by
    refine Eq.trans ?_ (h02.trans ?_)
    · refine congrArg (fun u=>eval₂Hom _ u _) (funext fun k => ?_);fin_cases k
      · exact ((ur 0 2 1 _ _).trans (by rw[pow_one,hx0])).symm
      · exact ((ur 0 2 1 _ _).trans (by rw[pow_one,hx1])).symm
    · refine congrArg (· * _) (congrArg (· ^ m) ?_)
      exact (ur 0 2 3 _ _).trans (by dsimp[xt];rw[hxg]))
   rw[hg] at qe9;exact qe9
end SegreFamily
end A4
open A4
open BigOperators
namespace A4b
noncomputable def m2 (e₀ e₁ : ℕ):Fin 2 →₀ ℕ :=Finsupp.equivFunOnFinite.symm ![e₀,e₁]
lemma qN (e₀ e₁ : ℕ):m2 e₀ e₁ 0=e₀:=rfl
lemma qc8 (e₀ e₁ : ℕ):m2 e₀ e₁ 1=e₁:=rfl
lemma wd (a₀ a₁ b₀ b₁ : ℕ):m2 (a₀ + b₀) (a₁ + b₁)=m2 a₀ a₁ + m2 b₀ b₁:=by
 ext k;fin_cases k <;> rfl
lemma zo (s:Fin 2 →₀ ℕ):m2 (s 0) (s 1)=s:=by
 ext k;fin_cases k <;> rfl
lemma zf (R:Type*) [CommRing R] (n : ℕ) :
 (MvPolynomial.X 0:MvPolynomial (Fin 2) R)^n=MvPolynomial.monomial (m2 n 0) 1:=by
 rw[MvPolynomial.X_pow_eq_monomial];refine congrArg (fun u=>MvPolynomial.monomial u 1) ?_;ext
   k;fin_cases k <;> simp[m2]
lemma zs (R:Type*) [CommRing R] (n : ℕ) :
 (MvPolynomial.X 1:MvPolynomial (Fin 2) R)^n=MvPolynomial.monomial (m2 0 n) 1:=by
 rw[MvPolynomial.X_pow_eq_monomial];refine congrArg (fun u=>MvPolynomial.monomial u 1) ?_;ext
   k;fin_cases k <;> simp[m2]
lemma vI {R:Type*} [CommRing R] (n : ℕ) (p:MvPolynomial (Fin 2) R) (a b : ℕ) :
 ((MvPolynomial.X 0:MvPolynomial (Fin 2) R)^n*p).coeff (m2 (n+a) b) =
  p.coeff (m2 a b):=by
 rw[zf,coeff_monomial_mul',if_pos]
 · rw[one_mul];congr 1;ext k;fin_cases k <;> simp[m2]
 · intro k;fin_cases k <;> simp[m2]
lemma uC {R:Type*} [CommRing R] (n : ℕ) (p:MvPolynomial (Fin 2) R) (a b : ℕ) :
 ((MvPolynomial.X 1:MvPolynomial (Fin 2) R)^n*p).coeff (m2 a (n+b)) =
  p.coeff (m2 a b):=by
 rw[zs,coeff_monomial_mul',if_pos]
 · rw[one_mul];congr 1;ext k;fin_cases k <;> simp[m2]
 · intro k;fin_cases k <;> simp[m2]
lemma kY (R:Type*) [CommRing R] (k:Fin 2) :
 IsRegular (MvPolynomial.X k:MvPolynomial (Fin 2) R):=by
 suffices hleft:IsLeftRegular (MvPolynomial.X k:MvPolynomial (Fin 2) R) from
   ⟨hleft,hleft.right_of_commute fun _=>mul_comm _ _⟩
 intro a b hab;apply eq_of_sub_eq_zero;have hp:MvPolynomial.X k*(a - b)=0:=by
   rw[mul_sub,sub_eq_zero];exact hab
 generalize a - b=p at hp ⊢;ext s;rw[MvPolynomial.coeff_zero];fin_cases k <;> dsimp at hp
 · have h:=congrArg (MvPolynomial.coeff (m2 (1+s 0) (s 1))) hp
   rw[← pow_one (MvPolynomial.X 0),vI,MvPolynomial.coeff_zero,zo] at h;exact h
 · have h:=congrArg (MvPolynomial.coeff (m2 (s 0) (1+s 1))) hp
   rw[← pow_one (MvPolynomial.X 1),uC,MvPolynomial.coeff_zero,zo] at h;exact h
lemma vH (R:Type*) [CommRing R] (k:Fin 2) : Injective
  (algebraMap (MvPolynomial (Fin 2) R) (Away (MvPolynomial.X k:MvPolynomial (Fin 2) R))):=by
 rw[IsLocalization.injective_iff_isRegular (M:=powers (MvPolynomial.X k))];rintro ⟨_,n,rfl⟩
 exact (kY R k).pow n
lemma y7 {R:Type*} [CommRing R] (N : ℕ) (f₀ f₁:MvPolynomial (Fin 2) R)
 (h:let A:=Away (MvPolynomial.X 1:MvPolynomial (Fin 2) R)
  let u:=invSelf (MvPolynomial.X 1:MvPolynomial (Fin 2) R)
  eval₂Hom (algebraMap R A) ![algebraMap (MvPolynomial (Fin 2) R) A (MvPolynomial.X 0),u] f₁ =
  u^N*algebraMap (MvPolynomial (Fin 2) R) A f₀) :
 (∀ e j : ℕ,N < j→f₀.coeff (m2 e j)=0) ∧
 (∀ e j : ℕ,N < j→f₁.coeff (m2 e j)=0) ∧
 (∀ e j : ℕ,j≤N→f₁.coeff (m2 e j)=f₀.coeff (m2 e (N - j))):=by
 classical
 let D:=max N f₁.totalDegree;let A:=Away (MvPolynomial.X 1:MvPolynomial (Fin 2) R)
 let x1:MvPolynomial (Fin 2) R:=MvPolynomial.X 1;let u:A:=invSelf x1
 have qan:∀ a b : ℕ,b≤a→algebraMap (MvPolynomial (Fin 2) R) A x1^a*u^b=algebraMap (MvPolynomial (Fin
   2) R) A (x1^(a - b)) :=
  fun a b hba=>by
   have ha:a=(a - b)+b:=by omega
   conv_lhs=>rw[ha,pow_add,mul_assoc,← mul_pow,mul_invSelf,
    one_pow,mul_one,← map_pow]
 let lhs:MvPolynomial (Fin 2) R :=
  ∑ s∈f₁.support,MvPolynomial.C (f₁.coeff s)*MvPolynomial.X 0^(s 0)*x1^(D - s 1)
 have qag:algebraMap (MvPolynomial (Fin 2) R) A x1^D *
  eval₂Hom (algebraMap R A) ![algebraMap (MvPolynomial (Fin 2) R) A (MvPolynomial.X 0),u] f₁ =
  algebraMap (MvPolynomial (Fin 2) R) A lhs:=by
  conv_lhs=>arg 2;rw[f₁.as_sum]
  simp only[lhs,map_sum,mul_sum,map_mul,map_pow];refine sum_congr rfl fun s hs => ?_
  have hs1:s 1≤D:=by
   by_cases h0:s 1=0
   · omega
   · exact le_trans (le_trans (Finset.single_le_sum (f:=fun k=>s k) (fun _ _=>Nat.zero_le _)
      (Finsupp.mem_support_iff.mpr h0)) (MvPolynomial.le_totalDegree hs)) (le_max_right _ _)
  rw[MvPolynomial.monomial_eq,map_mul,Finsupp.prod_of_support_subset _ (Finset.subset_univ _)
   _ (fun _ _=>pow_zero _),Fin.prod_univ_two]
  simp only[map_mul,map_pow,eval₂Hom_C,eval₂Hom_X',Matrix.cons_val_zero,Matrix.cons_val_one]
  have h1:=qan D (s 1) hs1;rw[map_pow] at h1
  calc algebraMap (MvPolynomial (Fin 2) R) A x1^D *
        (algebraMap R A (f₁.coeff s) *
          (algebraMap (MvPolynomial (Fin 2) R) A (MvPolynomial.X 0)^s 0*u^s 1))
      = algebraMap R A (f₁.coeff s)*algebraMap (MvPolynomial (Fin 2) R) A (MvPolynomial.X 0)^s 0 *
          (algebraMap (MvPolynomial (Fin 2) R) A x1^D*u^s 1):=by ring
    _ = _:=by rw[h1];rfl
 have hrhs:algebraMap (MvPolynomial (Fin 2) R) A x1^D*(u^N*algebraMap (MvPolynomial (Fin 2) R) A f₀)
   =
  algebraMap (MvPolynomial (Fin 2) R) A (x1^(D - N)*f₀):=by
  rw[← mul_assoc,qan D N (le_max_left _ _),← map_mul]
 have wJ:lhs=x1^(D - N)*f₀ :=vH R 1 (by rw[← qag,← hrhs,h])
 have q7:∀ e k : ℕ,k≤D→lhs.coeff (m2 e k)=f₁.coeff (m2 e (D - k)):=by
  intro e k hk;simp only[lhs,MvPolynomial.coeff_sum]
  have qs:∀ s∈f₁.support,
   (MvPolynomial.C (f₁.coeff s)*MvPolynomial.X 0^s 0*x1^(D - s 1)).coeff (m2 e k) =
   if s=m2 e (D - k) then f₁.coeff s else 0:=fun s hs=>by
   have hs1:s 1≤D:=by
    have htd:=MvPolynomial.le_totalDegree hs
    have:s 1≤s.sum fun _ n=>n:=by
     rw[Finsupp.sum_of_support_subset s (Finset.subset_univ _) _ (fun _ _=>rfl),
      Fin.sum_univ_two];omega
    exact le_trans (le_trans this htd) (le_max_right _ _)
   rw[zf,zs,mul_assoc,MvPolynomial.monomial_mul,one_mul,← wd,
    add_zero,zero_add,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_monomial]
   by_cases heq:m2 (s 0) (D - s 1)=m2 e k
   · have h0:s 0=e:=congrArg (· 0) heq
     have h1:D - s 1=k:=congrArg (· 1) heq
     have qbE:s=m2 e (D - k):=by
      ext i;fin_cases i <;> [exact h0;(show s 1=D - k;omega)]
     rw[if_pos heq,if_pos qbE,mul_one]
   · have qeh:s≠m2 e (D - k):=fun qbE=>heq (by
      rw[qbE];ext i;fin_cases i <;> [rfl;(show D - (D - k)=k;omega)])
     rw[if_neg heq,if_neg qeh,mul_zero]
  rw[sum_congr rfl qs];by_cases zh:m2 e (D - k)∈f₁.support
  · rw[Finset.sum_ite_eq' f₁.support _ f₁.coeff,if_pos zh]
  · rw[Finset.sum_ite_eq' f₁.support _ f₁.coeff,if_neg zh]
    exact (MvPolynomial.notMem_support_iff.mp zh).symm
 refine ⟨?_, ?_, ?_⟩
 · intro e j hj
   have hDN:D - N+j=(D - N)+j:=rfl;have hc:=congrArg (MvPolynomial.coeff (m2 e ((D - N)+j))) wJ
   rw[uC] at hc;by_cases hle:(D - N)+j≤D
   · omega
   ·
    rw[← hc];simp only[lhs,MvPolynomial.coeff_sum];refine sum_eq_zero fun s _ => ?_
    rw[zf,zs,mul_assoc,MvPolynomial.monomial_mul,one_mul,← wd,
     add_zero,zero_add,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_monomial,if_neg,
     mul_zero]
    intro heq;have h1:D - s 1=(D - N)+j:=congrArg (· 1) heq;omega
 · intro e j hj
   by_cases hjD:j≤D
   · have hk:D - j < D - N:=by omega
     have hc:=congrArg (MvPolynomial.coeff (m2 e (D - j))) wJ
     rw[q7 e (D - j) (by omega),show D - (D - j)=j by omega] at hc
     rw[hc,zs,coeff_monomial_mul',if_neg];intro hall;have:=hall 1;simp only[qc8] at this;omega
   · by_contra hne
     have htd:=MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
     have:j≤(m2 e j).sum fun _ n=>n:=by
      rw[Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _=>rfl),
       Fin.sum_univ_two];show j≤e+j;omega
     have:j≤D:=le_trans (le_trans this htd) (le_max_right _ _)
     omega
 · intro e j hj
   have hN:N≤D:=le_max_left _ _;have hc:=congrArg (MvPolynomial.coeff (m2 e (D - j))) wJ
   rw[q7 e (D - j) (by omega),show D - (D - j)=j by omega,
    show D - j=(D - N)+(N - j) by omega,uC] at hc
   exact hc
lemma zQ {R:Type*} [CommRing R] (t:R) (m : ℕ) (f₀ f₂:MvPolynomial (Fin 2) R)
 (hf₂_deg:∀ d i : ℕ,2*m < i→f₂.coeff (m2 d i)=0)
 (h:let A:=Away (MvPolynomial.X 0:MvPolynomial (Fin 2) R)
  let x:=algebraMap (MvPolynomial (Fin 2) R) A (MvPolynomial.X 0)
  let v:=algebraMap (MvPolynomial (Fin 2) R) A (MvPolynomial.X 1)
  let vW:=invSelf (MvPolynomial.X 0:MvPolynomial (Fin 2) R)
  eval₂Hom (algebraMap R A) ![vW,-(algebraMap R A t)*x - x^2*v] f₂ =
  x^(3*m)*algebraMap (MvPolynomial (Fin 2) R) A f₀) :
 (∀ j≤2*m, ∀ e : ℕ,e < 3*m →∑ i∈Icc j (2*m),(if i+j≥e then
    ((Nat.choose i j:R)*(-t)^(i - j)*f₂.coeff (m2 (i+j - e) i))
    else 0)=0) ∧
 (∀ j≤2*m, ∀ e : ℕ,(-1:R)^j*f₀.coeff (m2 e j) = ∑ i∈Icc j (2*m),(if i+j≥3*m+e then
    ((Nat.choose i j:R)*(-t)^(i - j)*f₂.coeff (m2 (i+j - (3*m+e)) i))
    else 0)) ∧
 (t=0→∀ j≤2*m, ∀ d : ℕ,2*j < d→f₂.coeff (m2 d j)=0) ∧
 (∀ j≤2*m, ∀ l : ℕ,1≤l →∑ i∈Icc j (2*m),(-1:R)^i*(Nat.choose i j:R)*t^(i - j) *
    (if 3*m≤ i+j+l then f₂.coeff (m2 (i+j+l - 3*m) i) else 0)=0):=by
 classical
 let D:=f₂.totalDegree;let x0:MvPolynomial (Fin 2) R:=MvPolynomial.X 0
 let x1:MvPolynomial (Fin 2) R:=MvPolynomial.X 1;let A:=Away x0;let vW:A:=invSelf x0
 have qa:∀ d i : ℕ,f₂.coeff (m2 d i)≠0→d≤D:=fun d i hne=>by
  have htd:=MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
  have:d≤(m2 d i).sum fun _ n=>n:=by
   rw[Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _=>rfl),
    Fin.sum_univ_two];show d≤d+i;omega
  exact le_trans this htd
 have hf₂_eq:f₂ = ∑ i∈range (2*m+1), ∑ d∈range (D+1),
  MvPolynomial.C (f₂.coeff (m2 d i))*x0^d*x1^i:=by
  ext s;simp only[MvPolynomial.coeff_sum]
  conv_rhs =>
   arg 2;ext i;arg 2;ext d
   rw[zf,zs,mul_assoc,MvPolynomial.monomial_mul,one_mul,← wd,
    add_zero,zero_add,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_monomial,mul_ite,
    mul_one,mul_zero]
  by_cases hi:s 1≤2*m
  · by_cases hd:s 0≤D
    · rw[Finset.sum_eq_single (s 1)]
      · rw[Finset.sum_eq_single (s 0)]
        · rw[if_pos (zo s),zo]
        · intro d _ hds;rw[if_neg fun heq=>hds (congrArg (· 0) heq)]
        · intro h0;exact absurd (mem_range.mpr (by omega)) h0
      · intro i _ his
        exact sum_eq_zero fun d _=>if_neg fun heq=>his (congrArg (· 1) heq)
      · intro h0;exact absurd (mem_range.mpr (by omega)) h0
    · symm;refine (sum_eq_zero fun i _=>sum_eq_zero fun d hd' =>if_neg fun heq => ?_).trans ?_
      · have:d=s 0:=congrArg (· 0) heq;rw[mem_range] at hd';omega
      · by_contra hne;rw[← zo s] at hne;exact hd (qa _ _ (Ne.symm hne))
  · symm;refine (sum_eq_zero fun i hi'=>sum_eq_zero fun d _ =>if_neg fun heq => ?_).trans ?_
    · have:i=s 1:=congrArg (· 1) heq;rw[mem_range] at hi';omega
    · rw[← zo s];exact (hf₂_deg (s 0) (s 1) (by omega)).symm
 let lhs:MvPolynomial (Fin 2) R :=
  ∑ i∈range (2*m+1), ∑ d∈range (D+1),MvPolynomial.C (f₂.coeff (m2 d i))*x0^(D - d) *
    (-MvPolynomial.C t*x0 - x0^2*x1)^i
 have qag:algebraMap (MvPolynomial (Fin 2) R) A x0^D * eval₂Hom (algebraMap R A)
   ![vW,-(algebraMap R A t)*algebraMap (MvPolynomial (Fin 2) R) A x0 -
    algebraMap (MvPolynomial (Fin 2) R) A x0^2*algebraMap (MvPolynomial (Fin 2) R) A x1] f₂ =
  algebraMap (MvPolynomial (Fin 2) R) A lhs:=by
  conv_lhs=>arg 2;rw[hf₂_eq]
  simp only[lhs,map_sum,mul_sum,map_mul,map_pow,map_sub,map_neg,eval₂Hom_C]
  refine sum_congr rfl fun i _=>sum_congr rfl fun d hd => ?_
  have hdle:d≤D:=Nat.lt_succ_iff.mp (mem_range.mp hd)
  have qdE:algebraMap (MvPolynomial (Fin 2) R) A x0^D*vW^d=algebraMap (MvPolynomial (Fin 2) R) A
    x0^(D - d):=by
   calc algebraMap (MvPolynomial (Fin 2) R) A x0^D*vW^d
       = algebraMap (MvPolynomial (Fin 2) R) A x0^(D - d) *
           (algebraMap (MvPolynomial (Fin 2) R) A x0*vW)^d:=by
             rw[mul_pow,← mul_assoc,← pow_add,show D - d+d=D by omega]
     _ = _:=by rw[mul_invSelf,one_pow,mul_one]
  have hC:algebraMap (MvPolynomial (Fin 2) R) A (MvPolynomial.C (f₂.coeff (m2 d i))) =
   algebraMap R A (f₂.coeff (m2 d i)):=rfl
  have hCt:algebraMap (MvPolynomial (Fin 2) R) A (MvPolynomial.C t)=algebraMap R A t:=rfl
  have hx0e:eval₂Hom (algebraMap R A)
   ![vW,-(algebraMap R A t)*algebraMap (MvPolynomial (Fin 2) R) A x0 -
    algebraMap (MvPolynomial (Fin 2) R) A x0^2 *
     algebraMap (MvPolynomial (Fin 2) R) A x1] x0=vW :=
   eval₂Hom_X' _ _ 0
  have hx1e:eval₂Hom (algebraMap R A)
   ![vW,-(algebraMap R A t)*algebraMap (MvPolynomial (Fin 2) R) A x0 -
    algebraMap (MvPolynomial (Fin 2) R) A x0^2 * algebraMap (MvPolynomial (Fin 2) R) A x1] x1 =
   -(algebraMap R A t)*algebraMap (MvPolynomial (Fin 2) R) A x0 -
    algebraMap (MvPolynomial (Fin 2) R) A x0^2 *
     algebraMap (MvPolynomial (Fin 2) R) A x1 :=
   eval₂Hom_X' _ _ 1
  rw[hx0e,hx1e,hC,hCt,← qdE];ring
 have wJ:lhs=x0^(D+3*m)*f₀:=vH R 0 (by
  rw[← qag,h,map_mul,map_pow,pow_add,mul_assoc])
 have qar:∀ j≤2*m, ∀ M : ℕ,(-1:R)^j*lhs.coeff (m2 M j) = ∑ i∈Icc j (2*m),(if D+i+j≥M then
    (Nat.choose i j:R)*(-t)^(i - j)*f₂.coeff (m2 (D+i+j - M) i)
    else 0):=by
  intro j hj M
  have qdy:∀ i : ℕ,(-MvPolynomial.C t*x0 - x0^2*x1)^i = ∑ r∈range (i+1),
    MvPolynomial.C ((Nat.choose i r:R)*(-1)^r*(-t)^(i - r)) *
     x0^(i+r)*x1^r:=fun i=>by
   have heq:-MvPolynomial.C t*x0 - x0^2*x1 =
    (-(x0^2*x1))+(MvPolynomial.C (-t)*x0):=by rw[map_neg];ring
   rw[heq,add_pow];refine sum_congr rfl fun r hr => ?_
   have hri:r≤ i:=Nat.lt_succ_iff.mp (mem_range.mp hr)
   rw[neg_pow,mul_pow,mul_pow,← pow_mul,← map_pow,← map_natCast MvPolynomial.C]
   have h1:x0^(2*r)*x0^(i - r)=x0^(i+r):=by
    rw[← pow_add];congr 1;omega
   have h2:MvPolynomial.C ((-1:R)^r)=(-1:MvPolynomial (Fin 2) R)^r:=by
    rw[map_pow,map_neg,map_one]
   simp only[map_mul,h2]
   calc (-1:MvPolynomial (Fin 2) R)^r*(x0^(2*r)*x1^r) *
         (MvPolynomial.C ((-t)^(i - r))*x0^(i - r)) *
         MvPolynomial.C (i.choose r:R)
       = MvPolynomial.C (i.choose r:R)*(-1)^r*MvPolynomial.C ((-t)^(i - r)) *
           (x0^(2*r)*x0^(i - r))*x1^r:=by ring
     _ = _:=by rw[h1]
  simp only[lhs,qdy,mul_sum,MvPolynomial.coeff_sum];simp only[← mul_sum]
  have qdM:∀ i∈range (2*m+1),(-1:R)^j*(∑ d∈range (D+1), ∑ r∈range (i+1),
    (MvPolynomial.C (f₂.coeff (m2 d i))*x0^(D - d) *
     (MvPolynomial.C ((i.choose r:R)*(-1)^r*(-t)^(i - r)) * x0^(i+r)*x1^r)).coeff (m2 (M) j)) =
   if j≤ i then (if D+i+j≥M then (i.choose j:R)*(-t)^(i - j)*f₂.coeff (m2 (D+i+j - M) i)
     else 0)
   else 0:=by
   intro i _
   have qs:∀ d∈range (D+1), ∀ r∈range (i+1),(MvPolynomial.C (f₂.coeff (m2 d i))*x0^(D - d) *
     (MvPolynomial.C ((i.choose r:R)*(-1)^r*(-t)^(i - r)) * x0^(i+r)*x1^r)).coeff (m2 (M) j) =
    if r=j∧D - d+(i+r)=M then (i.choose r:R)*(-1)^r*(-t)^(i - r)*f₂.coeff (m2 d i)
    else 0:=fun d _ r _=>by
    have wz:MvPolynomial.C (f₂.coeff (m2 d i))*x0^(D - d) *
     (MvPolynomial.C ((i.choose r:R)*(-1)^r*(-t)^(i - r)) * x0^(i+r)*x1^r) =
     MvPolynomial.C ((i.choose r:R)*(-1)^r*(-t)^(i - r)*f₂.coeff (m2 d i)) *
      (x0^(D - d+(i+r))*x1^r):=by
     rw[map_mul (MvPolynomial.C:R →+* MvPolynomial (Fin 2) R) _ (f₂.coeff (m2 d i)),pow_add];ring
    rw[wz,zf,zs,MvPolynomial.monomial_mul,one_mul,← wd,
     add_zero,zero_add,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_monomial,mul_ite,
     mul_one,mul_zero]
    by_cases hc:r=j∧D - d+(i+r)=M
    · have heq:m2 (D - d+(i+r)) r=m2 (M) j:=by
       ext u;fin_cases u <;> [exact hc.2;exact hc.1]
      rw[if_pos heq,if_pos hc]
    · rw[if_neg (fun heq=>hc ⟨congrArg (· 1) heq,congrArg (· 0) heq⟩),if_neg hc]
   have qcY:∀ d∈range (D+1),∑ r∈range (i+1),(MvPolynomial.C (f₂.coeff (m2 d i))*x0^(D - d) *
      (MvPolynomial.C ((i.choose r:R)*(-1)^r*(-t)^(i - r)) * x0^(i+r)*x1^r)).coeff (m2 (M) j) =
    if j≤ i∧D - d+(i+j)=M then (i.choose j:R)*(-1)^j*(-t)^(i - j)*f₂.coeff (m2 d i)
    else 0:=fun d hd=>by
    rw[sum_congr rfl (qs d hd)];by_cases hji:j≤ i
    · rw[Finset.sum_eq_single j]
      · by_cases he:D - d+(i+j)=M
        · rw[if_pos ⟨rfl,he⟩,if_pos ⟨hji,he⟩]
        · rw[if_neg (fun h=>he h.2),if_neg (fun h=>he h.2)]
      · intro r _ hrj;exact if_neg (fun h=>hrj h.1)
      · intro h0;exact absurd (mem_range.mpr (by omega)) h0
    · rw[if_neg (fun h=>hji h.1)]
      exact sum_eq_zero fun r hr=>if_neg fun h =>hji (by rw[mem_range] at hr;omega)
   rw[sum_congr rfl qcY];by_cases hji:j≤ i
   · rw[if_pos hji]
     by_cases hik:D+i+j≥M
     · rw[if_pos hik]
       by_cases hdD:D+i+j - M≤D
       · rw[Finset.sum_eq_single (D+i+j - M)]
         · rw[if_pos ⟨hji,by omega⟩]
           have qbt:(-1:R)^j*(-1:R)^j=1:=by
            rw[← mul_pow,neg_one_mul,neg_neg,one_pow]
           calc (-1:R)^j*((i.choose j:R)*(-1)^j*(-t)^(i - j) *
                 f₂.coeff (m2 (D+i+j - M) i))
               = ((-1:R)^j*(-1:R)^j) *
                   ((i.choose j:R)*(-t)^(i - j)*f₂.coeff (m2 (D+i+j - M) i)):=by ring
             _ = _:=by rw[qbt,one_mul]
         · intro d hd hne
           rw[mem_range] at hd;exact if_neg fun h=>hne (by omega)
         · intro h0;exact absurd (mem_range.mpr (by omega)) h0
       · have hq0:f₂.coeff (m2 (D+i+j - M) i)=0:=by
          by_contra hne;exact hdD (qa _ _ hne)
         rw[hq0,mul_zero,sum_eq_zero fun d hd=>if_neg fun h=>by
          rw[mem_range] at hd;omega,mul_zero]
     · rw[if_neg hik,sum_eq_zero fun d hd=>if_neg fun h=>by
        rw[mem_range] at hd;omega,mul_zero]
   · rw[if_neg hji,sum_eq_zero fun d _=>if_neg fun h=>hji h.1,mul_zero]
  rw[mul_sum,sum_congr rfl qdM,← Finset.sum_filter];refine sum_congr ?_ fun _ _=>rfl
  ext i;simp only[mem_filter,mem_range,mem_Icc,Nat.lt_succ_iff,and_comm]
 have kE:∀ j≤2*m, ∀ k : ℕ,(-1:R)^j*lhs.coeff (m2 (D+k) j) = ∑ i∈Icc j (2*m),(if i+j≥k then
    (Nat.choose i j:R)*(-t)^(i - j)*f₂.coeff (m2 (i+j - k) i)
    else 0):=fun j hj k=>(qar j hj (D+k)).trans
  (sum_congr rfl fun i _=>by
   by_cases hik:i+j≥k
   · rw[if_pos (by omega),if_pos hik,show D+i+j - (D+k)=i+j - k by omega]
   · rw[if_neg (by omega),if_neg hik])
 refine ⟨?_, ?_, ?_, ?_⟩
 · intro j hj e he
   rw[← kE j hj e,wJ,zf,coeff_monomial_mul',if_neg,mul_zero]
   intro hall;have:=hall 0;simp only[qN] at this;omega
 · intro j hj e
   rw[← kE j hj (3*m+e),wJ,show D+(3*m+e)=(D+3*m)+e by omega,vI]
 · intro ht0 j hj d hdj
   by_cases hdD:d≤D
   · have hlt:D - d+2*j < D+3*m:=by omega
     have hr:(x0^(D+3*m)*f₀).coeff (m2 (D - d+2*j) j)=0:=by
      rw[zf,coeff_monomial_mul',if_neg];intro hall;have:=hall 0;simp only[qN] at this;omega
     rw[← wJ] at hr
     simp only[lhs,ht0,map_zero,neg_zero,zero_mul,zero_sub,MvPolynomial.coeff_sum] at hr
     rw[Finset.sum_eq_single j] at hr
     · rw[Finset.sum_eq_single d] at hr
       · have heq:MvPolynomial.C (f₂.coeff (m2 d j))*x0^(D - d)*(-(x0^2*x1))^j =
          MvPolynomial.C ((-1:R)^j*f₂.coeff (m2 d j)) *
           (x0^(D - d+2*j)*x1^j):=by
          rw[← neg_one_mul (x0^2*x1),mul_pow,mul_pow,← pow_mul,map_mul,map_pow,
           map_neg,map_one,pow_add];ring
         rw[heq,zf,zs,MvPolynomial.monomial_mul,one_mul,← wd,add_zero,
          zero_add,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_monomial,if_pos rfl,
          mul_one] at hr
         have:=congrArg ((-1:R)^j * ·) hr
         rw[mul_zero,← mul_assoc,← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul] at this;exact this
       · intro d' hd' hne
         rw[mem_range] at hd'
         have heq:MvPolynomial.C (f₂.coeff (m2 d' j))*x0^(D - d')*(-(x0^2*x1))^j =
          MvPolynomial.C ((-1:R)^j*f₂.coeff (m2 d' j)) *
           (x0^(D - d'+2*j)*x1^j):=by
          rw[← neg_one_mul (x0^2*x1),mul_pow,mul_pow,← pow_mul,map_mul,map_pow,
           map_neg,map_one,pow_add];ring
         rw[heq,zf,zs,MvPolynomial.monomial_mul,one_mul,← wd,add_zero,
          zero_add,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_monomial,if_neg,mul_zero]
         intro h0;have:=congrArg (· 0) h0;simp only[qN] at this;omega
       · intro h0;exact absurd (mem_range.mpr (by omega)) h0
     · intro i _ hij
       refine sum_eq_zero fun d' _ => ?_
       have heq:MvPolynomial.C (f₂.coeff (m2 d' i))*x0^(D - d')*(-(x0^2*x1))^i =
        MvPolynomial.C ((-1:R)^i*f₂.coeff (m2 d' i)) *
         (x0^(D - d'+2*i)*x1^i):=by
        rw[← neg_one_mul (x0^2*x1),mul_pow,mul_pow,← pow_mul,map_mul,map_pow,
         map_neg,map_one,pow_add];ring
       rw[heq,zf,zs,MvPolynomial.monomial_mul,one_mul,← wd,add_zero,
        zero_add,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_monomial,if_neg,mul_zero]
       intro h1;exact hij (congrArg (· 1) h1)
     · intro h0;exact absurd (mem_range.mpr (by omega)) h0
   · by_contra hne;exact hdD (qa d j hne)
 · intro j hj l hl
   have qcm:∀ i∈Icc j (2*m), ∀ r:R,(-1:R)^i*(Nat.choose i j:R)*t^(i - j)*r =
    (-1:R)^j*((Nat.choose i j:R)*(-t)^(i - j)*r):=fun i hi r=>by
    have hji:j≤ i:=(mem_Icc.mp hi).1
    have h1:(-t)^(i - j)=(-1:R)^(i - j)*t^(i - j):=by
     rw[← neg_one_mul t,mul_pow]
    have h2:(-1:R)^j*(-1:R)^(i - j)=(-1:R)^i:=by
     rw[← pow_add,show j+(i - j)=i by omega]
    rw[h1]
    calc (-1:R)^i*(i.choose j:R)*t^(i - j)*r
        = ((-1:R)^j*(-1:R)^(i - j))*(i.choose j:R)*t^(i - j)*r:=by rw[h2]
      _ = _:=by ring
   refine (sum_congr rfl fun i hi=>qcm i hi _).trans ?_
   rw[← mul_sum];refine mul_eq_zero_of_right _ ?_
   by_cases hlD:l≤D+3*m
   · have h0:(-1:R)^j*lhs.coeff (m2 (D+3*m - l) j)=0:=by
      rw[wJ,zf,coeff_monomial_mul',if_neg,mul_zero]
      intro hall;have:=hall 0;simp only[qN] at this;omega
     refine Eq.trans ?_ ((qar j hj (D+3*m - l)).symm.trans h0)
     refine sum_congr rfl fun i _ => ?_
     by_cases h3:3*m≤ i+j+l
     · simp only[if_pos (show D+i+j≥D+3*m - l by omega),if_pos h3,
        show D+i+j - (D+3*m - l)=i+j+l - 3*m by omega]
     · rw[if_neg (show ¬ (D+i+j≥D+3*m - l) by omega),if_neg h3,mul_zero]
   · refine sum_eq_zero fun i _ => ?_
     split_ifs with h3
     · have hq0:f₂.coeff (m2 (i+j+l - 3*m) i)=0:=by
        by_contra hne;have:=qa _ _ hne;omega
       rw[hq0,mul_zero]
     · exact mul_zero _
abbrev yy (m : ℕ):Type :=Σ j:{j:Fin (2*m+1) // 3*m≤2*j.1},Fin (2*j.1 - 3*m+1)
lemma qv (m : ℕ) : Fintype.card (yy m) =
  ∑ j∈(range (2*m+1)).filter (fun j=>3*m≤2*j),(2*j - 3*m+1):=by
 classical
 rw[Fintype.card_sigma];simp only[Fintype.card_fin]
 have h1:(∑ x:{j:Fin (2*m+1) // 3*m≤2*j.1},(2*x.1.1 - 3*m+1)) =
  ∑ j∈(Finset.univ:Finset (Fin (2*m+1))).filter (fun j=>3*m≤2*j.1),
   (2*j.1 - 3*m+1) :=
  (Finset.sum_subtype ((Finset.univ:Finset (Fin (2*m+1))).filter (fun j=>3*m≤2*j.1))
   (fun _=>by simp) (fun j:Fin (2*m+1)=>2*j.1 - 3*m+1)).symm
 rw[h1]
 refine Finset.sum_bij (fun (j:Fin (2*m+1)) _=>j.1)
  (fun j hj=>mem_filter.mpr ⟨mem_range.mpr j.2,(mem_filter.mp hj).2⟩)
  (fun _ _ _ _ h=>Fin.ext h)
  (fun b hb =>
   let ⟨h1,h2⟩:=mem_filter.mp hb
   ⟨⟨b,mem_range.mp h1⟩,mem_filter.mpr ⟨mem_univ _,h2⟩,rfl⟩)
  (fun _ _=>rfl)
noncomputable def xL {Ω:Type*} [CommRing Ω] (m : ℕ) (a:yy m → Ω) :
 Fin 4→MvPolynomial (Fin 2) Ω
 | 0=>∑ idx:yy m,
    MvPolynomial.C ((-1 : Ω)^idx.1.1.1*a idx) *
     MvPolynomial.X 0^(2*idx.1.1.1 - 3*m - idx.2.1)*MvPolynomial.X 1^idx.1.1.1
 | 1=>∑ idx:yy m,
    MvPolynomial.C ((-1 : Ω)^idx.1.1.1*a idx) * MvPolynomial.X 0^(2*idx.1.1.1 - 3*m - idx.2.1) *
      MvPolynomial.X 1^(2*m - idx.1.1.1)
 | 2=>∑ idx:yy m,
    MvPolynomial.C (a idx)*MvPolynomial.X 0^idx.2.1*MvPolynomial.X 1^idx.1.1.1
 | 3=>∑ idx:yy m,
    MvPolynomial.C (a idx)*MvPolynomial.X 0^idx.2.1*MvPolynomial.X 1^(2*m - idx.1.1.1)
lemma z7 {Ω:Type*} [CommRing Ω] (m : ℕ) (a:yy m → Ω) :
 let f:=xL m a
 (let A:=Away (MvPolynomial.X 1:MvPolynomial (Fin 2) Ω)
  let u:=invSelf (MvPolynomial.X 1:MvPolynomial (Fin 2) Ω)
  eval₂Hom (algebraMap Ω A) ![algebraMap (MvPolynomial (Fin 2) Ω) A (MvPolynomial.X 0),u] (f 1) =
  u^(2*m)*algebraMap (MvPolynomial (Fin 2) Ω) A (f 0)) ∧
 (let A:=Away (MvPolynomial.X 1:MvPolynomial (Fin 2) Ω)
  let u:=invSelf (MvPolynomial.X 1:MvPolynomial (Fin 2) Ω)
  eval₂Hom (algebraMap Ω A) ![algebraMap (MvPolynomial (Fin 2) Ω) A (MvPolynomial.X 0),u] (f 3) =
  u^(2*m)*algebraMap (MvPolynomial (Fin 2) Ω) A (f 2)) ∧
 (let A:=Away (MvPolynomial.X 0:MvPolynomial (Fin 2) Ω)
  let x:=algebraMap (MvPolynomial (Fin 2) Ω) A (MvPolynomial.X 0)
  let v:=algebraMap (MvPolynomial (Fin 2) Ω) A (MvPolynomial.X 1)
  let vW:=invSelf (MvPolynomial.X 0:MvPolynomial (Fin 2) Ω)
  eval₂Hom (algebraMap Ω A) ![vW,-(algebraMap Ω A 0)*x - x^2*v] (f 2) =
  x^(3*m)*algebraMap (MvPolynomial (Fin 2) Ω) A (f 0)):=by
 have qcQ:∀ j : ℕ,j≤2*m →(invSelf (MvPolynomial.X 1:MvPolynomial (Fin 2) Ω))^(2*m - j) =
  (invSelf (MvPolynomial.X 1:MvPolynomial (Fin 2) Ω))^(2*m) * algebraMap (MvPolynomial (Fin 2) Ω)
    (Away (MvPolynomial.X 1:MvPolynomial (Fin 2) Ω))
    (MvPolynomial.X 1)^j:=fun j hj=>by
  set u:Away (MvPolynomial.X 1:MvPolynomial (Fin 2) Ω) :=
   invSelf (MvPolynomial.X 1:MvPolynomial (Fin 2) Ω)
  set y:=algebraMap (MvPolynomial (Fin 2) Ω)
   (Away (MvPolynomial.X 1:MvPolynomial (Fin 2) Ω)) (MvPolynomial.X 1)
  calc u^(2*m - j)=u^(2*m - j)*(y*u)^j:=by
        rw[mul_invSelf,one_pow,mul_one]
    _ = u^(2*m - j+j)*y^j:=by rw[pow_add];ring
    _ = u^(2*m)*y^j:=by rw[show 2*m - j+j=2*m by omega]
 refine ⟨?_, ?_, ?_⟩
 · simp only[xL,map_sum,mul_sum,map_mul,map_pow,eval₂Hom_C,eval₂Hom_X',Matrix.cons_val_zero,
    Matrix.cons_val_one]
   refine sum_congr rfl fun idx _ => ?_
   have hj:idx.1.1.1≤2*m:=Nat.lt_succ_iff.mp idx.1.1.2;rw[qcQ idx.1.1.1 hj]
   rw[show algebraMap (MvPolynomial (Fin 2) Ω) (Away (MvPolynomial.X 1:MvPolynomial (Fin 2) Ω))
    (MvPolynomial.C (a idx))=algebraMap Ω _ (a idx) from rfl]
   try simp only[map_neg,map_one]
   ring
 · simp only[xL,map_sum,mul_sum,map_mul,map_pow,eval₂Hom_C,eval₂Hom_X',Matrix.cons_val_zero,
    Matrix.cons_val_one]
   refine sum_congr rfl fun idx _ => ?_
   have hj:idx.1.1.1≤2*m:=Nat.lt_succ_iff.mp idx.1.1.2;rw[qcQ idx.1.1.1 hj]
   rw[show algebraMap (MvPolynomial (Fin 2) Ω) (Away (MvPolynomial.X 1:MvPolynomial (Fin 2) Ω))
    (MvPolynomial.C (a idx))=algebraMap Ω _ (a idx) from rfl]
   try simp only[map_neg,map_one]
   ring
 · simp only[xL,map_zero,neg_zero,zero_mul,zero_sub,map_sum,mul_sum,
    map_mul,map_pow,eval₂Hom_C,eval₂Hom_X',Matrix.cons_val_zero,
    Matrix.cons_val_one]
   refine sum_congr rfl fun idx _ => ?_
   let A:=Away (MvPolynomial.X 0:MvPolynomial (Fin 2) Ω)
   let x:A:=algebraMap (MvPolynomial (Fin 2) Ω) A (MvPolynomial.X 0)
   let v:A:=algebraMap (MvPolynomial (Fin 2) Ω) A (MvPolynomial.X 1)
   let vW:A:=invSelf (MvPolynomial.X 0:MvPolynomial (Fin 2) Ω);have hj:3*m≤2*idx.1.1.1:=idx.1.2
   have hd:idx.2.1≤2*idx.1.1.1 - 3*m:=Nat.lt_succ_iff.mp idx.2.2
   have hneg:(-(x^2*v))^idx.1.1.1 =
    (-1:A)^idx.1.1.1*x^(2*idx.1.1.1)*v^idx.1.1.1:=by
    rw[← neg_one_mul,mul_pow,mul_pow,← pow_mul,mul_assoc]
   have qcM:vW^idx.2.1*x^(2*idx.1.1.1) =
    x^(3*m)*x^(2*idx.1.1.1 - 3*m - idx.2.1):=by
    calc vW^idx.2.1*x^(2*idx.1.1.1)
        = x^(3*m+(2*idx.1.1.1 - 3*m - idx.2.1))*(x*vW)^idx.2.1:=by
            rw[mul_pow,mul_comm (vW ^ _),← mul_assoc,← pow_add,
              show 3*m+(2*idx.1.1.1 - 3*m - idx.2.1)+idx.2.1=2*idx.1.1.1 by omega]
      _ = _:=by rw[mul_invSelf,one_pow,mul_one,pow_add]
   rw[hneg,show algebraMap (MvPolynomial (Fin 2) Ω) A (MvPolynomial.C (a idx)) =
    algebraMap Ω A (a idx) from rfl];simp only[map_neg,map_one]
   dsimp only[x,v] at qcM ⊢
   calc algebraMap Ω A (a idx)*vW^idx.2.1 *
         ((-1:A)^idx.1.1.1*x^(2*idx.1.1.1)*v^idx.1.1.1)
       = algebraMap Ω A (a idx)*(-1:A)^idx.1.1.1 *
           (vW^idx.2.1*x^(2*idx.1.1.1))*v^idx.1.1.1:=by ring
     _ = _:=by rw[qcM];ring
lemma up {Ω:Type*} [CommRing Ω] (m : ℕ) (a:yy m → Ω) (idx:yy m) :
 (xL m a 2).coeff (m2 idx.2.1 idx.1.1.1)=a idx:=by
 simp only[xL,MvPolynomial.coeff_sum];rw[Finset.sum_eq_single idx]
 · rw[zf,zs,mul_assoc,MvPolynomial.monomial_mul,one_mul,← wd,
    add_zero,zero_add,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_monomial,if_pos rfl,
    mul_one]
 · intro idx' _ hne
   rw[zf,zs,mul_assoc,MvPolynomial.monomial_mul,one_mul,← wd,
    add_zero,zero_add,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_monomial,if_neg,mul_zero]
   intro heq;apply hne;rcases idx with ⟨⟨j,hj⟩,d⟩;rcases idx' with ⟨⟨j',hj'⟩,d'⟩
   have h1:j'=j:=Fin.ext (congrArg (· 1) heq);subst h1;have h0:d'=d:=Fin.ext (congrArg (· 0) heq)
   subst h0;rfl
 · intro h0;exact absurd (mem_univ idx) h0
lemma uE {Ω:Type*} [CommRing Ω] (m : ℕ) (f:Fin 4→MvPolynomial (Fin 2) Ω)
 (h01:let A:=Away (MvPolynomial.X 1:MvPolynomial (Fin 2) Ω)
  let u:=invSelf (MvPolynomial.X 1:MvPolynomial (Fin 2) Ω)
  eval₂Hom (algebraMap Ω A) ![algebraMap (MvPolynomial (Fin 2) Ω) A (MvPolynomial.X 0),u] (f 1) =
  u^(2*m)*algebraMap (MvPolynomial (Fin 2) Ω) A (f 0))
 (h23:let A:=Away (MvPolynomial.X 1:MvPolynomial (Fin 2) Ω)
  let u:=invSelf (MvPolynomial.X 1:MvPolynomial (Fin 2) Ω)
  eval₂Hom (algebraMap Ω A) ![algebraMap (MvPolynomial (Fin 2) Ω) A (MvPolynomial.X 0),u] (f 3) =
  u^(2*m)*algebraMap (MvPolynomial (Fin 2) Ω) A (f 2))
 (h02:let A:=Away (MvPolynomial.X 0:MvPolynomial (Fin 2) Ω)
  let x:=algebraMap (MvPolynomial (Fin 2) Ω) A (MvPolynomial.X 0)
  let v:=algebraMap (MvPolynomial (Fin 2) Ω) A (MvPolynomial.X 1)
  let vW:=invSelf (MvPolynomial.X 0:MvPolynomial (Fin 2) Ω)
  eval₂Hom (algebraMap Ω A) ![vW,-(algebraMap Ω A 0)*x - x^2*v] (f 2) =
  x^(3*m)*algebraMap (MvPolynomial (Fin 2) Ω) A (f 0)) :
 f=xL m (fun idx=>(f 2).coeff (m2 idx.2.1 idx.1.1.1)):=by
 obtain ⟨qb,qe,qW⟩:=y7 (2*m) (f 0) (f 1) h01;obtain ⟨v7,w3,q4⟩:=y7 (2*m) (f 2) (f 3) h23
 obtain ⟨q5,kH,hbig,_⟩:=zQ (0 : Ω) m (f 0) (f 2) v7 h02
 let a:yy m → Ω:=fun idx=>(f 2).coeff (m2 idx.2.1 idx.1.1.1);have qbo:=z7 m a
 obtain ⟨qcl,qcn,qc7⟩:=y7 (2*m) _ _ qbo.1;obtain ⟨qaz,qb0,qdY⟩:=y7 (2*m) _ _ qbo.2.1
 obtain ⟨qec,qdf,qeb,_⟩:=zQ (0 : Ω) m _ _ qaz qbo.2.2
 have kn:∀ (g₂:MvPolynomial (Fin 2) Ω) (j : ℕ),j≤2*m→∀ (k : ℕ),∑ i∈Icc j (2*m),
   (if i+j≥k then (i.choose j : Ω)*(-(0 : Ω))^(i - j)*g₂.coeff (m2 (i+j - k) i)
    else 0) =
  if 2*j≥k then g₂.coeff (m2 (2*j - k) j) else 0:=fun g₂ j hj k=>by
  rw[Finset.sum_eq_single j]
  · simp[two_mul]
  · intro i hi hij
    have hji:j < i:=lt_of_le_of_ne (mem_Icc.mp hi).1 hij.symm
    rw[neg_zero,zero_pow (by omega),mul_zero,zero_mul,ite_self]
  · intro h0;exact absurd (mem_Icc.mpr ⟨le_rfl,hj⟩) h0
 have qd5:f 2=xL m a 2:=by
  ext s;rw[← zo s];by_cases hj:s 1≤2*m
  · by_cases h3:3*m≤2*s 1∧s 0≤2*s 1 - 3*m
    · let idx:yy m:=⟨⟨⟨s 1,by omega⟩,h3.1⟩,⟨s 0,Nat.lt_succ_of_le h3.2⟩⟩
      exact (up m a idx).symm
    · by_cases hle:s 0≤2*s 1
      · have qfn:2*s 1 - s 0 < 3*m:=by
         by_cases h3a:3*m≤2*s 1
         · have:¬ s 0≤2*s 1 - 3*m:=fun h3b=>h3 ⟨h3a,h3b⟩;omega
         · omega
        have hv1:=q5 (s 1) hj (2*s 1 - s 0) qfn;have hv2:=qec (s 1) hj (2*s 1 - s 0) qfn
        rw[kn (f 2) (s 1) hj,if_pos (by omega),
         show 2*s 1 - (2*s 1 - s 0)=s 0 by omega] at hv1
        rw[kn _ (s 1) hj,if_pos (by omega),
         show 2*s 1 - (2*s 1 - s 0)=s 0 by omega] at hv2
        rw[hv1,hv2]
      · rw[hbig rfl (s 1) hj (s 0) (by omega),qeb rfl (s 1) hj (s 0) (by omega)]
  · rw[v7 _ _ (by omega),qaz _ _ (by omega)]
 have qek:f 0=xL m a 0:=by
  ext s;rw[← zo s];by_cases hj:s 1≤2*m
  · have h1:=kH (s 1) hj (s 0)
    have h2:=qdf (s 1) hj (s 0);rw[qd5,← h2] at h1
    calc (f 0).coeff (m2 (s 0) (s 1))
        = (-1 : Ω)^s 1*((-1 : Ω)^s 1*(f 0).coeff (m2 (s 0) (s 1))):=by
            rw[← mul_assoc,← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul]
      _ = (-1 : Ω)^s 1*((-1 : Ω)^s 1*(xL m a 0).coeff (m2 (s 0) (s 1))):=by
            rw[h1]
      _ = (xL m a 0).coeff (m2 (s 0) (s 1)):=by
            rw[← mul_assoc,← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul]
  · rw[qb _ _ (by omega),qcl _ _ (by omega)]
 ext c:1;fin_cases c <;> dsimp
 · exact qek
 · ext s;rw[← zo s];by_cases hj:s 1≤2*m
   · rw[qW _ _ hj,qc7 _ _ hj,qek]
   · rw[qe _ _ (by omega),qcn _ _ (by omega)]
 · exact qd5
 · ext s;rw[← zo s];by_cases hj:s 1≤2*m
   · rw[q4 _ _ hj,qdY _ _ hj,qd5]
   · rw[w3 _ _ (by omega),qb0 _ _ (by omega)]
end A4b
open A4b
open AlgebraicGeometry CategoryTheory Limits Opposite BigOperators
open OMA.S_mo_212651
namespace A5
lemma diag_fst' {C:Type*} [Category* C] [HasBinaryProducts C] (A:C) :
 Limits.diag A≫Limits.prod.fst = 𝟙 A :=
 Limits.prod.lift_fst (𝟙 A) (𝟙 A)
lemma diag_snd' {C:Type*} [Category* C] [HasBinaryProducts C] (A:C) :
 Limits.diag A≫Limits.prod.snd = 𝟙 A :=
 Limits.prod.lift_snd (𝟙 A) (𝟙 A)
lemma ya {X Y Z:Scheme.{0}} (f:X⟶Y) (g:Y⟶Z) (fg:X⟶Z)
 (hfg:f≫g=fg) (U:Z.Opens) (V:Y.Opens) (W:X.Opens)
 (h₁:V≤g ⁻¹ᵁ U) (h₂:W≤f ⁻¹ᵁ V) (h₃:W≤fg ⁻¹ᵁ U) (s : Γ(Z,U)) :
 (f.appLE V W h₂).hom ((g.appLE U V h₁).hom s)=(fg.appLE U W h₃).hom s:=by
 subst hfg;exact congrArg (fun φ => φ.hom s) (Scheme.Hom.appLE_comp_appLE f g U V W h₁ h₂)
lemma yM {X Y:Scheme.{0}} (f:X⟶Y) (U U':Y.Opens) (V V':X.Opens) (hU:U'≤U) (hV:V'≤V)
 (h₁:V≤f ⁻¹ᵁ U) (h₂:V'≤f ⁻¹ᵁ U') (s : Γ(Y,U)) :
 (X.presheaf.map (homOfLE hV).op).hom ((f.appLE U V h₁).hom s) =
  (f.appLE U' V' h₂).hom ((Y.presheaf.map (homOfLE hU).op).hom s) :=
 congrArg (fun φ : Γ(Y,U) ⟶ Γ(X,V') => φ.hom s) ((Scheme.Hom.appLE_map f h₁ (homOfLE hV).op).trans
   (Scheme.Hom.map_appLE f h₂ (homOfLE hU).op).symm)
lemma kk:Scheme.etaleTopology≤Scheme.fppfTopology:=by
 change (Scheme.precoverage @Etale).toGrothendieck≤Scheme.fppfPrecoverage.toGrothendieck
 refine Precoverage.toGrothendieck_mono fun S R hR => ?_
 refine ⟨hR.1,fun {Y} f hf => ?_⟩
 have _:Etale f:=hR.2 hf;exact ⟨inferInstance,inferInstance⟩
noncomputable def x7 (Y:Scheme.{0}) :
 Γ(Y, ⊤) ≃ (Y⟶Spec (.of (Polynomial ℤ))) :=
 let e1 : Γ(Y, ⊤) ≃ (CommRingCat.of (Polynomial ℤ) ⟶ Γ(Y, ⊤)) :=
  { toFun:=fun s=>ofHom (Polynomial.eval₂RingHom (Int.castRingHom _) s)
    invFun:=fun φ => φ.hom Polynomial.X
    left_inv:=fun s=>by
     show (Polynomial.eval₂RingHom (Int.castRingHom _) s) Polynomial.X=s
     exact Polynomial.eval₂_X _ s
    right_inv:=fun φ=>hom_ext (Polynomial.ringHom_ext'
     (RingHom.ext fun n=>(map_intCast _ n).trans (map_intCast φ.hom n).symm)
     (Polynomial.eval₂_X _ _)) }
 let e2:(CommRingCat.of (Polynomial ℤ) ⟶ Γ(Y, ⊤)) ≃ (Y⟶Spec (.of (Polynomial ℤ))) :=
  { toFun:=fun φ=>Y.toSpecΓ ≫ Spec.map φ
    invFun:=fun g=>(ΓSpecIso (.of (Polynomial ℤ))).inv≫g.appTop
    left_inv:=fun φ=>by
     dsimp only
     rw[comp_appTop,← assoc,← ΓSpecIso_inv_naturality,
      assoc,Scheme.toSpecΓ_appTop,Iso.inv_hom_id,comp_id]
    right_inv:=fun g=>by
     dsimp only;rw[Spec.map_comp,← Scheme.toSpecΓ_naturality_assoc g];simp }
 e1.trans e2
lemma yV {Y Z:Scheme.{0}} (g:Y⟶Z) (s : Γ(Z, ⊤)) :
 g≫x7 Z s=x7 Y (g.appTop.hom s):=by
 dsimp only[x7,Equiv.trans_apply,Equiv.coe_fn_mk]
 rw[Scheme.toSpecΓ_naturality_assoc g,← Spec.map_comp];congr 2;apply hom_ext
 refine Polynomial.ringHom_ext' (RingHom.ext fun n => ?_) ?_
 · simp only[CommRingCat.hom_comp,CommRingCat.hom_ofHom,RingHom.comp_apply,
    Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C]
   exact map_intCast g.appTop.hom n
 · simp only[CommRingCat.hom_comp,CommRingCat.hom_ofHom,RingHom.comp_apply,
    Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X]
lemma wX {T:Scheme.{0}} (R:Presieve T) (het:∀ ⦃V:Scheme.{0}⦄ (g:V⟶T),R g→Etale g)
 (hsurj:∀ x:T, ∃ (V:Scheme.{0}) (g:V⟶T),R g∧x∈Set.range g.base)
 (sf:∀ ⦃V:Scheme.{0}⦄ (g:V⟶T),R g → Γ(V, ⊤))
 (hcomp:∀ ⦃V₁ V₂ W:Scheme.{0}⦄ (g₁:V₁ ⟶ T) (g₂:V₂ ⟶ T) (h₁:W⟶V₁) (h₂:W⟶V₂) (hg₁:R g₁) (hg₂:R g₂),
  h₁ ≫ g₁ = h₂ ≫ g₂ → h₁.appTop.hom (sf g₁ hg₁)=h₂.appTop.hom (sf g₂ hg₂)) :
 ∃! s : Γ(T, ⊤), ∀ ⦃V:Scheme.{0}⦄ (g:V⟶T) (hg:R g),g.appTop.hom s=sf g hg:=by
 have qbS:Presieve.IsSheaf Scheme.fppfTopology
  (yoneda.obj (Spec (.of (Polynomial ℤ)))) :=
  GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
 have qdD:Presieve.IsSheaf Scheme.etaleTopology
  (yoneda.obj (Spec (.of (Polynomial ℤ)))):=fun E S hS =>
  qbS S (kk E hS)
 have zh:Sieve.generate R∈Scheme.etaleTopology T:=by
  have w1:R∈(Scheme.precoverage @Etale).coverings T :=
   ⟨fun x=>let ⟨V,g,hg,hx⟩:=hsurj x;⟨V,Scheme.forget.map g,Presieve.map.of hg,hx⟩,
    fun {_} g hg=>het g hg⟩
  exact Precoverage.generate_mem_toGrothendieck w1
 let qbf:Presieve.FamilyOfElements (yoneda.obj (Spec (.of (Polynomial ℤ)))) R :=
  fun V g hg=>x7 V (sf g hg)
 have qaS:qbf.Compatible:=fun Y₁ Y₂ Z h₁ h₂ g₁ g₂ hg₁ hg₂ heq=>by
  change h₁ ≫ x7 Y₁ (sf g₁ hg₁)=h₂ ≫ x7 Y₂ (sf g₂ hg₂);rw[yV,yV,hcomp g₁ g₂ h₁ h₂ hg₁ hg₂ heq]
 have kN:Presieve.IsSheafFor (yoneda.obj (Spec (.of (Polynomial ℤ)))) R :=
  (Presieve.isSheafFor_iff_generate R).mpr (qdD (Sieve.generate R) zh)
 obtain ⟨φ,hφ,yz⟩:=kN qbf qaS;refine ⟨(x7 T).symm φ,fun V g hg => ?_,fun s' hs' => ?_⟩
 · apply (x7 V).injective
   rw[← yV,apply_symm_apply];exact hφ g hg
 · apply (x7 T).injective
   rw[apply_symm_apply]
   exact yz (x7 T s') fun V g hg=>by
    change g≫x7 T s'=x7 V (sf g hg);rw[yV,hs' g hg]
lemma vm {T:Scheme.{0}} (O:T.Opens) (R:Presieve T) (het:∀ ⦃V:Scheme.{0}⦄ (g:V⟶T),R g→Etale g)
 (hsurj:∀ x:T, ∃ (V:Scheme.{0}) (g:V⟶T),R g∧x∈Set.range g.base)
 (sf:∀ ⦃V:Scheme.{0}⦄ (g:V⟶T),R g → Γ(V,g ⁻¹ᵁ O))
 (hcomp:∀ ⦃V₁ V₂ W:Scheme.{0}⦄ (g₁:V₁ ⟶ T) (g₂:V₂ ⟶ T)
  (h₁:W⟶V₁) (h₂:W⟶V₂) (hg₁:R g₁) (hg₂:R g₂) (heq:h₁ ≫ g₁ = h₂ ≫ g₂),
  h₁.appLE (g₁ ⁻¹ᵁ O) ((h₁ ≫ g₁) ⁻¹ᵁ O) le_rfl (sf g₁ hg₁) =
   h₂.appLE (g₂ ⁻¹ᵁ O) ((h₁ ≫ g₁) ⁻¹ᵁ O) (by rw[heq];rfl) (sf g₂ hg₂)) :
 ∃! s : Γ(T,O), ∀ ⦃V:Scheme.{0}⦄ (g:V⟶T) (hg:R g),
  g.appLE O (g ⁻¹ᵁ O) le_rfl s=sf g hg:=by
 let vR:∀ {X:Scheme.{0}} (U:X.Opens), Γ(X,U) ≃+* Γ(U, ⊤) :=
  fun {X} U=>(U.topIso).commRingCatIsoToRingEquiv.symm
 have wr:∀ {X Y:Scheme.{0}} (f:X⟶Y) (U:Y.Opens) (s : Γ(Y,U)),
  (f ∣_ U).appTop.hom (vR U s)=vR (f ⁻¹ᵁ U) (f.appLE U (f ⁻¹ᵁ U) le_rfl s):=by
  intro X Y f U s
  change (U.topIso.inv≫(f ∣_ U).appTop).hom s =
   (f.appLE U (f ⁻¹ᵁ U) le_rfl≫(f ⁻¹ᵁ U).topIso.inv).hom s
  have h1:U.topIso.inv≫(f ∣_ U).appTop =
   f.appLE U (f ⁻¹ᵁ U) le_rfl≫(f ⁻¹ᵁ U).topIso.inv:=by
   rw[Scheme.Hom.appTop,morphismRestrict_app',topIso_inv,topIso_inv]
   exact (f.map_appLE _ _).trans (f.appLE_map _ _).symm
  exact congrArg (fun φ : Γ(Y,U) ⟶ Γ(f ⁻¹ᵁ U, ⊤) => φ.hom s) h1
 let RO':Presieve (O:Scheme.{0}):=fun U k =>
  ∃ (V:Scheme.{0}) (g:V⟶T) (hg:R g) (e:(↑(g ⁻¹ᵁ O):Scheme.{0})=U),eqToHom e.symm≫(g ∣_ O)=k
 have qbq:∀ {U:Scheme.{0}} {k:U⟶(O:Scheme.{0})}
  (V₁:Scheme.{0}) (g₁:V₁ ⟶ T) (hg₁:R g₁) (e₁:(↑(g₁ ⁻¹ᵁ O):Scheme.{0})=U)
  (hk₁:eqToHom e₁.symm≫(g₁ ∣_ O)=k)
  (V₂:Scheme.{0}) (g₂:V₂ ⟶ T) (hg₂:R g₂) (e₂:(↑(g₂ ⁻¹ᵁ O):Scheme.{0})=U)
  (hk₂:eqToHom e₂.symm≫(g₂ ∣_ O)=k),
  (eqToHom e₁.symm).appTop.hom (vR (g₁ ⁻¹ᵁ O) (sf g₁ hg₁)) =
   (eqToHom e₂.symm).appTop.hom (vR (g₂ ⁻¹ᵁ O) (sf g₂ hg₂)):=by
  intro U k V₁ g₁ hg₁ e₁ hk₁ V₂ g₂ hg₂ e₂ hk₂;let h₁:U⟶V₁:=eqToHom e₁.symm≫(g₁ ⁻¹ᵁ O).ι
  let h₂:U⟶V₂:=eqToHom e₂.symm≫(g₂ ⁻¹ᵁ O).ι
  have heq:h₁ ≫ g₁ = h₂ ≫ g₂:=by
   dsimp only[h₁,h₂]
   rw[assoc,← morphismRestrict_ι,← assoc,hk₁,assoc,← morphismRestrict_ι,← assoc,hk₂]
  have hc:=hcomp g₁ g₂ h₁ h₂ hg₁ hg₂ heq
  have hpull:∀ (V:Scheme.{0}) (g:V⟶T) (e:(↑(g ⁻¹ᵁ O):Scheme.{0})=U)
   (U':U.Opens) (hle:U'≤(eqToHom e.symm≫(g ⁻¹ᵁ O).ι) ⁻¹ᵁ (g ⁻¹ᵁ O))
   (hU':U'=⊤) (x : Γ(V,g ⁻¹ᵁ O)),
   (U.presheaf.map (eqToHom hU'.symm).op).hom
    ((eqToHom e.symm≫(g ⁻¹ᵁ O).ι).appLE (g ⁻¹ᵁ O) U' hle x) =
   (eqToHom e.symm).appTop.hom (vR (g ⁻¹ᵁ O) x):=by
   intro V g e U' hle hU' x;subst e;subst hU'
   simp only[eqToHom_refl,op_id,CategoryTheory.Functor.map_id,id_comp,id_appTop,vR]
   have h1:(eqToHom (rfl:(↑(g ⁻¹ᵁ O):Scheme.{0}) = ↑(g ⁻¹ᵁ O))≫(g ⁻¹ᵁ O).ι).appLE
    (g ⁻¹ᵁ O) ⊤ hle=(g ⁻¹ᵁ O).topIso.inv:=by
    have qaF:(⊤:(g ⁻¹ᵁ O:Scheme.{0}).Opens)≤(g ⁻¹ᵁ O).ι ⁻¹ᵁ (g ⁻¹ᵁ O) :=fun y _=>y.2
    have ha:(eqToHom (rfl:(↑(g ⁻¹ᵁ O):Scheme.{0}) = ↑(g ⁻¹ᵁ O))≫(g ⁻¹ᵁ O).ι).appLE
     (g ⁻¹ᵁ O) ⊤ hle=(g ⁻¹ᵁ O).ι.appLE (g ⁻¹ᵁ O) ⊤ qaF:=by congr 1
    exact ha.trans ((Scheme.Opens.ι_appLE (g ⁻¹ᵁ O) (g ⁻¹ᵁ O) ⊤ qaF).trans (by rw[topIso_inv];rfl))
   exact congrArg (fun φ : Γ(V,g ⁻¹ᵁ O) ⟶ Γ(g ⁻¹ᵁ O, ⊤) => φ.hom x) h1
  have htop:(h₁ ≫ g₁) ⁻¹ᵁ O=⊤:=top_le_iff.mp fun u _=>by
   show (h₁ ≫ g₁).base u∈O
   have:h₁ ≫ g₁ = k≫O.ι:=by
    dsimp only[h₁];rw[assoc,← morphismRestrict_ι,← assoc,hk₁]
   rw[this];exact (k.base u).2
  rw[← hpull V₁ g₁ e₁ ((h₁ ≫ g₁) ⁻¹ᵁ O) le_rfl htop,
   ← hpull V₂ g₂ e₂ ((h₁ ≫ g₁) ⁻¹ᵁ O) (by rw[heq];rfl) htop,hc]
 have qca:∀ ⦃U:Scheme.{0}⦄ (k:U⟶(O:Scheme.{0})),RO' k→Etale k:=by
  rintro U _ ⟨V,g,hg,rfl,rfl⟩
  have _:Etale g:=het g hg;simp only[eqToHom_refl,id_comp];infer_instance
 have qaL:∀ y:(O:Scheme.{0}),
  ∃ (U:Scheme.{0}) (k:U⟶(O:Scheme.{0})),RO' k∧y∈Set.range k.base:=by
  intro y;obtain ⟨V,g,hg,v,hv⟩:=hsurj y.1;have hvO:v∈g ⁻¹ᵁ O:=by show g.base v∈O;rw[hv];exact y.2
  refine ⟨↑(g ⁻¹ᵁ O),g ∣_ O,⟨V,g,hg,rfl,id_comp _⟩,⟨v,hvO⟩,Subtype.ext ?_⟩
  change ((g ∣_ O)≫O.ι).base ⟨v,hvO⟩=y.1;rw[morphismRestrict_ι];exact hv
 obtain ⟨sf',hsf'_eq⟩:∃ sf':∀ ⦃U:Scheme.{0}⦄ (k:U⟶(O:Scheme.{0})),RO' k → Γ(U, ⊤),
  ∀ {U:Scheme.{0}} {k:U⟶(O:Scheme.{0})} (hk:RO' k)
   (V:Scheme.{0}) (g:V⟶T) (hg:R g) (e:(↑(g ⁻¹ᵁ O):Scheme.{0})=U),
   eqToHom e.symm≫(g ∣_ O)=k →
    sf' k hk=(eqToHom e.symm).appTop.hom (vR (g ⁻¹ᵁ O) (sf g hg)) :=
  ⟨fun _ _ hk =>(eqToHom hk.choose_spec.choose_spec.choose_spec.choose.symm).appTop.hom
    (vR _ (sf hk.choose_spec.choose hk.choose_spec.choose_spec.choose)),
   fun hk V g hg e he =>qbq hk.choose hk.choose_spec.choose hk.choose_spec.choose_spec.choose
      hk.choose_spec.choose_spec.choose_spec.choose
      hk.choose_spec.choose_spec.choose_spec.choose_spec V g hg e he⟩
 obtain ⟨sTop,qen,qbp⟩:=wX RO' qca qaL sf'
  (fun U₁ U₂ W k₁ k₂ j₁ j₂ hk₁ hk₂ hjk=>by
   obtain ⟨V₁,g₁,hg₁,rfl,rfl⟩:=hk₁;obtain ⟨V₂,g₂,hg₂,rfl,rfl⟩:=hk₂
   rw[hsf'_eq _ V₁ g₁ hg₁ rfl rfl,hsf'_eq _ V₂ g₂ hg₂ rfl rfl]
   simp only[eqToHom_refl,id_comp,id_appTop,CommRingCat.hom_id,RingHom.id_apply] at hjk ⊢
   let h₁:W⟶V₁:=j₁ ≫ (g₁ ⁻¹ᵁ O).ι;let h₂:W⟶V₂:=j₂ ≫ (g₂ ⁻¹ᵁ O).ι
   have heq:h₁ ≫ g₁ = h₂ ≫ g₂:=by
    dsimp only[h₁,h₂];rw[assoc,← morphismRestrict_ι,← assoc,hjk,assoc,morphismRestrict_ι,← assoc]
   have htop:(h₁ ≫ g₁) ⁻¹ᵁ O=⊤:=top_le_iff.mp fun w _=>by
    have h1g:h₁ ≫ g₁ = j₁ ≫ (g₁ ∣_ O)≫O.ι:=by dsimp only[h₁];rw[assoc,morphismRestrict_ι]
    show (h₁ ≫ g₁).base w∈O;rw[h1g];exact ((j₁ ≫ (g₁ ∣_ O)).base w).2
   have kH:∀ (V:Scheme.{0}) (g:V⟶T) (j:W ⟶ ↑(g ⁻¹ᵁ O))
    (hle:(h₁ ≫ g₁) ⁻¹ᵁ O≤(j≫(g ⁻¹ᵁ O).ι) ⁻¹ᵁ (g ⁻¹ᵁ O)) (x : Γ(V,g ⁻¹ᵁ O)),
    j.appTop.hom (vR (g ⁻¹ᵁ O) x) = W.presheaf.map (eqToHom htop.symm).op
      ((j≫(g ⁻¹ᵁ O).ι).appLE (g ⁻¹ᵁ O) ((h₁ ≫ g₁) ⁻¹ᵁ O) hle x):=by
    intro V g j hle x;change ((g ⁻¹ᵁ O).topIso.inv≫j.appTop).hom x = _
    have h1:(g ⁻¹ᵁ O).topIso.inv≫j.appTop = (j≫(g ⁻¹ᵁ O).ι).appLE (g ⁻¹ᵁ O) ((h₁ ≫ g₁) ⁻¹ᵁ O) hle ≫
      W.presheaf.map (eqToHom htop.symm).op:=by
     rw[topIso_inv,Scheme.Hom.comp_appLE,Scheme.Hom.appTop,Scheme.Hom.app_eq_appLE]
     have ha:j.appLE ((g ⁻¹ᵁ O).ι ⁻¹ᵁ (g ⁻¹ᵁ O)) ((h₁ ≫ g₁) ⁻¹ᵁ O) hle ≫
      W.presheaf.map (eqToHom htop.symm).op =
      j.appLE ((g ⁻¹ᵁ O).ι ⁻¹ᵁ (g ⁻¹ᵁ O)) ⊤ (by rw[← htop];exact hle) :=
      j.appLE_map _ _
     have hb:((g ⁻¹ᵁ O):Scheme.{0}).presheaf.map (homOfLE (le_top:(g ⁻¹ᵁ O).ι ⁻¹ᵁ (g ⁻¹ᵁ O)≤⊤)).op ≫
      j.appLE ((g ⁻¹ᵁ O).ι ⁻¹ᵁ (g ⁻¹ᵁ O)) ⊤ (by rw[← htop];exact hle) =
      j.appLE ⊤ ⊤ le_rfl:=j.map_appLE _ _
     have hc:V.presheaf.map (eqToHom (g ⁻¹ᵁ O).isOpenEmbedding_obj_top).op ≫
      ((g ⁻¹ᵁ O):Scheme.{0}).presheaf.map (homOfLE (le_top:(g ⁻¹ᵁ O).ι ⁻¹ᵁ (g ⁻¹ᵁ O)≤⊤)).op =
      (g ⁻¹ᵁ O).ι.app (g ⁻¹ᵁ O):=by
      rw[Scheme.Opens.ι_app]
      exact (V.presheaf.map_comp _ _).symm.trans (congrArg V.presheaf.map (elim _ _))
     rw[assoc,ha,← hc];exact (assoc _ _ _).trans (congrArg _ hb).symm
    exact congrArg (fun φ : Γ(V,g ⁻¹ᵁ O) ⟶ Γ(W, ⊤) => φ.hom x) h1
   rw[kH V₁ g₁ j₁ le_rfl,kH V₂ g₂ j₂ (by rw[heq];rfl),hcomp g₁ g₂ h₁ h₂ hg₁ hg₂ heq])
 refine ⟨(vR O).symm sTop,fun V g hg => ?_,fun s' hs' => ?_⟩
 · apply (vR (g ⁻¹ᵁ O)).injective
   rw[← wr,RingEquiv.apply_symm_apply];have hk:RO' (g ∣_ O):=⟨V,g,hg,rfl,id_comp _⟩
   rw[qen (g ∣_ O) hk,hsf'_eq hk V g hg rfl (id_comp _)]
   simp
 · apply (vR O).injective
   rw[RingEquiv.apply_symm_apply];refine qbp (vR O s') fun U k hk => ?_
   obtain ⟨V,g,hg,rfl,rfl⟩:=hk;rw[hsf'_eq _ V g hg rfl rfl]
   simp only[eqToHom_refl,id_comp,id_appTop,CommRingCat.hom_id,RingHom.id_apply];rw[wr,hs' g hg]
lemma yt {A B C D:Scheme.{0}} {f:A⟶B} {g:A⟶C} {h:B⟶D} {k:C⟶D} (H:IsPullback f g h k) :
 IsPullback (yoneda.map f) (yoneda.map g) (yoneda.map h) (yoneda.map k) :=
 Functor.map_isPullback yoneda H
lemma yw {U:Scheme.{0}} {X:Scheme.{0}ᵒᵖ ⥤ Type}
 (e:yoneda.obj U⟶X) [IsIso e]:IsSpaceEtaleCover e:=fun T g =>
 ⟨T, 𝟙 T,g≫inv e,
  by
   have zI:yoneda.map (𝟙 T)≫g=(g≫inv e)≫e:=by simp
   refine ⟨⟨zI⟩,⟨PullbackCone.IsLimit.mk zI (fun s=>s.fst) (fun s=>by simp)
    (fun s=>by rw[← cancel_mono e,assoc,assoc,IsIso.inv_hom_id,comp_id,← s.condition])
    (fun s m h₁ _=>by simpa using h₁)⟩⟩,
  ⟨inferInstance,inferInstance⟩⟩
lemma yP (X:Scheme.{0}):IsAlgebraicSpace (yoneda.obj X):=by
 refine ⟨(isSheaf_iff_isSheaf_of_type _ _).mpr
  (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _), ?_,
  ⟨X, 𝟙 _,yw (𝟙 _)⟩⟩
 intro T g;let a:T⟶X:=(g≫Limits.prod.fst).app (op T) (𝟙 T)
 let b:T⟶X:=(g≫Limits.prod.snd).app (op T) (𝟙 T)
 have ha:yoneda.map a=g≫Limits.prod.fst :=yonedaEquiv.injective (by simp[a,yonedaEquiv])
 have hb:yoneda.map b=g≫Limits.prod.snd :=yonedaEquiv.injective (by simp[b,yonedaEquiv])
 let V:=pullback (Limits.prod.lift a b) (Limits.diag X);let p₁:V⟶T:=pullback.fst _ _
 let p₂:V⟶X:=pullback.snd _ _;refine ⟨V,p₁,yoneda.map p₂, ?_,trivial⟩
 have hpb:=yt (of_hasPullback (Limits.prod.lift a b) (Limits.diag X))
 let kQ:yoneda.obj (X ⨯ X)≅yoneda.obj X ⨯ yoneda.obj X :=
  asIso (Limits.prodComparison yoneda X X)
 refine IsPullback.of_iso hpb (Iso.refl _) (Iso.refl _) (Iso.refl _) kQ
  (by rw[Iso.refl_hom,Iso.refl_hom,id_comp,comp_id])
  (by rw[Iso.refl_hom,Iso.refl_hom,id_comp,comp_id]) ?_ ?_
 · apply Limits.prod.hom_ext
   · dsimp only[kQ,asIso_hom]
     rw[Iso.refl_hom,id_comp,assoc,Limits.prodComparison_fst,
      ← Functor.map_comp,Limits.prod.lift_fst,ha]
   · dsimp only[kQ,asIso_hom]
     rw[Iso.refl_hom,id_comp,assoc,Limits.prodComparison_snd,
      ← Functor.map_comp,Limits.prod.lift_snd,hb]
 · apply Limits.prod.hom_ext
   · dsimp only[kQ,asIso_hom]
     rw[Iso.refl_hom,id_comp,assoc,Limits.prodComparison_fst,
      ← Functor.map_comp,diag_fst' _,yoneda.map_id,diag_fst' _]
   · dsimp only[kQ,asIso_hom]
     rw[Iso.refl_hom,id_comp,assoc,Limits.prodComparison_snd,
      ← Functor.map_comp,diag_snd' _,yoneda.map_id,diag_snd' _]
lemma wR {X S:Scheme.{0}} (f:X⟶S) [Flat f] :
 IsSpaceFlat (yoneda.map f) :=
 ⟨X, 𝟙 _,f,yw (𝟙 _),(id_comp _).symm,inferInstance⟩
lemma uo {X S:Scheme.{0}} (f:X⟶S) [LocallyOfFiniteType f] :
 IsSpaceLocallyOfFiniteType (yoneda.map f) :=
 ⟨X, 𝟙 _,f,yw (𝟙 _),(id_comp _).symm,inferInstance⟩
lemma zC {X S:Scheme.{0}} (f:X⟶S) [LocallyOfFinitePresentation f] :
 IsSpaceLocallyOfFinitePresentation (yoneda.map f) :=
 ⟨X, 𝟙 _,f,yw (𝟙 _),(id_comp _).symm,inferInstance⟩
lemma ul {X S:Scheme.{0}} (f:X⟶S) [IsSeparated f] :
 IsSpaceSeparated (yoneda.map f):=by
 intro T a b hab;let a':T⟶X:=yonedaEquiv a;let b':T⟶X:=yonedaEquiv b
 have ha:yoneda.map a'=a:=yonedaEquiv.symm_apply_apply a
 have hb:yoneda.map b'=b:=yonedaEquiv.symm_apply_apply b
 have hab':a'≫f=b'≫f:=yoneda.map_injective (by simp[ha,hb,hab])
 let ab:T⟶pullback f f:=pullback.lift a' b' hab';let V:=pullback ab (pullback.diagonal f)
 let p₁:V⟶T:=pullback.fst _ _;let p₂:V⟶X:=pullback.snd _ _
 have _:IsClosedImmersion p₁:=inferInstance;refine ⟨V,p₁,yoneda.map p₂, ?_,inferInstance⟩
 have zI:yoneda.map p₁ ≫ Limits.prod.lift a b=yoneda.map p₂ ≫ Limits.diag (yoneda.obj X):=by
  apply Limits.prod.hom_ext
  · have hpa:p₁ ≫ a'=p₂:=by
     calc p₁ ≫ a'=p₁ ≫ ab≫pullback.fst f f:=by rw[pullback.lift_fst]
       _ = p₂ ≫ pullback.diagonal f≫pullback.fst f f:=by
             rw[← assoc,pullback.condition,assoc]
       _ = p₂:=by simp
    rw[assoc,Limits.prod.lift_fst,assoc,diag_fst' _,comp_id, ← ha,← Functor.map_comp,hpa]
  · have uG:p₁ ≫ b'=p₂:=by
     calc p₁ ≫ b'=p₁ ≫ ab≫pullback.snd f f:=by rw[pullback.lift_snd]
       _ = p₂ ≫ pullback.diagonal f≫pullback.snd f f:=by
             rw[← assoc,pullback.condition,assoc]
       _ = p₂:=by simp
    rw[assoc,Limits.prod.lift_snd,assoc,diag_snd' _,comp_id, ← hb,← Functor.map_comp,uG]
 refine ⟨⟨zI⟩,⟨PullbackCone.IsLimit.mk zI (fun s =>
   let u:s.pt⟶yoneda.obj T:=s.fst;let v:s.pt⟶yoneda.obj X:=s.snd
   { app:=fun W=>TypeCat.ofHom fun x =>pullback.lift (u.app W x) (v.app W x) (by
       have hua:(u.app W x:W.unop⟶T)≫a'=v.app W x:=by
        have h0:s.fst≫Limits.prod.lift a b≫Limits.prod.fst =
         s.snd≫Limits.diag (yoneda.obj X)≫Limits.prod.fst:=by
         rw[← assoc,s.condition,assoc]
        simp only[Limits.prod.lift_fst,diag_fst' _,comp_id,← ha] at h0
        exact congr_hom (NatTrans.congr_app h0 W) x
       have hub:(u.app W x:W.unop⟶T)≫b'=v.app W x:=by
        have h0:s.fst≫Limits.prod.lift a b≫Limits.prod.snd =
         s.snd≫Limits.diag (yoneda.obj X)≫Limits.prod.snd:=by
         rw[← assoc,s.condition,assoc]
        simp only[Limits.prod.lift_snd,diag_snd' _,comp_id,← hb] at h0
        exact congr_hom (NatTrans.congr_app h0 W) x
       apply pullback.hom_ext
       · rw[assoc,pullback.lift_fst,assoc,pullback.diagonal_fst,comp_id,hua]
       · rw[assoc,pullback.lift_snd,assoc,pullback.diagonal_snd,comp_id,hub])
     naturality:=fun W₁ W₂ k=>by
      ext x;apply pullback.hom_ext
      · simp only[TypeCat.Fun.toFun_apply,CategoryTheory.comp_apply,TypeCat.hom_ofHom,
         TypeCat.Fun.coe_mk,yoneda_obj_map,assoc,pullback.lift_fst]
        exact congr_hom (u.naturality k) x
      · simp only[TypeCat.Fun.toFun_apply,CategoryTheory.comp_apply,TypeCat.hom_ofHom,
         TypeCat.Fun.coe_mk,yoneda_obj_map,assoc,pullback.lift_snd]
        exact congr_hom (v.naturality k) x })
  (fun s=>by ext W x;exact pullback.lift_fst _ _ _)
  (fun s=>by ext W x;exact pullback.lift_snd _ _ _)
  (fun s m h₁ h₂=>by
   ext W x;refine pullback.hom_ext ?_ ?_
   · exact (congr_hom (NatTrans.congr_app h₁ W) x).trans
      (show s.fst.app W x = _ ≫ p₁ from (pullback.lift_fst _ _ _).symm)
   · exact (congr_hom (NatTrans.congr_app h₂ W) x).trans
      (show s.snd.app W x = _ ≫ p₂ from (pullback.lift_snd _ _ _).symm))⟩⟩
lemma uO {X S:Scheme.{0}} (f:X⟶S) [IsSeparated f] :
 IsSpaceQuasiSeparated (yoneda.map f):=fun T a b hab =>
 let ⟨V,p₁,p₂,hpb,_⟩:=ul f T a b hab
 ⟨V,p₁,p₂,hpb,inferInstance⟩
noncomputable def vq {X S T:Scheme.{0}} (f:X⟶S) (t:T⟶S)
 {XT:Scheme.{0}ᵒᵖ ⥤ Type} {fT:XT⟶yoneda.obj T} {pX:XT⟶yoneda.obj X}
 (H:IsPullback fT pX (yoneda.map t) (yoneda.map f)) :
 yoneda.obj (pullback t f)≅XT :=
 let H0:=yt (of_hasPullback t f)
 { hom:=H.lift (yoneda.map (pullback.fst t f)) (yoneda.map (pullback.snd t f)) H0.w
   inv:=H0.lift fT pX H.w
   hom_inv_id:=H0.hom_ext (by simp) (by simp)
   inv_hom_id:=H.hom_ext (by simp) (by simp) }
lemma zM {X S:Scheme.{0}} (f:X⟶S) [QuasiCompact f] :
 IsSpaceQuasiCompact (yoneda.map f):=by
 intro T hT t XT fT pX H;let V:=pullback t f;have _:CompactSpace T:=inferInstance
 have hqc:QuasiCompact (pullback.fst t f):=inferInstance
 have hcomp:CompactSpace V:=QuasiCompact.compactSpace_of_compactSpace (pullback.fst t f)
 let e:=vq f t H;exact ⟨V,e.hom,hcomp,yw e.hom⟩
lemma uu {X S:Scheme.{0}} (f:X⟶S) [UniversallyClosed f] :
 IsSpaceUniversallyClosed (yoneda.map f):=by
 intro T t XT fT pX H Z i _ hi;let V:=pullback t f;let e:=vq f t H
 have qcP:e.hom≫fT=yoneda.map (pullback.fst t f):=lift_fst _ _ _ _
 obtain ⟨W,q,pZ,hpbZ,hq_cl⟩:=hi V e.hom;have _:UniversallyClosed (pullback.fst t f):=inferInstance
 have qfh:IsClosed (Set.range q.base):=q.isClosedEmbedding.isClosed_range
 have qfQ:IsClosed ((pullback.fst t f).base '' Set.range q.base) :=
  (pullback.fst t f).isClosedMap _ qfh
 suffices him:spaceImage (i≫fT)=(pullback.fst t f).base '' Set.range q.base by
  rwa[him]
 ext y;constructor
 · rintro ⟨Ω,hΩ,yΩ,zΩ,hzy,pt,rfl⟩
   let _:Field Ω:=hΩ;let vΩ:yoneda.obj (Spec (.of Ω))⟶yoneda.obj V:=zΩ ≫ i≫e.inv
   have qaw:vΩ ≫ e.hom=zΩ ≫ i:=by simp[vΩ]
   let wY:yoneda.obj (Spec (.of Ω))⟶yoneda.obj W:=hpbZ.lift vΩ zΩ qaw
   let wΩ:Spec (.of Ω)⟶W:=yonedaEquiv wY
   have qfB:yoneda.map wΩ = wY:=yonedaEquiv.symm_apply_apply wY
   have hcomp:wΩ ≫ q≫pullback.fst t f=yΩ:=yoneda.map_injective (by
    calc yoneda.map (wΩ ≫ q≫pullback.fst t f)
        = (wY≫yoneda.map q)≫(e.hom≫fT):=by
            rw[Functor.map_comp,Functor.map_comp,qfB,qcP,assoc]
      _ = (vΩ ≫ e.hom)≫fT:=by simp only[wY,lift_fst,assoc]
      _ = yoneda.map yΩ:=by rw[qaw,assoc,hzy])
   rw[← hcomp];exact ⟨q.base (wΩ.base pt),⟨wΩ.base pt,rfl⟩,rfl⟩
 · rintro ⟨v,⟨w,rfl⟩,rfl⟩
   refine ⟨↑(W.residueField w),inferInstance,W.fromSpecResidueField w≫q≫pullback.fst t f,
    yoneda.map (W.fromSpecResidueField w)≫pZ, ?_, ?_⟩
   · calc (yoneda.map (W.fromSpecResidueField w)≫pZ)≫i≫fT
      = yoneda.map (W.fromSpecResidueField w)≫(pZ≫i)≫fT:=by simp only[assoc]
      _ = yoneda.map (W.fromSpecResidueField w)≫yoneda.map q≫e.hom≫fT:=by
       rw[← hpbZ.w,assoc]
      _ = _:=by rw[qcP,← assoc,← Functor.map_comp,← Functor.map_comp,assoc]
   · obtain ⟨pt⟩:Nonempty (Spec (.of (W.residueField w))):=inferInstance
     refine ⟨pt, ?_⟩
     change (pullback.fst t f).base (q.base ((W.fromSpecResidueField w).base pt)) = _
     exact congrArg (fun u=>(pullback.fst t f).base (q.base u)) (by simp)
lemma wp {X S:Scheme.{0}} (f:X⟶S) [IsProper f] :
 IsSpaceProper (yoneda.map f) :=
 ⟨ul f,zM f,uo f,uu f⟩
lemma uv {X S:Scheme.{0}} (f:X⟶S) [IsProper f] [LocallyOfFinitePresentation f] :
 IsSpaceFinitelyPresented (yoneda.map f) :=
 ⟨zC f,zM f,uO f⟩
lemma wy {A:Scheme.{0}} (O₁ O₂:A.Opens) (h:O₁ = O₂) (hle:O₂ ≤ (𝟙 A) ⁻¹ᵁ O₁)
 (u : Γ(A,O₁)):(appLE (𝟙 A) O₁ O₂ hle) u=A.presheaf.map (eqToHom h.symm).op u:=by
 subst h
 have h1:appLE (𝟙 A) O₁ O₁ hle = 𝟙 Γ(A,O₁):=by
  rw[appLE,Scheme.Hom.id_app]
  exact (id_comp _).trans ((congrArg A.presheaf.map (elim _ (𝟙 (op O₁)))).trans
    (A.presheaf.map_id (op O₁)))
 rw[h1,eqToHom_refl,op_id,CategoryTheory.Functor.map_id]
lemma vE {A:Scheme.{0}} (O:A.Opens) (hle:O≤(𝟙 A) ⁻¹ᵁ O) (u : Γ(A,O)) :
 (appLE (𝟙 A) O O hle) u=u:=by
 simpa using wy O O rfl hle u
section CocycleBundle
variable {X:Scheme.{0}} {ι : Type} (U : ι → X.Opens) (g:∀ i j : ι, Γ(X,U i⊓U j))
def xh (T:SpaceOver (yoneda.obj X)):T.dom⟶X :=T.map.app (op T.dom) (𝟙 T.dom)
lemma xQ {T₁ T₂:SpaceOver (yoneda.obj X)} (k:T₁ ⟶ T₂) :
 k.1≫xh T₂ = xh T₁:=by
 have h1:=(NatTrans.naturality_apply T₂.map k.1.op (𝟙 T₂.dom)).symm
 change k.1≫xh T₂ = T₂.map.app (op T₁.dom) (k.1 ≫ 𝟙 T₂.dom) at h1;rw[h1,comp_id]
 exact congrFun (congrArg (fun u=>u.app (op T₁.dom)) k.2) (𝟙 T₁.dom)
lemma us {Y:Scheme.{0}} (h:Y⟶X) :
 xh (⟨Y,yoneda.map h⟩:SpaceOver (yoneda.obj X))=h :=
 id_comp h
def yD (m : ℕ) (T:SpaceOver (yoneda.obj X)):Type :={s:∀ i : ι, Γ(T.dom,(xh T) ⁻¹ᵁ U i) // ∀ i j : ι,
   let Wij:=(xh T) ⁻¹ᵁ U i⊓(xh T) ⁻¹ᵁ U j
   T.dom.presheaf.map (homOfLE inf_le_right).op (s j) =
    ((xh T).appLE (U i⊓U j) Wij le_rfl (g i j))^m *
     T.dom.presheaf.map (homOfLE inf_le_left).op (s i)}
noncomputable instance q0 (m : ℕ) (T:SpaceOver (yoneda.obj X)) :
 AddCommGroup (yD U g m T) where
 zero:=⟨fun _=>0,fun _ _=>by simp⟩
 add a b:=⟨fun i=>a.1 i+b.1 i,fun i j=>by
  simp only[map_add,mul_add];exact congrArg₂ (· + ·) (a.2 i j) (b.2 i j)⟩
 neg a:=⟨fun i=>-a.1 i,fun i j=>by
  simp only[map_neg,mul_neg];exact congrArg Neg.neg (a.2 i j)⟩
 sub a b:=⟨fun i=>a.1 i - b.1 i,fun i j=>by
  simp only[map_sub,mul_sub];exact congrArg₂ (· - ·) (a.2 i j) (b.2 i j)⟩
 nsmul n a:=⟨fun i=>n • a.1 i,fun i j=>by
  simp only[map_nsmul,mul_smul_comm];exact congrArg (n • ·) (a.2 i j)⟩
 zsmul n a:=⟨fun i=>n • a.1 i,fun i j=>by
  simp only[map_zsmul,mul_smul_comm];exact congrArg (n • ·) (a.2 i j)⟩
 add_assoc _ _ _:=Subtype.ext (funext fun _=>add_assoc _ _ _)
 zero_add _:=Subtype.ext (funext fun _=>zero_add _)
 add_zero _:=Subtype.ext (funext fun _=>add_zero _)
 add_comm _ _:=Subtype.ext (funext fun _=>add_comm _ _)
 neg_add_cancel _:=Subtype.ext (funext fun _=>neg_add_cancel _)
 sub_eq_add_neg _ _:=Subtype.ext (funext fun _=>sub_eq_add_neg _ _)
 nsmul_zero _:=Subtype.ext (funext fun _=>zero_nsmul _)
 nsmul_succ _ _:=Subtype.ext (funext fun _=>succ_nsmul _ _)
 zsmul_zero' _:=Subtype.ext (funext fun _=>zero_zsmul _)
 zsmul_succ' _ _:=Subtype.ext (funext fun _=>SubNegMonoid.zsmul_succ' _ _)
 zsmul_neg' _ _:=Subtype.ext (funext fun _=>SubNegMonoid.zsmul_neg' _ _)
noncomputable def zp (m : ℕ) {T₁ T₂:SpaceOver (yoneda.obj X)} (k:T₁ ⟶ T₂) :
 yD U g m T₂ →+ yD U g m T₁ where
 toFun s:=⟨fun i=>k.1.appLE ((xh T₂) ⁻¹ᵁ U i) ((xh T₁) ⁻¹ᵁ U i)
  (by rw[← xQ k];rfl) (s.1 i),fun i j=>by
  have hk:=xQ k
  have qfx:T₁.dom.presheaf.map (homOfLE (inf_le_left : (xh T₁) ⁻¹ᵁ U i⊓(xh T₁) ⁻¹ᵁ U j ≤ _)).op
   (k.1.appLE ((xh T₂) ⁻¹ᵁ U i) ((xh T₁) ⁻¹ᵁ U i) (fun y hy=>by rw[← hk] at hy;exact hy) (s.1 i)) =
   k.1.appLE ((xh T₂) ⁻¹ᵁ U i⊓(xh T₂) ⁻¹ᵁ U j)
    ((xh T₁) ⁻¹ᵁ U i⊓(xh T₁) ⁻¹ᵁ U j) (fun y hy=>by rw[← hk] at hy;exact hy)
    (T₂.dom.presheaf.map (homOfLE inf_le_left).op (s.1 i)):=by
   exact yM _ _ _ _ _ _ _ _ _ _
  have qff:T₁.dom.presheaf.map (homOfLE (inf_le_right : (xh T₁) ⁻¹ᵁ U i⊓(xh T₁) ⁻¹ᵁ U j ≤ _)).op
   (k.1.appLE ((xh T₂) ⁻¹ᵁ U j) ((xh T₁) ⁻¹ᵁ U j) (fun y hy=>by rw[← hk] at hy;exact hy) (s.1 j)) =
   k.1.appLE ((xh T₂) ⁻¹ᵁ U i⊓(xh T₂) ⁻¹ᵁ U j)
    ((xh T₁) ⁻¹ᵁ U i⊓(xh T₁) ⁻¹ᵁ U j) (fun y hy=>by rw[← hk] at hy;exact hy)
    (T₂.dom.presheaf.map (homOfLE inf_le_right).op (s.1 j)):=by
   exact yM _ _ _ _ _ _ _ _ _ _
  have qfc:(xh T₁) ⁻¹ᵁ U i⊓(xh T₁) ⁻¹ᵁ U j ≤
   k.1 ⁻¹ᵁ ((xh T₂) ⁻¹ᵁ U i⊓(xh T₂) ⁻¹ᵁ U j):=fun y hy=>by
   rw[← hk] at hy;exact hy
  have qdn:k.1.appLE ((xh T₂) ⁻¹ᵁ U i⊓(xh T₂) ⁻¹ᵁ U j) ((xh T₁) ⁻¹ᵁ U i⊓(xh T₁) ⁻¹ᵁ U j) qfc
   ((xh T₂).appLE (U i⊓U j) ((xh T₂) ⁻¹ᵁ U i⊓(xh T₂) ⁻¹ᵁ U j) le_rfl (g i j)) =
   (xh T₁).appLE (U i⊓U j) ((xh T₁) ⁻¹ᵁ U i⊓(xh T₁) ⁻¹ᵁ U j)
    le_rfl (g i j):=by
   exact ya k.1 (xh T₂) (xh T₁) hk _ _ _ _ _ _ _
  rw[qff,s.2 i j,map_mul,map_pow,qdn,qfx]⟩
 map_zero':=Subtype.ext (funext fun _=>map_zero _)
 map_add' _ _:=Subtype.ext (funext fun _=>map_add _ _ _)
noncomputable def wi (m : ℕ):(SpaceOver (yoneda.obj X))ᵒᵖ ⥤ AddCommGrpCat.{0} where
 obj T:=AddCommGrpCat.of (yD U g m T.unop)
 map k:=AddCommGrpCat.ofHom (zp U g m k.unop)
 map_id T:=by
  apply AddCommGrpCat.ext;intro s;apply Subtype.ext;funext i
  change (appLE (𝟙 T.unop.dom) _ _ _) (s.1 i)=s.1 i;exact vE _ _ _
 map_comp k₁ k₂:=by
  apply AddCommGrpCat.ext;intro s;apply Subtype.ext;funext i
  change (k₂.unop.1≫k₁.unop.1).appLE _ _ _ (s.1 i) =
   k₂.unop.1.appLE _ _ _ (k₁.unop.1.appLE _ _ _ (s.1 i))
  exact (ya k₂.unop.1 k₁.unop.1 (k₂.unop.1≫k₁.unop.1) rfl _ _ _ _ _ _ _).symm
lemma yT {C:Type 1} [Category.{0} C] (J:GrothendieckTopology C) (F:Cᵒᵖ ⥤ AddCommGrpCat.{0}) :
 Presheaf.IsSheaf J F↔Presieve.IsSheaf J (F ⋙ forget AddCommGrpCat.{0}):=by
 constructor
 · intro hF T S hS x hx
   let qcu:∀ {A:AddCommGrpCat.{0}},A→(AddCommGrpCat.of ℤ ⟶ A):=fun a =>
    AddCommGrpCat.ofHom (zmultiplesHom _ a)
   obtain ⟨φ,hφ,yz⟩:=hF (AddCommGrpCat.of ℤ) S hS (fun V f hf=>qcu (x f hf))
    (fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ heq=>by
     apply AddCommGrpCat.ext;intro n
     change (F.map g₁.op).hom (n • x f₁ hf₁)=(F.map g₂.op).hom (n • x f₂ hf₂)
     exact (map_zsmul (F.map g₁.op).hom (n : ℤ) (x f₁ hf₁)).trans
      ((congrArg ((n : ℤ) • ·) (hx g₁ g₂ hf₁ hf₂ heq)).trans
       (map_zsmul (F.map g₂.op).hom (n : ℤ) (x f₂ hf₂)).symm))
   refine ⟨φ.hom 1,fun V f hf=>by
    simpa[qcu] using congr_hom (hφ f hf) (1 : ℤ),
    fun y hy => ?_⟩
   have h:=yz (qcu y) fun V f hf=>by
    apply AddCommGrpCat.ext;intro n;change (F.map f.op).hom (n • y)=n • x f hf
    exact (map_zsmul (F.map f.op).hom (n : ℤ) y).trans (congrArg ((n : ℤ) • ·) (hy f hf))
   simpa[qcu] using congr_hom h (1 : ℤ)
 · intro hF E T S hS x hx
   have hpt:∀ e:E, ∃! y:F.obj (op T),
    ∀ ⦃V:C⦄ (f:V⟶T) (hf:S f),(F.map f.op).hom y=(x f hf).hom e:=fun e =>
    hF S hS (fun V f hf=>(x f hf).hom e) (fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ heq =>
      congr_hom (hx g₁ g₂ hf₁ hf₂ heq) e)
   let φ:E⟶F.obj (op T):=AddCommGrpCat.ofHom
    { toFun:=fun e=>(hpt e).choose
      map_zero':=((hpt 0).choose_spec.2 0 fun V f hf=>by
       rw[(F.map f.op).hom.map_zero,(x f hf).hom.map_zero]).symm
      map_add':=fun e₁ e₂=>((hpt (e₁ + e₂)).choose_spec.2
       ((hpt e₁).choose+(hpt e₂).choose) fun V f hf=>by
        rw[(F.map f.op).hom.map_add,(x f hf).hom.map_add,
         (hpt e₁).choose_spec.1 f hf,(hpt e₂).choose_spec.1 f hf]).symm }
   exact ⟨φ,fun V f hf=>AddCommGrpCat.ext fun e=>(hpt e).choose_spec.1 f hf,
    fun ψ hψ=>AddCommGrpCat.ext fun e =>(hpt e).choose_spec.2 (ψ.hom e) fun V f hf =>
      congr_hom (hψ f hf) e⟩
lemma yO {X:Scheme.{0}ᵒᵖ ⥤ Type} (F:(SpaceOver X)ᵒᵖ ⥤ AddCommGrpCat.{0})
 (h:∀ (T:SpaceOver X) (R:Presieve T),R∈(spaceBigEtalePrecoverage X).coverings T →
   Presieve.IsSheafFor (F ⋙ forget AddCommGrpCat.{0}) R) :
 Presheaf.IsSheaf (spaceBigEtaleTopology X) F:=by
 rw[yT]
 let cov:Coverage (SpaceOver X) :=
  { coverings:=(spaceBigEtalePrecoverage X).coverings
    pullback:=fun {U V} k R ⟨hRet,hRsurj⟩ =>
     let Rk:Presieve V:=fun W l =>
      Etale l.1∧∃ (Y:SpaceOver X) (g:Y⟶U),R g∧∃ u:W⟶Y,l≫k=u≫g
     ⟨Rk,⟨fun _ _ hl=>hl.1,fun v=>by
      obtain ⟨Y,g,hg,y,hy⟩:=hRsurj (k.1.base v);have _:Etale g.1:=hRet g hg
      obtain ⟨z,hz⟩:=Scheme.Pullback.exists_preimage_pullback v y hy.symm
      let p₁:=pullback.fst k.1 g.1;let p₂:=pullback.snd k.1 g.1
      let W:SpaceOver X:=⟨pullback k.1 g.1,yoneda.map p₁ ≫ V.map⟩;let l:W⟶V:=⟨p₁,rfl⟩
      let u:W⟶Y:=⟨p₂,
       (congrArg (yoneda.map p₂ ≫ ·) g.2.symm).trans ((assoc _ _ _).symm.trans
         ((congrArg (· ≫ U.map) ((yoneda.map_comp p₂ g.1).symm.trans
          ((congrArg yoneda.map pullback.condition.symm).trans (yoneda.map_comp p₁ k.1)))).trans
          ((assoc _ _ _).trans (congrArg (yoneda.map p₁ ≫ ·) k.2))))⟩
      exact ⟨W,l,⟨inferInstance,Y,g,hg,u,Subtype.ext pullback.condition⟩,z,hz.1⟩⟩,
      fun _ _ ⟨_,Y,g,hg,u,hlk⟩=>⟨Y,u,g,hg,hlk.symm⟩⟩ }
 have hle:spaceBigEtaleTopology X≤cov.toGrothendieck :=
  fun U S hS=>by
   induction hS with
   | of Y R hR=>exact Coverage.Saturate.of Y R hR
   | top=>exact cov.toGrothendieck.top_mem _
   | pullback _ _ _ _ f ih=>exact cov.toGrothendieck.pullback_stable f ih
   | transitive Y R T _ _ ihR ihT=>exact cov.toGrothendieck.transitive ihR T ihT
 have hsh:Presieve.IsSheaf cov.toGrothendieck (F ⋙ forget AddCommGrpCat.{0}) :=
  (Presieve.isSheaf_coverage cov _).mpr fun {T} R hR=>h T R hR
 exact fun U S hS=>hsh S (hle U hS)
lemma v2 (m : ℕ) :
 Presheaf.IsSheaf (spaceBigEtaleTopology (yoneda.obj X)) (wi U g m):=by
 refine yO _ ?_
 intro T R ⟨hRet,hRsurj⟩ x hx
 let RT':Presieve T.dom:=fun V k=>∃ (Y:SpaceOver (yoneda.obj X)) (f:Y⟶T),
  R f∧∃ e:Y.dom=V,eqToHom e.symm≫f.1=k
 have qam:∀ ⦃V:Scheme.{0}⦄ (k:V⟶T.dom),RT' k→Etale k:=by
  rintro V _ ⟨Y,f,hf,rfl,rfl⟩
  simp only[eqToHom_refl,id_comp];exact hRet f hf
 have ko:∀ y:T.dom, ∃ (V:Scheme.{0}) (k:V⟶T.dom),
  RT' k∧y∈Set.range k.base:=fun y =>
  let ⟨Y,f,hf,hy⟩:=hRsurj y
  ⟨Y.dom,f.1,⟨Y,f,hf,rfl,id_comp _⟩,hy⟩
 have qbP:∀ i : ι, ∃! si : Γ(T.dom,(xh T) ⁻¹ᵁ U i),∀ ⦃Y:SpaceOver (yoneda.obj X)⦄ (f:Y⟶T) (hf:R f),
   f.1.appLE ((xh T) ⁻¹ᵁ U i) ((xh Y) ⁻¹ᵁ U i)
    (by rw[← xQ f];rfl) si=(x f hf).1 i:=by
  intro i
  have kt:∀ {V₁ V₂ W:Scheme.{0}} {k₁:V₁ ⟶ T.dom} {k₂:V₂ ⟶ T.dom}
   (h₁:W⟶V₁) (h₂:W⟶V₂) (heq:h₁ ≫ k₁ = h₂ ≫ k₂)
   (Y₁:SpaceOver (yoneda.obj X)) (f₁:Y₁ ⟶ T) (hf₁:R f₁) (e₁:Y₁.dom=V₁)
   (he₁:eqToHom e₁.symm≫f₁.1=k₁)
   (Y₂:SpaceOver (yoneda.obj X)) (f₂:Y₂ ⟶ T) (hf₂:R f₂) (e₂:Y₂.dom=V₂)
   (he₂:eqToHom e₂.symm≫f₂.1=k₂),
   h₁.appLE (k₁ ⁻¹ᵁ ((xh T) ⁻¹ᵁ U i)) ((h₁ ≫ k₁) ⁻¹ᵁ ((xh T) ⁻¹ᵁ U i)) le_rfl
    ((eqToHom e₁.symm).appLE ((xh Y₁) ⁻¹ᵁ U i) (k₁ ⁻¹ᵁ ((xh T) ⁻¹ᵁ U i))
     (fun y hy=>by
      rw[← he₁] at hy;change (f₁.1≫xh T).base _ ∈ U i at hy;rw[xQ f₁] at hy;exact hy)
     ((x f₁ hf₁).1 i)) =
   h₂.appLE (k₂ ⁻¹ᵁ ((xh T) ⁻¹ᵁ U i)) ((h₁ ≫ k₁) ⁻¹ᵁ ((xh T) ⁻¹ᵁ U i))
    (fun _ hy=>by
     change ((h₁ ≫ k₁)≫xh T).base _ ∈ U i at hy;rw[heq] at hy;exact hy)
    ((eqToHom e₂.symm).appLE ((xh Y₂) ⁻¹ᵁ U i) (k₂ ⁻¹ᵁ ((xh T) ⁻¹ᵁ U i))
     (fun y hy=>by
      rw[← he₂] at hy;change (f₂.1≫xh T).base _ ∈ U i at hy;rw[xQ f₂] at hy;exact hy)
     ((x f₂ hf₂).1 i)):=by
   rintro V₁ V₂ W _ _ h₁ h₂ heq Y₁ f₁ hf₁ rfl rfl Y₂ f₂ hf₂ rfl rfl
   simp only[eqToHom_refl,id_comp] at heq ⊢
   let Z:SpaceOver (yoneda.obj X):=⟨W,yoneda.map (h₁ ≫ f₁.1)≫T.map⟩
   let j₁:Z⟶Y₁:=⟨h₁,by dsimp only[Z];rw[Functor.map_comp,assoc,f₁.2]⟩
   let j₂:Z⟶Y₂:=⟨h₂,by dsimp only[Z];rw[heq,Functor.map_comp,assoc,f₂.2]⟩
   have hjf:j₁ ≫ f₁ = j₂ ≫ f₂:=Subtype.ext heq
   have hxc:=congrFun (congrArg Subtype.val (hx j₁ j₂ hf₁ hf₂ hjf)) i
   dsimp only[zp,AddMonoidHom.coe_mk,ZeroHom.coe_mk] at hxc
   have hz:(xh Z) ⁻¹ᵁ U i=(h₁ ≫ f₁.1) ⁻¹ᵁ ((xh T) ⁻¹ᵁ U i):=by
    rw[← xQ (⟨h₁ ≫ f₁.1,rfl⟩:Z⟶T)];rfl
   have hr1:h₁.appLE (f₁.1 ⁻¹ᵁ ((xh T) ⁻¹ᵁ U i)) ((h₁ ≫ f₁.1) ⁻¹ᵁ ((xh T) ⁻¹ᵁ U i)) le_rfl
    ((appLE (𝟙 Y₁.dom) ((xh Y₁) ⁻¹ᵁ U i) (f₁.1 ⁻¹ᵁ ((xh T) ⁻¹ᵁ U i))
     (fun _ hy=>by change (f₁.1≫xh T).base _ ∈ U i at hy;rwa[xQ f₁] at hy))
     ((x f₁ hf₁).1 i)) =
    W.presheaf.map (eqToHom hz.symm).op (h₁.appLE _ ((xh Z) ⁻¹ᵁ U i) (by rw[← xQ j₁];rfl)
      ((x f₁ hf₁).1 i)):=by
    refine (ya h₁ (𝟙 Y₁.dom) h₁ (comp_id h₁) _ _ _ _ _
     (fun _ hy=>by
      change (h₁ ≫ (f₁.1≫xh T)).base _ ∈ U i at hy;rw[xQ f₁] at hy;exact hy) _).trans ?_
    exact (congrArg (fun ψ=>CommRingCat.Hom.hom ψ _) (Scheme.Hom.appLE_map h₁ _ _)).symm
   have hr2:h₂.appLE (f₂.1 ⁻¹ᵁ ((xh T) ⁻¹ᵁ U i)) ((h₁ ≫ f₁.1) ⁻¹ᵁ ((xh T) ⁻¹ᵁ U i))
    (fun _ hy=>by
     change ((h₁ ≫ f₁.1)≫xh T).base _ ∈ U i at hy;rw[heq] at hy;exact hy)
    ((appLE (𝟙 Y₂.dom) ((xh Y₂) ⁻¹ᵁ U i) (f₂.1 ⁻¹ᵁ ((xh T) ⁻¹ᵁ U i))
     (fun _ hy=>by change (f₂.1≫xh T).base _ ∈ U i at hy;rwa[xQ f₂] at hy))
     ((x f₂ hf₂).1 i)) =
    W.presheaf.map (eqToHom hz.symm).op (h₂.appLE _ ((xh Z) ⁻¹ᵁ U i) (by rw[← xQ j₂];rfl)
      ((x f₂ hf₂).1 i)):=by
    refine (ya h₂ (𝟙 Y₂.dom) h₂ (comp_id h₂) _ _ _ _ _
     (fun y hy=>by
      have hy':((h₂ ≫ f₂.1)≫xh T).base y∈U i:=by rw[← heq];exact hy
      change (h₂ ≫ (f₂.1≫xh T)).base y∈U i at hy';rw[xQ f₂] at hy';exact hy') _).trans ?_
    exact (congrArg (fun ψ=>CommRingCat.Hom.hom ψ _) (Scheme.Hom.appLE_map h₂ _ _)).symm
   exact hr1.trans ((congrArg _ hxc).trans hr2.symm)
  obtain ⟨sfi,hsfi⟩:∃ sfi:∀ ⦃V:Scheme.{0}⦄ (k:V⟶T.dom),RT' k → Γ(V,k ⁻¹ᵁ ((xh T) ⁻¹ᵁ U i)),
   ∀ {V:Scheme.{0}} {k:V⟶T.dom} (hk:RT' k) (Y:SpaceOver (yoneda.obj X)) (f:Y⟶T) (hf:R f) (e:Y.dom=V)
    (he:eqToHom e.symm≫f.1=k),
    sfi k hk=(eqToHom e.symm).appLE ((xh Y) ⁻¹ᵁ U i) (k ⁻¹ᵁ ((xh T) ⁻¹ᵁ U i))
     (fun y hy=>by
      rw[← he] at hy;change (f.1≫xh T).base _ ∈ U i at hy;rw[xQ f] at hy;exact hy)
     ((x f hf).1 i) :=
   ⟨fun _ k hk =>(eqToHom hk.choose_spec.choose_spec.2.choose.symm).appLE _ (k ⁻¹ᵁ ((xh T) ⁻¹ᵁ U i))
     (fun _ hy=>by
      rw[← hk.choose_spec.choose_spec.2.choose_spec] at hy
      change (hk.choose_spec.choose.1≫xh T).base _ ∈ U i at hy
      rw[xQ hk.choose_spec.choose] at hy;exact hy)
     ((x hk.choose_spec.choose hk.choose_spec.choose_spec.1).1 i),
    fun {V k} hk Y f hf e he=>by
     have hc:=kt (𝟙 V) (𝟙 V) rfl hk.choose hk.choose_spec.choose hk.choose_spec.choose_spec.1
      hk.choose_spec.choose_spec.2.choose
      hk.choose_spec.choose_spec.2.choose_spec Y f hf e he
     exact (vE _ _ _).symm.trans (hc.trans (vE _ _ _))⟩
  obtain ⟨si,hsi,qea⟩:=vm ((xh T) ⁻¹ᵁ U i) RT' qam ko sfi
   (fun V₁ V₂ W k₁ k₂ h₁ h₂ hk₁ hk₂ heq=>by
    obtain ⟨Y₁,f₁,hf₁,e₁,he₁⟩:=hk₁;obtain ⟨Y₂,f₂,hf₂,e₂,he₂⟩:=hk₂
    rw[hsfi _ Y₁ f₁ hf₁ e₁ he₁,hsfi _ Y₂ f₂ hf₂ e₂ he₂]
    exact kt h₁ h₂ heq Y₁ f₁ hf₁ e₁ he₁ Y₂ f₂ hf₂ e₂ he₂)
  refine ⟨si,fun Y f hf => ?_,fun si' hsi'=>qea si' fun V k hk => ?_⟩
  · have hk:RT' f.1:=⟨Y,f,hf,rfl,id_comp _⟩
    have h1:=(hsi f.1 hk).trans (hsfi hk Y f hf rfl (id_comp _))
    have h2:f.1.appLE ((xh T) ⁻¹ᵁ U i) ((xh Y) ⁻¹ᵁ U i) (by rw[← xQ f];rfl) si =
     Y.dom.presheaf.map (eqToHom (by rw[← xQ f];rfl)).op
      (f.1.appLE ((xh T) ⁻¹ᵁ U i) (f.1 ⁻¹ᵁ ((xh T) ⁻¹ᵁ U i)) le_rfl si):=by
     rw[← CommRingCat.comp_apply,Scheme.Hom.appLE_map]
    rw[h2,h1]
    have hid':=wy ((xh Y) ⁻¹ᵁ U i) (f.1 ⁻¹ᵁ ((xh T) ⁻¹ᵁ U i)) (by rw[← xQ f];rfl)
     (fun y hy=>by
      change (f.1≫xh T).base y∈U i at hy;rwa[xQ f] at hy)
     ((x f hf).1 i)
    refine (congrArg (Y.dom.presheaf.map (eqToHom (by rw[← xQ f];rfl)).op) hid').trans ?_
    rw[← CommRingCat.comp_apply,← Y.dom.presheaf.map_comp];simp
  · obtain ⟨Y,f,hf,rfl,rfl⟩:=hk
    rw[hsfi _ Y f hf rfl rfl];simp only[eqToHom_refl,id_comp];rw[← hsi' f hf]
    exact (ya (𝟙 Y.dom) f.1 f.1 (id_comp f.1) _ _ _ _ _ _ _).symm
 let s0:∀ i : ι, Γ(T.dom,(xh T) ⁻¹ᵁ U i):=fun i=>(qbP i).choose
 have hs0:∀ (i : ι) ⦃Y:SpaceOver (yoneda.obj X)⦄ (f:Y⟶T) (hf:R f),
  f.1.appLE ((xh T) ⁻¹ᵁ U i) ((xh Y) ⁻¹ᵁ U i)
   (by rw[← xQ f];rfl) (s0 i)=(x f hf).1 i :=
  fun i=>(qbP i).choose_spec.1
 have qbY:∀ i j : ι,
  let Wij:=(xh T) ⁻¹ᵁ U i⊓(xh T) ⁻¹ᵁ U j
  T.dom.presheaf.map (homOfLE inf_le_right).op (s0 j) =
   ((xh T).appLE (U i⊓U j) Wij le_rfl (g i j))^m *
    T.dom.presheaf.map (homOfLE inf_le_left).op (s0 i):=by
  intro i j;let Wij:=(xh T) ⁻¹ᵁ U i⊓(xh T) ⁻¹ᵁ U j
  let a:=T.dom.presheaf.map (homOfLE (inf_le_right:Wij ≤ _)).op (s0 j)
  let b:=((xh T).appLE (U i⊓U j) Wij le_rfl (g i j))^m *
   T.dom.presheaf.map (homOfLE (inf_le_left:Wij ≤ _)).op (s0 i)
  obtain ⟨_,_,qa3⟩:=vm Wij RT' qam ko (fun _ k _=>k.appLE Wij (k ⁻¹ᵁ Wij) le_rfl a)
   (fun _ _ _ k₁ k₂ h₁ h₂ _ _ heq =>(ya h₁ k₁ (h₁ ≫ k₁) rfl Wij (k₁ ⁻¹ᵁ Wij) ((h₁ ≫ k₁) ⁻¹ᵁ Wij)
     le_rfl le_rfl le_rfl a).trans
     (ya h₂ k₂ (h₁ ≫ k₁) heq.symm Wij (k₂ ⁻¹ᵁ Wij) ((h₁ ≫ k₁) ⁻¹ᵁ Wij)
      le_rfl (fun _ hy=>by show (h₂ ≫ k₂).base _ ∈ Wij;rw[← heq];exact hy)
      le_rfl a).symm)
  refine (qa3 a (fun _ _ _=>rfl)).trans (qa3 b fun V k hk => ?_).symm
  obtain ⟨Y,f,hf,eY,heY⟩:=hk
  cases eY;simp only[eqToHom_refl,id_comp] at heY;cases heY
  have qbA:f.1 ⁻¹ᵁ Wij=(xh Y) ⁻¹ᵁ U i⊓(xh Y) ⁻¹ᵁ U j:=by
   change f.1 ⁻¹ᵁ ((xh T) ⁻¹ᵁ (U i⊓U j))=(xh Y) ⁻¹ᵁ (U i⊓U j);rw[← xQ f];rfl
  apply_fun Y.dom.presheaf.map (eqToHom qbA.symm).op using (fun u v huv=>by
   have:=congrArg (Y.dom.presheaf.map (eqToHom qbA).op) huv
   rw[← CommRingCat.comp_apply,← CommRingCat.comp_apply,← Y.dom.presheaf.map_comp] at this
   simpa using this)
  dsimp only[a,b];simp only[map_mul,map_pow]
  have hj:Y.dom.presheaf.map (eqToHom qbA.symm).op (f.1.appLE Wij (f.1 ⁻¹ᵁ Wij) le_rfl
    (T.dom.presheaf.map (homOfLE inf_le_right).op (s0 j))) =
   Y.dom.presheaf.map (homOfLE inf_le_right).op ((x f hf).1 j):=by
   rw[← hs0 j f hf,← CommRingCat.comp_apply,Scheme.Hom.appLE_map]
   exact (yM _ _ _ _ _ _ _ _ _ _).symm
  have hi:Y.dom.presheaf.map (eqToHom qbA.symm).op (f.1.appLE Wij (f.1 ⁻¹ᵁ Wij) le_rfl
    (T.dom.presheaf.map (homOfLE inf_le_left).op (s0 i))) =
   Y.dom.presheaf.map (homOfLE inf_le_left).op ((x f hf).1 i):=by
   rw[← hs0 i f hf,← CommRingCat.comp_apply,Scheme.Hom.appLE_map]
   exact (yM _ _ _ _ _ _ _ _ _ _).symm
  have hg':Y.dom.presheaf.map (eqToHom qbA.symm).op (f.1.appLE Wij (f.1 ⁻¹ᵁ Wij) le_rfl
    ((xh T).appLE (U i⊓U j) Wij le_rfl (g i j))) =
   (xh Y).appLE (U i⊓U j) _ le_rfl (g i j):=by
   rw[← CommRingCat.comp_apply,Scheme.Hom.appLE_map];exact ya f.1 (xh T) (xh Y) (xQ f) _ _ _ _ _ _ _
  have hxij:Y.dom.presheaf.map (homOfLE inf_le_right).op ((x f hf).1 j) = _ :=(x f hf).2 i j
  rw[hj,hi,hg',hxij];rfl
 exact ⟨⟨s0,qbY⟩,fun Y f hf=>Subtype.ext (funext fun i=>hs0 i f hf),
  fun s' hs'=>Subtype.ext (funext fun i=>(qbP i).choose_spec.2 (s'.1 i) fun Y f hf =>
   congrFun (congrArg Subtype.val (hs' f hf)) i)⟩
noncomputable def yE (m : ℕ):SpaceModule (yoneda.obj X) where
 presheaf:=wi U g m
 isSheaf:=v2 U g m
 smul T :=
  { toFun:=fun r =>
     { toFun:=fun (s:yD U g m T) =>⟨fun i=>T.dom.presheaf.map (homOfLE le_top).op r*s.1 i,
        fun i j=>by
         have htop:∀ {A:T.dom.Opens} (hA:(xh T) ⁻¹ᵁ U i⊓(xh T) ⁻¹ᵁ U j≤A),
          T.dom.presheaf.map (homOfLE hA).op (T.dom.presheaf.map (homOfLE le_top).op r) =
           T.dom.presheaf.map (homOfLE le_top).op r:=fun hA=>by
          rw[← CommRingCat.comp_apply,← T.dom.presheaf.map_comp];rfl
         rw[map_mul,map_mul,htop inf_le_right,htop inf_le_left,s.2 i j];ring⟩
       map_zero':=Subtype.ext (funext fun _=>mul_zero _)
       map_add':=fun _ _=>Subtype.ext (funext fun _=>mul_add _ _ _) }
    map_one':=AddMonoidHom.ext fun (s:yD U g m T)=>Subtype.ext (funext fun i=>by
     show T.dom.presheaf.map (homOfLE le_top).op 1*s.1 i=s.1 i;rw[map_one,one_mul])
    map_mul':=fun a b=>AddMonoidHom.ext fun (s:yD U g m T) =>
     Subtype.ext (funext fun i=>by
      show T.dom.presheaf.map (homOfLE le_top).op (a*b)*s.1 i =
       T.dom.presheaf.map (homOfLE le_top).op a * (T.dom.presheaf.map (homOfLE le_top).op b*s.1 i)
      rw[map_mul,mul_assoc])
    map_zero':=AddMonoidHom.ext fun (s:yD U g m T)=>Subtype.ext (funext fun i=>by
     show T.dom.presheaf.map (homOfLE le_top).op 0*s.1 i=0;rw[map_zero,zero_mul])
    map_add':=fun a b=>AddMonoidHom.ext fun (s:yD U g m T) =>
     Subtype.ext (funext fun i=>by
      show T.dom.presheaf.map (homOfLE le_top).op (a+b)*s.1 i =
       T.dom.presheaf.map (homOfLE le_top).op a*s.1 i +
        T.dom.presheaf.map (homOfLE le_top).op b*s.1 i
      rw[map_add,add_mul]) }
 map_smul {T₁ T₂} k r (s:yD U g m T₂):=Subtype.ext (funext fun i=>by
  change k.1.appLE _ _ _ (T₂.dom.presheaf.map (homOfLE le_top).op r*s.1 i) =
   T₁.dom.presheaf.map (homOfLE le_top).op (k.1.appTop.hom r)*k.1.appLE _ _ _ (s.1 i)
  rw[map_mul];congr 1;rw[Scheme.Hom.appTop,Scheme.Hom.app_eq_appLE]
  exact (yM _ _ _ _ _ _ _ _ _ _).symm)
noncomputable def zm (vc:∀ i j k : ι,
  let W:=U i⊓U j⊓U k
  X.presheaf.map (homOfLE (show W≤U j⊓U k from
   le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op (g j k) *
   X.presheaf.map (homOfLE (show W≤U i⊓U j from inf_le_left)).op (g i j) =
  X.presheaf.map (homOfLE (show W≤U i⊓U k from
   le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op (g i k))
 (m : ℕ) (k : ι) :
 yD U g m ⟨↑(U k),yoneda.map (U k).ι⟩ :=
 let Ok:SpaceOver (yoneda.obj X):=⟨↑(U k),yoneda.map (U k).ι⟩
 ⟨fun i=>((xh Ok).appLE (U k⊓U i) ((xh Ok) ⁻¹ᵁ U i) (fun y hy=>⟨by rw[us];exact y.2,hy⟩) (g k i))^m,
  fun i j=>by
   let Wij:=(xh Ok) ⁻¹ᵁ U i⊓(xh Ok) ⁻¹ᵁ U j
   have qb6:∀ y∈Wij,(xh Ok).base y∈U k⊓U i⊓U j:=fun y hy =>⟨⟨by rw[us];exact y.2,hy.1⟩,hy.2⟩
   have qet:∀ a : ι,(xh Ok) ⁻¹ᵁ U a≤(xh Ok) ⁻¹ᵁ (U k⊓U a):=fun _ y hy =>⟨by rw[us];exact y.2,hy⟩
   have h1:Ok.dom.presheaf.map (homOfLE (inf_le_right:Wij ≤ _)).op
    (((xh Ok).appLE (U k⊓U j) ((xh Ok) ⁻¹ᵁ U j) (qet j) (g k j))^m) =
    ((xh Ok).appLE (U k⊓U i⊓U j) Wij qb6
     (X.presheaf.map (homOfLE (le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op
      (g k j)))^m:=by
    rw[map_pow];congr 1;exact yM _ _ _ _ _ _ _ _ _ _
   have h2:Ok.dom.presheaf.map (homOfLE (inf_le_left:Wij ≤ _)).op
    (((xh Ok).appLE (U k⊓U i) ((xh Ok) ⁻¹ᵁ U i) (qet i) (g k i))^m) =
    ((xh Ok).appLE (U k⊓U i⊓U j) Wij qb6
     (X.presheaf.map (homOfLE inf_le_left).op (g k i)))^m:=by
    rw[map_pow];congr 1;exact yM _ _ _ _ _ _ _ _ _ _
   have h3:(xh Ok).appLE (U i⊓U j) Wij le_rfl (g i j) = (xh Ok).appLE (U k⊓U i⊓U j) Wij qb6
     (X.presheaf.map (homOfLE (le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op
      (g i j)):=by
    have:=yM (xh Ok) (U i⊓U j) (U k⊓U i⊓U j) Wij Wij
     (le_inf (inf_le_left.trans inf_le_right) inf_le_right) le_rfl le_rfl qb6 (g i j)
    simpa using this
   have qes:X.presheaf.map _ (g i j)*X.presheaf.map _ (g k i) =
    X.presheaf.map _ (g k j):=vc k i j
   exact h1.trans (by rw[← qes,map_mul,mul_pow,← h2,← h3])⟩
lemma zN (kv:∀ i,g i i=1) (vc:∀ i j k : ι,
  let W:=U i⊓U j⊓U k
  X.presheaf.map (homOfLE (show W≤U j⊓U k from
   le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op (g j k) *
   X.presheaf.map (homOfLE (show W≤U i⊓U j from inf_le_left)).op (g i j) =
  X.presheaf.map (homOfLE (show W≤U i⊓U k from
   le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op (g i k))
 (m : ℕ) (k : ι) :
 ∀ (V:SpaceOver (yoneda.obj X)) (f:V⟶⟨↑(U k),yoneda.map (U k).ι⟩),Bijective (fun r : Γ(V.dom, ⊤) =>
   (yE U g m).smul V r
    ((yE U g m).presheaf.map f.op (zm U g vc m k))):=by
 intro V f
 have htop:(xh V) ⁻¹ᵁ U k=⊤:=top_le_iff.mp fun y _=>by
  show (xh V).base y∈U k
  rw[← xQ f,Scheme.Hom.comp_base,TopCat.coe_comp,Function.comp_apply,us];exact (f.1.base y).2
 have hek:((zp U g m f) (zm U g vc m k)).1 k=1:=by
  change f.1.appLE _ _ _ ((_ ^ m))=1;rw[map_pow,show g k k=1 from kv k,map_one,map_one,one_pow]
 have hei:∀ i : ι,((zp U g m f) (zm U g vc m k)).1 i = ((xh V).appLE (U k⊓U i) ((xh V) ⁻¹ᵁ U i)
   (fun y hy=>⟨by change y∈(xh V) ⁻¹ᵁ U k;rw[htop];trivial,hy⟩) (g k i))^m:=by
  intro i;change f.1.appLE _ _ _ (_ ^ m) = _;rw[map_pow];congr 1
  exact ya f.1 (xh _) (xh V) (xQ f) _ _ _ _ _ _ _
 refine ⟨fun r₁ r₂ hr => ?_,fun s => ?_⟩
 · have hk:=congrFun (congrArg Subtype.val hr) k
   change V.dom.presheaf.map (homOfLE le_top).op r₁ * ((zp U g m f) (zm U g vc m k)).1 k =
    V.dom.presheaf.map (homOfLE le_top).op r₂ * ((zp U g m f) (zm U g vc m k)).1 k at hk
   rw[hek,mul_one,mul_one] at hk
   have:=congrArg (V.dom.presheaf.map (eqToHom htop.symm).op) hk
   simpa[← CommRingCat.comp_apply,← V.dom.presheaf.map_comp] using this
 · refine ⟨V.dom.presheaf.map (eqToHom htop.symm).op (s.1 k),Subtype.ext (funext fun i => ?_)⟩
   change V.dom.presheaf.map (homOfLE le_top).op
    (V.dom.presheaf.map (eqToHom htop.symm).op (s.1 k)) *
    ((zp U g m f) (zm U g vc m k)).1 i=s.1 i
   rw[hei i,mul_comm];have hki:=s.2 k i
   have qeZ:(xh V) ⁻¹ᵁ U k⊓(xh V) ⁻¹ᵁ U i=(xh V) ⁻¹ᵁ U i:=by
    rw[htop,top_inf_eq]
   have hki':V.dom.presheaf.map (homOfLE inf_le_right).op (s.1 i) = _:=hki
   have h0:=congrArg (V.dom.presheaf.map (eqToHom qeZ.symm).op) hki'
   have hL:V.dom.presheaf.map (eqToHom qeZ.symm).op
    (V.dom.presheaf.map (homOfLE inf_le_right).op (s.1 i))=s.1 i:=by
    rw[← CommRingCat.comp_apply,← V.dom.presheaf.map_comp];simp
   rw[hL,map_mul,map_pow] at h0;refine Eq.trans ?_ h0.symm
   congr 1
   · congr 1;exact (congrArg (fun φ=>CommRingCat.Hom.hom φ (g k i)) (Scheme.Hom.appLE_map (xh V) _
      _)).symm
   · rw[← CommRingCat.comp_apply,← CommRingCat.comp_apply,
      ← V.dom.presheaf.map_comp,← V.dom.presheaf.map_comp];rfl
lemma v1 (hU:(⨆ i,U i)=⊤) (kv:∀ i,g i i=1) (vc:∀ i j k : ι,
  let W:=U i⊓U j⊓U k
  X.presheaf.map (homOfLE (show W≤U j⊓U k from
   le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op (g j k) *
   X.presheaf.map (homOfLE (show W≤U i⊓U j from inf_le_left)).op (g i j) =
  X.presheaf.map (homOfLE (show W≤U i⊓U k from
   le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op (g i k))
 (m : ℕ):IsLineBundle (yE U g m):=by
 intro T x;have hx:(xh T).base x∈(⨆ k,U k):=hU.symm▸trivial;obtain ⟨k,hxk⟩:=mem_iSup.mp hx
 let Wdom:Scheme.{0} := ↑((xh T) ⁻¹ᵁ U k);let j:Wdom⟶T.dom:=((xh T) ⁻¹ᵁ U k).ι
 let W:SpaceOver (yoneda.obj X):=⟨Wdom,yoneda.map j≫T.map⟩;let fW:W⟶T:=⟨j,rfl⟩
 have hUk:W⟶⟨↑(U k),yoneda.map (U k).ι⟩ :=⟨(xh T) ∣_ U k,by
   have qfd:yoneda.map (xh T)=T.map :=yonedaEquiv.injective (by simp[xh,yonedaEquiv])
   rw[← Functor.map_comp,morphismRestrict_ι,Functor.map_comp,qfd]⟩
 refine ⟨W,fW,inferInstance,⟨⟨x,hxk⟩,rfl⟩, ?_⟩
 let e:=zm U g vc m k;have he:=zN U g kv vc m k
 refine ⟨(yE U g m).presheaf.map hUk.op e,fun V fV => ?_⟩
 have hcomp:(yE U g m).presheaf.map fV.op ((yE U g m).presheaf.map hUk.op e) =
  (yE U g m).presheaf.map (fV≫hUk).op e:=by
  refine (map_comp_apply (yE U g m).presheaf hUk.op fV.op e).symm.trans (by rw[← op_comp])
 simpa only[hcomp] using he V (fV≫hUk)
noncomputable def yA {X':Scheme.{0}} (U' : ι → X'.Opens) (g':∀ i j : ι, Γ(X',U' i⊓U' j)) (φ:X'⟶X)
 (hUφ:∀ i, φ ⁻¹ᵁ U i=U' i)
 (hgφ:∀ i j, φ.appLE (U i⊓U j) (U' i⊓U' j)
  (fun _ hy=>⟨(hUφ i).ge hy.1,(hUφ j).ge hy.2⟩) (g i j)=g' i j)
 (m : ℕ) :
 PullbackModIso (yoneda.map φ) (yE U' g' m) (yE U g m) :=
 have k3:∀ (T:SpaceOver (yoneda.obj X')) (i : ι),(xh T) ⁻¹ᵁ U' i=(xh (⟨T.dom,T.map≫yoneda.map φ⟩ :
   SpaceOver (yoneda.obj X))) ⁻¹ᵁ U i:=fun T i=>by
  have hφ:xh (⟨T.dom,T.map≫yoneda.map φ⟩:SpaceOver (yoneda.obj X)) =
   xh T ≫ φ:=rfl
  rw[hφ,← hUφ i];rfl
 ⟨fun T =>
  { toFun:=fun (s:yD U' g' m T) =>⟨fun i=>T.dom.presheaf.map (eqToHom (k3 T i).symm).op (s.1 i),
     fun i j=>by
      have qde:T.dom.presheaf.map (homOfLE inf_le_right).op (s.1 j) = _:=s.2 i j
      have hij:=congrArg (T.dom.presheaf.map (eqToHom (show _ = (xh T) ⁻¹ᵁ U' i⊓(xh T) ⁻¹ᵁ U' j from
        congrArg₂ (· ⊓ ·) (k3 T i).symm (k3 T j).symm)).op) qde
      simp only[map_mul,map_pow,← CommRingCat.comp_apply,← T.dom.presheaf.map_comp] at hij ⊢
      refine hij.trans ?_
      congr 2;rw[← hgφ i j]
      have hc:=ya (xh T) φ (xh T ≫ φ) rfl (U i⊓U j) (U' i⊓U' j)
       ((xh T ≫ φ) ⁻¹ᵁ U i⊓(xh T ≫ φ) ⁻¹ᵁ U j)
       (fun _ hy=>⟨(hUφ i).ge hy.1,(hUφ j).ge hy.2⟩)
       (fun _ hy=>⟨(hUφ i).le hy.1,(hUφ j).le hy.2⟩)
       le_rfl (g i j)
      refine Eq.trans ?_ hc
      exact congrArg (fun ψ=>CommRingCat.Hom.hom ψ _) (Scheme.Hom.appLE_map (xh T) _ _)⟩
    invFun:=fun (s:yD U g m ⟨T.dom,T.map≫yoneda.map φ⟩) =>
     ⟨fun i=>T.dom.presheaf.map (eqToHom (k3 T i)).op (s.1 i),
     fun i j=>by
      have qde:T.dom.presheaf.map (homOfLE inf_le_right).op (s.1 j) = _:=s.2 i j
      have hij:=congrArg (T.dom.presheaf.map (eqToHom (show (xh T) ⁻¹ᵁ U' i⊓(xh T) ⁻¹ᵁ U' j = _ from
        congrArg₂ (· ⊓ ·) (k3 T i) (k3 T j))).op) qde
      simp only[map_mul,map_pow,← CommRingCat.comp_apply,← T.dom.presheaf.map_comp] at hij ⊢
      refine hij.trans ?_
      congr 2;rw[← hgφ i j]
      have hc:=ya (xh T) φ (xh T ≫ φ) rfl (U i⊓U j) (U' i⊓U' j) ((xh T) ⁻¹ᵁ U' i⊓(xh T) ⁻¹ᵁ U' j)
       (fun _ hy=>⟨(hUφ i).ge hy.1,(hUφ j).ge hy.2⟩)
       le_rfl
       (fun _ hy=>⟨(hUφ i).ge hy.1,(hUφ j).ge hy.2⟩) (g i j)
      refine Eq.trans ?_ hc.symm
      exact congrArg (fun ψ=>CommRingCat.Hom.hom ψ (g i j)) (Scheme.Hom.appLE_map (xh T ≫ φ) _ _)⟩
    left_inv:=fun (s:yD U' g' m T)=>Subtype.ext (funext fun i=>by
     dsimp only;rw[← CommRingCat.comp_apply,← T.dom.presheaf.map_comp];simp)
    right_inv:=fun (s:yD U g m ⟨T.dom,T.map≫yoneda.map φ⟩) =>
     Subtype.ext (funext fun i=>by
      dsimp only;rw[← CommRingCat.comp_apply,← T.dom.presheaf.map_comp];simp)
    map_add':=fun (s₁ s₂:yD U' g' m T) =>Subtype.ext (funext fun i=>map_add _ (s₁.1 i) (s₂.1 i)) },
  ⟨fun {T₁ T₂} f s=>Subtype.ext (funext fun i=>by
   change T₁.dom.presheaf.map _ (f.1.appLE _ _ _ (s.1 i)) =
    f.1.appLE _ _ _ (T₂.dom.presheaf.map _ (s.1 i))
   exact yM _ _ _ _ _ _ _ _ _ _),
   fun T r s=>Subtype.ext (funext fun i=>by
    change T.dom.presheaf.map _ (T.dom.presheaf.map _ r*s.1 i) =
     T.dom.presheaf.map _ r*T.dom.presheaf.map _ (s.1 i)
    rw[map_mul,← CommRingCat.comp_apply,← T.dom.presheaf.map_comp];rfl)⟩⟩
end CocycleBundle
end A5
open A5
open AlgebraicGeometry CategoryTheory Limits Opposite BigOperators
open OMA.S_mo_212651
namespace A6
lemma diag_fst' {C:Scheme.{0}ᵒᵖ ⥤ Type}:Limits.diag C≫Limits.prod.fst = 𝟙 C :=
 Limits.prod.lift_fst (𝟙 C) (𝟙 C)
lemma xS {A B:Scheme.{0}} (g:yoneda.obj A⟶yoneda.obj B) :
 yoneda.map (yonedaEquiv g)=g :=
 yonedaEquiv.symm_apply_apply g
lemma diag_snd' {C:Scheme.{0}ᵒᵖ ⥤ Type}:Limits.diag C≫Limits.prod.snd = 𝟙 C :=
 Limits.prod.lift_snd (𝟙 C) (𝟙 C)
def xv {X:Scheme.{0}ᵒᵖ ⥤ Type} (L:SpaceModule X) (T:SpaceOver X):Type :={e:L.presheaf.obj (op T) //
  ∀ (V:SpaceOver X) (g:V⟶T),Bijective (fun r : Γ(V.dom, ⊤)=>L.smul V r (L.presheaf.map g.op e))}
def xk {X:Scheme.{0}ᵒᵖ ⥤ Type} {L:SpaceModule X} {V T:SpaceOver X}
 (g:V⟶T) (e:xv L T):xv L V :=
 ⟨L.presheaf.map g.op e.1,fun W h=>by
  have hcomp:∀ r,L.smul W r (L.presheaf.map h.op (L.presheaf.map g.op e.1)) =
   L.smul W r (L.presheaf.map (h≫g).op e.1):=fun r=>by
   rw[op_comp,map_comp_apply]
  simpa only[hcomp] using e.2 W (h≫g)⟩
lemma xT {X:Scheme.{0}ᵒᵖ ⥤ Type} {L:SpaceModule X} {W V T:SpaceOver X} (h:W⟶V) (g:V⟶T) (e:xv L T) :
 xk h (xk g e)=xk (h≫g) e :=
 Subtype.ext (by
  change L.presheaf.map h.op (L.presheaf.map g.op e.1)=L.presheaf.map (h≫g).op e.1
  rw[op_comp,map_comp_apply])
noncomputable def xn {X:Scheme.{0}ᵒᵖ ⥤ Type} (L:SpaceModule X) {T:SpaceOver X}
 (e:xv L T) (s:L.presheaf.obj (op T)) : Γ(T.dom, ⊤) :=
 ((e.2 T (𝟙 T)).2 s).choose
lemma yJ {X:Scheme.{0}ᵒᵖ ⥤ Type} (L:SpaceModule X) {T:SpaceOver X}
 (e:xv L T) (s:L.presheaf.obj (op T)) :
 L.smul T (xn L e s) e.1=s:=by
 have h:L.smul T (xn L e s) (L.presheaf.map (𝟙 T).op e.1)=s :=((e.2 T (𝟙 T)).2 s).choose_spec
 have hid:L.presheaf.map (𝟙 T).op e.1=e.1:=by rw[op_id,map_id_apply]
 rw[hid] at h;exact h
lemma zx {X:Scheme.{0}ᵒᵖ ⥤ Type} (L:SpaceModule X) {T:SpaceOver X}
 (e:xv L T) {s:L.presheaf.obj (op T)} {r : Γ(T.dom, ⊤)}
 (hr:L.smul T r e.1=s):xn L e s=r :=
 (e.2 T (𝟙 T)).1 (by
  have hid:L.presheaf.map (𝟙 T).op e.1=e.1:=by rw[op_id,map_id_apply]
  change L.smul T (xn L e s) (L.presheaf.map (𝟙 T).op e.1) =
   L.smul T r (L.presheaf.map (𝟙 T).op e.1)
  rw[hid,yJ,hr])
lemma wt {X:Scheme.{0}ᵒᵖ ⥤ Type} (L:SpaceModule X) {T:SpaceOver X}
 (e:xv L T):xn L e e.1=1 :=
 zx L e (by rw[map_one];rfl)
lemma kg {X:Scheme.{0}ᵒᵖ ⥤ Type} (L:SpaceModule X) {T:SpaceOver X}
 (e:xv L T) (s₁ s₂:L.presheaf.obj (op T)) :
 xn L e (s₁ + s₂)=xn L e s₁ + xn L e s₂ :=
 zx L e (by
  rw[map_add]
  exact (AddMonoidHom.add_apply _ _ e.1).trans (congrArg₂ (· + ·) (yJ L e s₁) (yJ L e s₂)))
lemma qX {X:Scheme.{0}ᵒᵖ ⥤ Type} (L:SpaceModule X) {T:SpaceOver X}
 (e:xv L T) (r : Γ(T.dom, ⊤)) (s:L.presheaf.obj (op T)) :
 xn L e (L.smul T r s)=r*xn L e s :=
 zx L e (by
  rw[map_mul];change L.smul T r (L.smul T (xn L e s) e.1) = _;rw[yJ])
lemma y4 {X:Scheme.{0}ᵒᵖ ⥤ Type} (L:SpaceModule X) {V T:SpaceOver X}
 (g:V⟶T) (e:xv L T) (s:L.presheaf.obj (op T)) :
 xn L (xk g e) (L.presheaf.map g.op s)=g.1.appTop.hom (xn L e s) :=
 zx L (xk g e) (by
  change L.smul V (g.1.appTop.hom (xn L e s)) (L.presheaf.map g.op e.1) = _;rw[← L.map_smul,yJ])
lemma ze {X:Scheme.{0}ᵒᵖ ⥤ Type} (L:SpaceModule X) {T:SpaceOver X}
 (e₁ e₂:xv L T) (s:L.presheaf.obj (op T)) :
 xn L e₁ s=xn L e₂ s*xn L e₁ e₂.1 :=
 zx L e₁ (by
  rw[map_mul];change L.smul T (xn L e₂ s) (L.smul T (xn L e₁ e₂.1) e₁.1)=s;rw[yJ,yJ])
noncomputable def q2 {X:Scheme.{0}ᵒᵖ ⥤ Type} (L:SpaceModule X) {T:SpaceOver X}
 (e₁ e₂:xv L T) : Γ(T.dom, ⊤)ˣ where
 val:=xn L e₁ e₂.1
 inv:=xn L e₂ e₁.1
 val_inv:=by rw[mul_comm,← ze,wt]
 inv_val:=by rw[mul_comm,← ze,wt]
lemma yU {X:Scheme.{0}ᵒᵖ ⥤ Type} (L:SpaceModule X) {Q:Scheme.{0}} {a b:yoneda.obj Q⟶X} (hab:a=b)
 (e:xv L ⟨Q,b⟩) (s:L.presheaf.obj (op ⟨Q,b⟩)) :
 xn L (xk (reindexMor hab) e) (L.presheaf.map (reindexMor hab).op s) =
  xn L e s:=by
 rw[y4];change (Scheme.Hom.appTop (𝟙 Q)).hom _ = _;rw[id_appTop];rfl
noncomputable def x4 {X:Scheme.{0}ᵒᵖ ⥤ Type} (L:SpaceModule X)
 {W:Scheme.{0}} {eW:yoneda.obj W⟶X} (e₀:xv L ⟨W,eW⟩)
 {Q:Scheme.{0}} (q₁ q₂:Q⟶W) (hq:yoneda.map q₁ ≫ eW=yoneda.map q₂ ≫ eW) :
 Γ(Q, ⊤) :=
 let Qov:SpaceOver X:=⟨Q,yoneda.map q₂ ≫ eW⟩
 xn L (xk (⟨q₂,rfl⟩:Qov⟶⟨W,eW⟩) e₀) (xk (⟨q₁,hq⟩:Qov⟶⟨W,eW⟩) e₀).1
lemma yS {X:Scheme.{0}ᵒᵖ ⥤ Type} (L:SpaceModule X)
 {W:Scheme.{0}} {eW:yoneda.obj W⟶X} (e₀:xv L ⟨W,eW⟩)
 {Q:Scheme.{0}} {q₁ q₂ q₁' q₂':Q⟶W} (h₁:q₁ = q₁') (h₂:q₂ = q₂')
 (hq:yoneda.map q₁ ≫ eW=yoneda.map q₂ ≫ eW)
 (hq':yoneda.map q₁'≫eW=yoneda.map q₂'≫eW) :
 x4 L e₀ q₁ q₂ hq=x4 L e₀ q₁' q₂' hq':=by
 subst h₁;subst h₂;rfl
lemma ki {X:Scheme.{0}ᵒᵖ ⥤ Type} (L:SpaceModule X)
 {W:Scheme.{0}} {eW:yoneda.obj W⟶X} (e₀:xv L ⟨W,eW⟩)
 {Q:Scheme.{0}} (q₁ q₂:Q⟶W) (hq:yoneda.map q₁ ≫ eW=yoneda.map q₂ ≫ eW) :
 x4 L e₀ q₁ q₂ hq*x4 L e₀ q₂ q₁ hq.symm=1:=by
 let Q₂:SpaceOver X:=⟨Q,yoneda.map q₂ ≫ eW⟩;let Q₁:SpaceOver X:=⟨Q,yoneda.map q₁ ≫ eW⟩
 have h21:x4 L e₀ q₂ q₁ hq.symm = xn L (xk (⟨q₁,hq⟩:Q₂ ⟶ ⟨W,eW⟩) e₀)
   (xk (⟨q₂,rfl⟩:Q₂ ⟶ ⟨W,eW⟩) e₀).1:=by
  rw[← yU L hq (xk (⟨q₁,hq⟩:Q₂ ⟶ ⟨W,eW⟩) e₀) (xk (⟨q₂,rfl⟩:Q₂ ⟶ ⟨W,eW⟩) e₀).1,xT]
  have ha:reindexMor hq≫(⟨q₁,hq⟩:Q₂ ⟶ ⟨W,eW⟩)=(⟨q₁,rfl⟩:Q₁ ⟶ ⟨W,eW⟩) :=Subtype.ext (id_comp q₁)
  have hb:L.presheaf.map (reindexMor hq).op (L.presheaf.map (op (⟨q₂,rfl⟩:Q₂ ⟶ ⟨W,eW⟩)) e₀.1) =
   L.presheaf.map (op (⟨q₂,hq.symm⟩:Q₁ ⟶ ⟨W,eW⟩)) e₀.1:=by
   rw[← map_comp_apply];congr 2
  rw[ha];exact (congrArg (xn L _) hb).symm
 rw[h21];exact (q2 L (xk (⟨q₂,rfl⟩:Q₂ ⟶ ⟨W,eW⟩) e₀) (xk (⟨q₁,hq⟩:Q₂ ⟶ ⟨W,eW⟩) e₀)).val_inv
lemma kd {X:Scheme.{0}ᵒᵖ ⥤ Type} (L:SpaceModule X)
 {W:Scheme.{0}} {eW:yoneda.obj W⟶X} (e₀:xv L ⟨W,eW⟩)
 {Q:Scheme.{0}} (q₁ q₂ q₃:Q⟶W)
 (h12:yoneda.map q₁ ≫ eW=yoneda.map q₂ ≫ eW)
 (h23:yoneda.map q₂ ≫ eW=yoneda.map q₃ ≫ eW) :
 x4 L e₀ q₂ q₃ h23*x4 L e₀ q₁ q₂ h12 =
  x4 L e₀ q₁ q₃ (h12.trans h23):=by
 let Q₃:SpaceOver X:=⟨Q,yoneda.map q₃ ≫ eW⟩;let Q₂:SpaceOver X:=⟨Q,yoneda.map q₂ ≫ eW⟩
 have h12':x4 L e₀ q₁ q₂ h12 = xn L (xk (⟨q₂,h23⟩:Q₃ ⟶ ⟨W,eW⟩) e₀)
   (xk (⟨q₁,h12.trans h23⟩:Q₃ ⟶ ⟨W,eW⟩) e₀).1:=by
  rw[← yU L h23 (xk (⟨q₂,h23⟩:Q₃ ⟶ ⟨W,eW⟩) e₀) (xk (⟨q₁,h12.trans h23⟩:Q₃ ⟶ ⟨W,eW⟩) e₀).1,xT]
  have ha:reindexMor h23≫(⟨q₂,h23⟩:Q₃ ⟶ ⟨W,eW⟩)=(⟨q₂,rfl⟩:Q₂ ⟶ ⟨W,eW⟩) :=Subtype.ext (id_comp q₂)
  have hb:L.presheaf.map (reindexMor h23).op
   (L.presheaf.map (op (⟨q₁,h12.trans h23⟩:Q₃ ⟶ ⟨W,eW⟩)) e₀.1) =
   L.presheaf.map (op (⟨q₁,h12⟩:Q₂ ⟶ ⟨W,eW⟩)) e₀.1:=by
   rw[← map_comp_apply];congr 2
  rw[ha];exact (congrArg (xn L _) hb).symm
 rw[h12'];change xn L _ _ * _ = xn L _ _;rw[mul_comm,← ze]
lemma z9 {X:Scheme.{0}ᵒᵖ ⥤ Type} (L:SpaceModule X)
 {W:Scheme.{0}} {eW:yoneda.obj W⟶X} (e₀:xv L ⟨W,eW⟩)
 {Q' Q:Scheme.{0}} (k:Q'⟶Q) (q₁ q₂:Q⟶W)
 (hq:yoneda.map q₁ ≫ eW=yoneda.map q₂ ≫ eW) :
 k.appTop.hom (x4 L e₀ q₁ q₂ hq) = x4 L e₀ (k≫q₁) (k≫q₂)
   (by rw[yoneda.map_comp,yoneda.map_comp,assoc,assoc,hq]):=by
 let Q₂:SpaceOver X:=⟨Q,yoneda.map q₂ ≫ eW⟩;let Q'₂:SpaceOver X:=⟨Q',yoneda.map (k≫q₂)≫eW⟩
 let k':Q'₂ ⟶ Q₂:=⟨k,by dsimp only[Q₂,Q'₂];rw[yoneda.map_comp,assoc]⟩
 have h1:=(y4 L k' (xk (⟨q₂,rfl⟩:Q₂ ⟶ ⟨W,eW⟩) e₀) (xk (⟨q₁,hq⟩:Q₂ ⟶ ⟨W,eW⟩) e₀).1).symm
 refine h1.trans ?_
 rw[xT];have ha:k'≫(⟨q₂,rfl⟩:Q₂ ⟶ ⟨W,eW⟩)=⟨k≫q₂,rfl⟩:=Subtype.ext rfl
 have hb:L.presheaf.map k'.op (xk (⟨q₁,hq⟩:Q₂ ⟶ ⟨W,eW⟩) e₀).1 =
  (xk (⟨k≫q₁,by dsimp only[Q'₂];rw[yoneda.map_comp,yoneda.map_comp,assoc,assoc,hq]⟩:Q'₂ ⟶ ⟨W,eW⟩)
    e₀).1:=by
  change L.presheaf.map k'.op (L.presheaf.map _ e₀.1)=L.presheaf.map _ e₀.1
  rw[← map_comp_apply];congr 2
 rw[ha];exact congrArg (xn L _) hb
lemma vP {T:Scheme.{0}} (R:Presieve T) (het:∀ ⦃V:Scheme.{0}⦄ (g:V⟶T),R g→Etale g)
 (hsurj:∀ x:T, ∃ (V:Scheme.{0}) (g:V⟶T),R g∧x∈Set.range g.base)
 (sf:∀ ⦃V:Scheme.{0}⦄ (g:V⟶T),R g → Γ(V, ⊤))
 (hcomp:∀ ⦃V₁ V₂ W:Scheme.{0}⦄ (g₁:V₁ ⟶ T) (g₂:V₂ ⟶ T) (h₁:W⟶V₁) (h₂:W⟶V₂) (hg₁:R g₁) (hg₂:R g₂),
  h₁ ≫ g₁ = h₂ ≫ g₂ → h₁.appTop.hom (sf g₁ hg₁)=h₂.appTop.hom (sf g₂ hg₂)) :
 ∃! s : Γ(T, ⊤), ∀ ⦃V:Scheme.{0}⦄ (g:V⟶T) (hg:R g),g.appTop.hom s=sf g hg:=by
 have qc6:Scheme.etaleTopology≤Scheme.fppfTopology :=Precoverage.toGrothendieck_mono fun _ _ hR =>
   ⟨hR.1,fun {_} f hf=>let _:Etale f:=hR.2 hf;⟨inferInstance,inferInstance⟩⟩
 let q6:∀ Y:Scheme.{0}, Γ(Y, ⊤) ≃ (Y⟶Spec (.of (Polynomial ℤ))):=fun Y =>
  { toFun:=fun s=>Y.toSpecΓ ≫Spec.map (ofHom (Polynomial.eval₂RingHom (Int.castRingHom _) s))
    invFun:=fun g=>((ΓSpecIso (.of (Polynomial ℤ))).inv≫g.appTop).hom Polynomial.X
    left_inv:=fun s=>by
     dsimp only
     rw[comp_appTop,← assoc,← ΓSpecIso_inv_naturality,
      assoc,Scheme.toSpecΓ_appTop,Iso.inv_hom_id,comp_id]
     exact Polynomial.eval₂_X _ s
    right_inv:=fun g=>by
     dsimp only
     have kW:ofHom (Polynomial.eval₂RingHom (Int.castRingHom _)
      (((ΓSpecIso (.of (Polynomial ℤ))).inv≫g.appTop).hom Polynomial.X)) =
      (ΓSpecIso (.of (Polynomial ℤ))).inv≫g.appTop :=
      hom_ext (Polynomial.ringHom_ext'
       (RingHom.ext fun n=>(map_intCast _ n).trans (map_intCast _ n).symm)
       (Polynomial.eval₂_X _ _))
     rw[kW,Spec.map_comp,← Scheme.toSpecΓ_naturality_assoc g];simp }
 have hnat:∀ {Y Z:Scheme.{0}} (g:Y⟶Z) (s : Γ(Z, ⊤)),
  g≫q6 Z s=q6 Y (g.appTop.hom s):=fun g s=>by
  dsimp only[q6,Equiv.coe_fn_mk];rw[Scheme.toSpecΓ_naturality_assoc g,← Spec.map_comp]
  congr 2;apply hom_ext;refine Polynomial.ringHom_ext' (RingHom.ext fun n => ?_) ?_
  · simp only[CommRingCat.hom_comp,CommRingCat.hom_ofHom,RingHom.comp_apply,
     Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C]
    exact map_intCast g.appTop.hom n
  · simp only[CommRingCat.hom_comp,CommRingCat.hom_ofHom,RingHom.comp_apply,
     Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X]
 have hsh:Presieve.IsSheaf Scheme.etaleTopology (yoneda.obj (Spec (.of (Polynomial ℤ)))) :=
  fun E S hS=>GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _ S (qc6 E hS)
 have w1:R∈(Scheme.precoverage @Etale).coverings T :=
  ⟨fun x=>let ⟨V,g,hg,hx⟩:=hsurj x;⟨V,Scheme.forget.map g,Presieve.map.of hg,hx⟩,
   fun {_} g hg=>het g hg⟩
 let qbf:Presieve.FamilyOfElements (yoneda.obj (Spec (.of (Polynomial ℤ)))) R :=
  fun V g hg=>q6 V (sf g hg)
 have hfc:qbf.Compatible:=fun Y₁ Y₂ Z h₁ h₂ g₁ g₂ hg₁ hg₂ heq=>by
  show h₁ ≫ q6 Y₁ (sf g₁ hg₁)=h₂ ≫ q6 Y₂ (sf g₂ hg₂)
  rw[hnat,hnat,hcomp g₁ g₂ h₁ h₂ hg₁ hg₂ heq]
 obtain ⟨φ,hφ,yz⟩:=((Presieve.isSheafFor_iff_generate R).mpr
  (hsh _ (Precoverage.generate_mem_toGrothendieck w1))) qbf hfc
 refine ⟨(q6 T).symm φ,fun V g hg=>(q6 V).injective ?_,fun s' hs'=>(q6 T).injective ?_⟩
 · rw[← hnat,apply_symm_apply];exact hφ g hg
 · rw[apply_symm_apply]
   exact yz (q6 T s') fun V g hg=>(hnat g s').trans (congrArg (q6 V) (hs' g hg))
lemma qq {P T:Scheme.{0}} (p:P⟶T) [Etale p] [Surjective p] (r : Γ(P, ⊤))
 (hcomp:∀ (Q:Scheme.{0}) (h₁ h₂:Q⟶P),h₁ ≫ p=h₂ ≫ p →h₁.appTop.hom r=h₂.appTop.hom r) :
 ∃! s : Γ(T, ⊤),p.appTop.hom s=r:=by
 let R:Presieve T:=fun V g=>∃ e:P=V,eqToHom e.symm≫p=g
 obtain ⟨s,hs,yz⟩:=vP R
  (fun V g ⟨e,hg⟩=>by subst e;rw[← hg];simp only[eqToHom_refl,id_comp];infer_instance)
  (fun x=>let ⟨y,hy⟩:=(inferInstance:Surjective p).1 x
   ⟨P,p,⟨rfl,id_comp p⟩,y,hy⟩)
  (fun _ _ hg=>(eqToHom hg.choose.symm).appTop.hom r)
  (fun _ _ Q _ _ h₁ h₂ hg₁ hg₂ heq=>by
   have ha1:h₁.appTop.hom ((eqToHom hg₁.choose.symm).appTop.hom r) =
    (h₁ ≫ eqToHom hg₁.choose.symm).appTop.hom r:=by rw[comp_appTop];rfl
   have ha2:h₂.appTop.hom ((eqToHom hg₂.choose.symm).appTop.hom r) =
    (h₂ ≫ eqToHom hg₂.choose.symm).appTop.hom r:=by rw[comp_appTop];rfl
   rw[ha1,ha2];refine hcomp Q _ _ ?_
   rw[assoc,hg₁.choose_spec,assoc,hg₂.choose_spec,heq])
 refine ⟨s, ?_,fun s' hs'=>yz s' fun V g hg => ?_⟩
 · simpa only[eqToHom_refl,id_appTop,CommRingCat.hom_id,RingHom.id_apply] using hs p ⟨rfl,id_comp p⟩
 · have qc1:∀ (e:P=V),eqToHom e.symm≫p=g →
    g.appTop.hom s'=(eqToHom e.symm).appTop.hom r:=fun e he=>by
    subst e;rw[← he,comp_appTop,CommRingCat.comp_apply,hs']
   exact qc1 hg.choose hg.choose_spec
section CoverPow
variable {X:Scheme.{0}ᵒᵖ ⥤ Type} (L:SpaceModule X) {W:Scheme.{0}}
 (eW:yoneda.obj W⟶X) (heW:IsSpaceEtaleCover eW) (e₀:xv L ⟨W,eW⟩)
noncomputable def xR (T:SpaceOver X):Scheme.{0}:=(heW T.dom T.map).choose
noncomputable def xi (T:SpaceOver X):xR eW heW T⟶T.dom :=(heW T.dom T.map).choose_spec.choose
noncomputable def xr (T:SpaceOver X):xR eW heW T⟶W :=
 yonedaEquiv (heW T.dom T.map).choose_spec.choose_spec.choose
lemma xj (T:SpaceOver X) :
 IsPullback (yoneda.map (xi eW heW T)) (yoneda.map (xr eW heW T)) T.map eW:=by
 exact (xS _).symm▸(heW T.dom T.map).choose_spec.choose_spec.choose_spec.1
lemma y9 (T:SpaceOver X):Etale (xi eW heW T) :=
 (heW T.dom T.map).choose_spec.choose_spec.choose_spec.2.1
lemma uj (T:SpaceOver X):Surjective (xi eW heW T) :=
 (heW T.dom T.map).choose_spec.choose_spec.choose_spec.2.2
noncomputable def xy {T₁ T₂:SpaceOver X} (k:T₁ ⟶ T₂) :
 xR eW heW T₁ ⟶ xR eW heW T₂ :=
 yonedaEquiv ((xj eW heW T₂).lift (yoneda.map (xi eW heW T₁ ≫ k.1)) (yoneda.map (xr eW heW T₁))
  (by rw[yoneda.map_comp,assoc,k.2,(xj eW heW T₁).w]))
lemma xJ {T₁ T₂:SpaceOver X} (k:T₁ ⟶ T₂) :
 xy eW heW k≫xi eW heW T₂ = xi eW heW T₁ ≫ k.1 :=
 yoneda.map_injective (by
  rw[yoneda.map_comp];dsimp only[xy];rw[xS];exact lift_fst _ _ _ _)
lemma yd {T₁ T₂:SpaceOver X} (k:T₁ ⟶ T₂) :
 xy eW heW k≫xr eW heW T₂ = xr eW heW T₁ :=
 yoneda.map_injective (by
  rw[yoneda.map_comp];dsimp only[xy];rw[xS];exact lift_snd _ _ _ _)
lemma qak (T:SpaceOver X):xy eW heW (𝟙 T) = 𝟙 (xR eW heW T) :=
 yoneda.map_injective ((xj eW heW T).hom_ext
  (by rw[← yoneda.map_comp,xJ];change yoneda.map (_ ≫ 𝟙 T.dom) = _;simp)
  (by rw[← yoneda.map_comp,yd,yoneda.map_id,id_comp]))
lemma kJ {T₁ T₂ T₃:SpaceOver X} (k₁:T₁ ⟶ T₂) (k₂:T₂ ⟶ T₃) :
 xy eW heW (k₁ ≫ k₂)=xy eW heW k₁ ≫ xy eW heW k₂ :=
 yoneda.map_injective ((xj eW heW T₃).hom_ext (by
   simp only[← yoneda.map_comp,xJ];congr 1;rw[assoc,xJ,← assoc,xJ,assoc];rfl)
  (by rw[← yoneda.map_comp,yd,yoneda.map_comp,assoc,← yoneda.map_comp,yd,← yoneda.map_comp,yd]))
lemma yY {T:SpaceOver X} {Q:Scheme.{0}} {h₁ h₂:Q⟶xR eW heW T}
 (hh:h₁ ≫ xi eW heW T=h₂ ≫ xi eW heW T) :
 yoneda.map (h₁ ≫ xr eW heW T)≫eW=yoneda.map (h₂ ≫ xr eW heW T)≫eW:=by
 rw[yoneda.map_comp,yoneda.map_comp,assoc,assoc, ← (xj eW heW T).w,← assoc,← assoc,
  ← yoneda.map_comp,← yoneda.map_comp,hh]
def zc (m : ℕ) (T:SpaceOver X):Type :={r : Γ(xR eW heW T, ⊤) //
  ∀ (Q:Scheme.{0}) (h₁ h₂:Q⟶xR eW heW T) (hh:h₁ ≫ xi eW heW T=h₂ ≫ xi eW heW T),h₂.appTop.hom r =
    (x4 L e₀ (h₁ ≫ xr eW heW T) (h₂ ≫ xr eW heW T) (yY eW heW hh))^m*h₁.appTop.hom r}
noncomputable instance qP (m : ℕ) (T:SpaceOver X) :
 AddCommGroup (zc L eW heW e₀ m T) where
 zero:=⟨0,fun _ _ _ _=>by rw[map_zero,map_zero,mul_zero]⟩
 add a b:=⟨a.1+b.1,fun Q h₁ h₂ hh=>by
  rw[map_add,map_add,a.2 Q h₁ h₂ hh,b.2 Q h₁ h₂ hh,mul_add]⟩
 neg a:=⟨-a.1,fun Q h₁ h₂ hh=>by rw[map_neg,map_neg,a.2 Q h₁ h₂ hh,mul_neg]⟩
 sub a b:=⟨a.1 - b.1,fun Q h₁ h₂ hh=>by
  rw[map_sub,map_sub,a.2 Q h₁ h₂ hh,b.2 Q h₁ h₂ hh,mul_sub]⟩
 nsmul n a:=⟨n • a.1,fun Q h₁ h₂ hh=>by
  rw[map_nsmul,map_nsmul,a.2 Q h₁ h₂ hh,mul_smul_comm]⟩
 zsmul n a:=⟨n • a.1,fun Q h₁ h₂ hh=>by
  rw[map_zsmul,map_zsmul,a.2 Q h₁ h₂ hh,mul_smul_comm]⟩
 add_assoc _ _ _:=Subtype.ext (add_assoc _ _ _)
 zero_add _:=Subtype.ext (zero_add _)
 add_zero _:=Subtype.ext (add_zero _)
 add_comm _ _:=Subtype.ext (add_comm _ _)
 neg_add_cancel _:=Subtype.ext (neg_add_cancel _)
 sub_eq_add_neg _ _:=Subtype.ext (sub_eq_add_neg _ _)
 nsmul_zero _:=Subtype.ext (zero_nsmul _)
 nsmul_succ _ _:=Subtype.ext (succ_nsmul _ _)
 zsmul_zero' _:=Subtype.ext (zero_zsmul _)
 zsmul_succ' _ _:=Subtype.ext (SubNegMonoid.zsmul_succ' _ _)
 zsmul_neg' _ _:=Subtype.ext (SubNegMonoid.zsmul_neg' _ _)
noncomputable def vK (m : ℕ):(SpaceOver X)ᵒᵖ ⥤ AddCommGrpCat.{0} :=
 { obj:=fun T=>AddCommGrpCat.of (zc L eW heW e₀ m T.unop)
   map:=fun {T₂ T₁} k=>AddCommGrpCat.ofHom
    { toFun:=fun s=>⟨(xy eW heW k.unop).appTop.hom s.1,fun Q h₁ h₂ hh=>by
       have hh2:(h₁ ≫ xy eW heW k.unop)≫xi eW heW T₂.unop =
        (h₂ ≫ xy eW heW k.unop)≫xi eW heW T₂.unop:=by
        rw[assoc,assoc,xJ,← assoc,hh,assoc]
       have hs2:=s.2 Q (h₁ ≫ xy eW heW k.unop) (h₂ ≫ xy eW heW k.unop) hh2
       have ha:∀ h:Q⟶xR eW heW T₁.unop,(h≫xy eW heW k.unop).appTop.hom s.1 =
         h.appTop.hom ((xy eW heW k.unop).appTop.hom s.1):=fun h=>by
        rw[comp_appTop];rfl
       rw[ha,ha] at hs2;refine hs2.trans ?_
       have qfp:∀ h:Q⟶xR eW heW T₁.unop,
        (h≫xy eW heW k.unop)≫xr eW heW T₂.unop=h≫xr eW heW T₁.unop :=
        fun h=>by rw[assoc,yd]
       congr 2;exact yS L e₀ (qfp h₁) (qfp h₂) _ _⟩
      map_zero':=Subtype.ext (map_zero _)
      map_add':=fun _ _=>Subtype.ext (map_add _ _ _) }
   map_id:=fun T=>by
    apply AddCommGrpCat.ext;intro s;apply Subtype.ext
    show (xy eW heW (𝟙 T.unop)).appTop.hom s.1=s.1
    rw[qak,id_appTop];rfl
   map_comp:=fun k₁ k₂=>by
    apply AddCommGrpCat.ext;intro s;apply Subtype.ext
    show (xy eW heW (k₂.unop≫k₁.unop)).appTop.hom s.1 =
     (xy eW heW k₂.unop).appTop.hom ((xy eW heW k₁.unop).appTop.hom s.1)
    rw[kJ,comp_appTop];rfl }
lemma yr (T:SpaceOver X) :
 Injective (xi eW heW T).appTop.hom:=fun a b hab=>by
 have _:Etale (xi eW heW T):=y9 eW heW T;have _:Surjective (xi eW heW T):=uj eW heW T
 have hu:=(qq (xi eW heW T) ((xi eW heW T).appTop.hom a) (fun _ _ _ h=>by
  rw[← CommRingCat.comp_apply,← comp_appTop,h,comp_appTop,CommRingCat.comp_apply])).choose_spec.2
 exact (hu a rfl).trans (hu b hab.symm).symm
lemma vD (m : ℕ) :
 Presheaf.IsSheaf (spaceBigEtaleTopology X) (vK L eW heW e₀ m):=by
 refine yO _ ?_
 intro T R ⟨hRet,hRsurj⟩ x hx;refine (by
  let PT:=xR eW heW T
  let RP:Presieve PT:=fun Z l =>
   Etale l∧∃ (Y:SpaceOver X) (f:Y⟶T) (_:R f) (u:Z⟶xR eW heW Y),u≫xy eW heW f=l
  have qbs:∀ {Z:Scheme.{0}} {l:Z⟶PT} (Y₁:SpaceOver X) (f₁:Y₁ ⟶ T) (hf₁:R f₁) (u₁:Z⟶xR eW heW Y₁)
   (hu₁:u₁ ≫ xy eW heW f₁ = l)
   (Y₂:SpaceOver X) (f₂:Y₂ ⟶ T) (hf₂:R f₂) (u₂:Z⟶xR eW heW Y₂)
   (hu₂:u₂ ≫ xy eW heW f₂ = l),
   u₁.appTop.hom (x f₁ hf₁).1=u₂.appTop.hom (x f₂ hf₂).1:=by
   intro Z l Y₁ f₁ hf₁ u₁ hu₁ Y₂ f₂ hf₂ u₂ hu₂
   let Zov:SpaceOver X:=⟨Z,yoneda.map (l≫xi eW heW T)≫T.map⟩
   let j₁:Zov⟶Y₁:=⟨u₁ ≫ xi eW heW Y₁,by
    rw[← f₁.2,← assoc,← yoneda.map_comp,assoc,← xJ, ← assoc,hu₁]⟩
   let j₂:Zov⟶Y₂:=⟨u₂ ≫ xi eW heW Y₂,by
    rw[← f₂.2,← assoc,← yoneda.map_comp,assoc,← xJ, ← assoc,hu₂]⟩
   have hj:j₁ ≫ f₁ = j₂ ≫ f₂:=Subtype.ext (by
    show (u₁ ≫ xi eW heW Y₁)≫f₁.1=(u₂ ≫ xi eW heW Y₂)≫f₂.1
    rw[assoc,← xJ,← assoc,hu₁,assoc,← xJ,← assoc,hu₂])
   have hxc:(xy eW heW j₁).appTop.hom (x f₁ hf₁).1 =
    (xy eW heW j₂).appTop.hom (x f₂ hf₂).1 :=
    congrArg Subtype.val (hx j₁ j₂ hf₁ hf₂ hj)
   apply yr eW heW Zov
   have uM:∀ (Y:SpaceOver X) (f:Y⟶T) (hf:R f) (u:Z⟶xR eW heW Y)
    (hu:u≫xy eW heW f=l) (j:Zov⟶Y) (hj1:j.1=u≫xi eW heW Y),
    (xi eW heW Zov).appTop.hom (u.appTop.hom (x f hf).1) =
     (x4 L e₀ (xr eW heW Zov) (xi eW heW Zov≫l≫xr eW heW T)
      (by rw[yoneda.map_comp,yoneda.map_comp,assoc,assoc,
           ← (xj eW heW T).w,← assoc,← yoneda.map_comp,
           ← assoc];exact (xj eW heW Zov).w.symm))^m *
      (xy eW heW j).appTop.hom (x f hf).1:=by
    intro Y f hf u hu j hj1
    have h1:(xi eW heW Zov).appTop.hom (u.appTop.hom (x f hf).1) =
     (xi eW heW Zov≫u).appTop.hom (x f hf).1:=by rw[comp_appTop];rfl
    have hhh:xy eW heW j≫xi eW heW Y =
     (xi eW heW Zov≫u)≫xi eW heW Y:=by
     rw[xJ,hj1,assoc]
    rw[h1,(x f hf).2 _ (xy eW heW j) (xi eW heW Zov≫u) hhh];congr 2
    have ha:xy eW heW j≫xr eW heW Y=xr eW heW Zov:=yd eW heW j
    have hb:(xi eW heW Zov≫u)≫xr eW heW Y =
     xi eW heW Zov≫l≫xr eW heW T:=by
     rw[← hu,assoc,assoc,yd]
    exact yS L e₀ ha hb _ _
   rw[uM Y₁ f₁ hf₁ u₁ hu₁ j₁ rfl,uM Y₂ f₂ hf₂ u₂ hu₂ j₂ rfl,hxc]
  have qa0:∀ z:PT, ∃ (Z:Scheme.{0}) (l:Z⟶PT),
   RP l∧z∈Set.range l.base:=fun z=>by
   obtain ⟨Y,f,hf,y,hy⟩:=hRsurj ((xi eW heW T).base z);have _:Etale f.1:=hRet f hf
   let Z:=pullback (xi eW heW T) f.1;let l:Z⟶PT:=pullback.fst (xi eW heW T) f.1
   let qY:Z⟶Y.dom:=pullback.snd (xi eW heW T) f.1;have _:Etale l:=inferInstance
   let u:Z⟶xR eW heW Y:=yonedaEquiv ((xj eW heW Y).lift
    (yoneda.map qY) (yoneda.map (l≫xr eW heW T))
    (by rw[yoneda.map_comp,assoc,← (xj eW heW T).w, ← assoc,← yoneda.map_comp,pullback.condition,
         yoneda.map_comp,assoc,f.2]))
   have hul:u≫xy eW heW f=l:=yoneda.map_injective ((xj eW heW T).hom_ext
     (by rw[← yoneda.map_comp,assoc,xJ,← assoc]
         have hu1:u≫xi eW heW Y=qY:=yoneda.map_injective (by
          rw[yoneda.map_comp];dsimp only[u];rw[xS];exact lift_fst _ _ _ _)
         rw[hu1,← pullback.condition,yoneda.map_comp])
     (by rw[← yoneda.map_comp,assoc,yd]
         dsimp only[u];rw[yoneda.map_comp,xS];exact lift_snd _ _ _ _))
   obtain ⟨zw,hzw,_⟩:=Scheme.Pullback.exists_preimage_pullback z y hy.symm
   exact ⟨Z,l,⟨inferInstance,Y,f,hf,u,hul⟩,zw,hzw⟩
  obtain ⟨sf,hsf⟩:∃ sf:∀ ⦃Z:Scheme.{0}⦄ (l:Z⟶PT),RP l → Γ(Z, ⊤),∀ {Z:Scheme.{0}} {l:Z⟶PT} (hl:RP l)
    (Y:SpaceOver X) (f:Y⟶T) (hf:R f) (u:Z⟶xR eW heW Y),
    u≫xy eW heW f=l→sf l hl=u.appTop.hom (x f hf).1 :=
   ⟨fun _ _ hl=>hl.2.choose_spec.choose_spec.choose_spec.choose.appTop.hom
    (x hl.2.choose_spec.choose hl.2.choose_spec.choose_spec.choose).1,
    fun hl Y f hf u hu =>
     qbs _ _ _ _ hl.2.choose_spec.choose_spec.choose_spec.choose_spec Y f hf u hu⟩
  obtain ⟨r,hr,yz⟩:=vP RP (fun _ _ hl=>hl.1) qa0 sf
   (fun Z₁ Z₂ Q l₁ l₂ k₁ k₂ hl₁ hl₂ hkl=>by
    obtain ⟨hp₁,Y₁,f₁,hf₁,u₁,hu₁⟩:=hl₁;obtain ⟨hp₂,Y₂,f₂,hf₂,u₂,hu₂⟩:=hl₂
    rw[hsf ⟨hp₁,Y₁,f₁,hf₁,u₁,hu₁⟩ Y₁ f₁ hf₁ u₁ hu₁,hsf ⟨hp₂,Y₂,f₂,hf₂,u₂,hu₂⟩ Y₂ f₂ hf₂ u₂ hu₂]
    have ha1:k₁.appTop.hom (u₁.appTop.hom (x f₁ hf₁).1) =
     (k₁ ≫ u₁).appTop.hom (x f₁ hf₁).1:=by rw[comp_appTop];rfl
    have ha2:k₂.appTop.hom (u₂.appTop.hom (x f₂ hf₂).1) =
     (k₂ ≫ u₂).appTop.hom (x f₂ hf₂).1:=by rw[comp_appTop];rfl
    rw[ha1,ha2]
    exact qbs Y₁ f₁ hf₁ (k₁ ≫ u₁) (by rw[assoc,hu₁]) Y₂ f₂ hf₂ (k₂ ≫ u₂) (by rw[assoc,hu₂,hkl]))
  have qem:∀ (Q:Scheme.{0}) (h₁ h₂:Q⟶PT) (hh:h₁ ≫ xi eW heW T=h₂ ≫ xi eW heW T),h₂.appTop.hom r =
    (x4 L e₀ (h₁ ≫ xr eW heW T) (h₂ ≫ xr eW heW T)
     (yY eW heW hh))^m*h₁.appTop.hom r:=fun Q h₁ h₂ hh=>by
   let RQ:Presieve Q:=fun Z k =>
    Etale k∧∃ (Y:SpaceOver X) (f:Y⟶T) (_:R f) (u₁ u₂:Z⟶xR eW heW Y),
     u₁ ≫ xy eW heW f=k≫h₁ ∧ u₂ ≫ xy eW heW f=k≫h₂
   have qaX:∀ q:Q, ∃ (Z:Scheme.{0}) (k:Z⟶Q),
    RQ k∧q∈Set.range k.base:=fun q=>by
    obtain ⟨Y,f,hf,y,hy⟩:=hRsurj ((h₁ ≫ xi eW heW T).base q);have _:Etale f.1:=hRet f hf
    let Z:=pullback (h₁ ≫ xi eW heW T) f.1;let k:Z⟶Q:=pullback.fst _ _
    let qY:Z⟶Y.dom:=pullback.snd _ _;have _:Etale k:=inferInstance
    have mkU:∀ (h:Q⟶PT),h≫xi eW heW T=h₁ ≫ xi eW heW T →
     ∃ u:Z⟶xR eW heW Y,u≫xy eW heW f=k≫h:=fun h heqh=>by
     let u:Z⟶xR eW heW Y:=yonedaEquiv ((xj eW heW Y).lift
      (yoneda.map qY) (yoneda.map ((k≫h)≫xr eW heW T))
      (by rw[yoneda.map_comp,assoc,← (xj eW heW T).w, ← assoc,← yoneda.map_comp,assoc,heqh,
           pullback.condition,yoneda.map_comp,assoc,f.2]))
     refine ⟨u,yoneda.map_injective ((xj eW heW T).hom_ext ?_ ?_)⟩
     · have hu1:u≫xi eW heW Y=qY:=yoneda.map_injective (by
        rw[yoneda.map_comp,xS];exact lift_fst _ _ _ _)
       rw[yoneda.map_comp,assoc,← yoneda.map_comp (xy eW heW f),xJ,
        yoneda.map_comp,← assoc,← yoneda.map_comp,hu1,
        ← yoneda.map_comp qY,← pullback.condition]
       show yoneda.map (k≫(h₁ ≫ xi eW heW T)) = _
       rw[← heqh,← assoc,yoneda.map_comp]
     · have hu2:u≫xr eW heW Y=(k≫h)≫xr eW heW T:=yoneda.map_injective (by
        rw[yoneda.map_comp,xS];exact lift_snd _ _ _ _)
       rw[yoneda.map_comp,assoc,← yoneda.map_comp (xy eW heW f),yd,
        ← yoneda.map_comp,hu2,yoneda.map_comp]
    obtain ⟨u₁,hu₁⟩:=mkU h₁ rfl;obtain ⟨u₂,hu₂⟩:=mkU h₂ hh.symm
    obtain ⟨zw,hzw,_⟩:=Scheme.Pullback.exists_preimage_pullback q y hy.symm
    exact ⟨Z,k,⟨inferInstance,Y,f,hf,u₁,u₂,hu₁,hu₂⟩,zw,hzw⟩
   obtain ⟨_,_,qbe⟩:=vP RQ (fun _ _ hk=>hk.1) qaX (fun _ k _=>k.appTop.hom (h₂.appTop.hom r))
    (fun _ _ _ _ _ _ _ _ _ h12=>by
     rw[← CommRingCat.comp_apply,← comp_appTop,h12,comp_appTop,CommRingCat.comp_apply])
   refine (qbe _ fun _ _ _=>rfl).trans (qbe _ fun Z k hk => ?_).symm
   obtain ⟨hket,Y,f,hf,u₁,u₂,hu₁,hu₂⟩:=hk;have _:Etale k:=hket
   have qat:∀ (h:Q⟶PT) (u:Z⟶xR eW heW Y),u≫xy eW heW f=k≫h →
    k.appTop.hom (h.appTop.hom r)=u.appTop.hom (x f hf).1:=fun h u hu=>by
    have _:Etale (xi eW heW T):=y9 eW heW T;have _:Etale (xi eW heW Y):=y9 eW heW Y
    have _:Etale f.1:=hRet f hf
    have qai:Etale (xy eW heW f) :=
     MorphismProperty.of_postcomp @Etale (W':=@Etale) _ (xi eW heW T) inferInstance
      (by rw[xJ];infer_instance)
    have qeR:RP (xy eW heW f):=⟨qai,Y,f,hf, 𝟙 _,id_comp _⟩
    have hr0:(xy eW heW f).appTop.hom r=(x f hf).1:=by
     rw[hr _ qeR,hsf qeR Y f hf (𝟙 _) (id_comp _),id_appTop];rfl
    rw[← hr0];symm;rw[← CommRingCat.comp_apply,← comp_appTop,hu,comp_appTop,CommRingCat.comp_apply]
   rw[map_mul,map_pow,qat h₁ u₁ hu₁,qat h₂ u₂ hu₂]
   let Zov:SpaceOver X:=⟨Z,yoneda.map (k≫h₁ ≫ xi eW heW T)≫T.map⟩
   let j₁:Zov⟶Y:=⟨u₁ ≫ xi eW heW Y,by
    rw[← f.2,← assoc,← yoneda.map_comp,assoc,← xJ, ← assoc,hu₁,assoc]⟩
   let j₂:Zov⟶Y:=⟨u₂ ≫ xi eW heW Y,by
    rw[← f.2,← assoc,← yoneda.map_comp,assoc,← xJ, ← assoc,hu₂,assoc,← hh]⟩
   have hxc:(xy eW heW j₁).appTop.hom (x f hf).1 =
    (xy eW heW j₂).appTop.hom (x f hf).1 :=
    congrArg Subtype.val (hx j₁ j₂ hf hf (Subtype.ext (by
     show (u₁ ≫ xi eW heW Y)≫f.1=(u₂ ≫ xi eW heW Y)≫f.1
     rw[assoc,← xJ,← assoc,hu₁,assoc,hh, ← assoc,← hu₂,assoc,xJ,← assoc])))
   apply yr eW heW Zov
   have qau:∀ (u:Z⟶xR eW heW Y) (j:Zov⟶Y) (hj1:j.1=u≫xi eW heW Y),
    (xi eW heW Zov).appTop.hom (u.appTop.hom (x f hf).1) =
     (x4 L e₀ (xr eW heW Zov) (xi eW heW Zov≫u≫xr eW heW Y) (by
       have hjw:xy eW heW j≫xi eW heW Y =
        (xi eW heW Zov≫u)≫xi eW heW Y:=by
        rw[xJ,hj1,assoc]
       have:=yY eW heW hjw
       rwa[yd,assoc] at this))^m *
      (xy eW heW j).appTop.hom (x f hf).1:=fun u j hj1=>by
    have h1:(xi eW heW Zov).appTop.hom (u.appTop.hom (x f hf).1) =
     (xi eW heW Zov≫u).appTop.hom (x f hf).1:=by rw[comp_appTop];rfl
    have hjw:xy eW heW j≫xi eW heW Y =
     (xi eW heW Zov≫u)≫xi eW heW Y:=by
     rw[xJ,hj1,assoc]
    rw[h1,(x f hf).2 _ (xy eW heW j) (xi eW heW Zov≫u) hjw]
    congr 2;exact yS L e₀ (yd eW heW j) (assoc _ _ _) _ _
   rw[map_mul,map_pow,qau u₂ j₂ rfl,qau u₁ j₁ rfl,← hxc,← mul_assoc, ← mul_pow,z9,z9];congr 2
   have hs1:u₁ ≫ xr eW heW Y=k≫h₁ ≫ xr eW heW T:=by
    rw[← assoc k,← hu₁,assoc,yd]
   have hs2:u₂ ≫ xr eW heW Y=k≫h₂ ≫ xr eW heW T:=by
    rw[← assoc k,← hu₂,assoc,yd]
   have hq1:yoneda.map (xr eW heW Zov)≫eW =
    yoneda.map (xi eW heW Zov≫k≫h₁ ≫ xr eW heW T)≫eW:=by
    rw[← (xj eW heW Zov).w];dsimp only[Zov];simp only[yoneda.map_comp,assoc,← (xj eW heW T).w]
   have qdt:yoneda.map (xi eW heW Zov≫k≫h₁ ≫ xr eW heW T)≫eW =
    yoneda.map (xi eW heW Zov≫k≫h₂ ≫ xr eW heW T)≫eW:=by
    have qcd:=yY eW heW hh;rw[yoneda.map_comp,yoneda.map_comp,assoc,assoc] at qcd
    simp only[yoneda.map_comp,assoc,qcd]
   refine Eq.trans ?_ (yS L e₀ rfl (congrArg (xi eW heW Zov ≫ ·) hs2.symm) (hq1.trans qdt) _)
   refine Eq.trans ?_ (kd L e₀ (xr eW heW Zov) (xi eW heW Zov≫k≫h₁ ≫ xr eW heW T)
    (xi eW heW Zov≫k≫h₂ ≫ xr eW heW T) hq1 qdt)
   exact congrArg₂ (· * ·) (yS L e₀ rfl rfl _ qdt)
    (yS L e₀ rfl (congrArg (xi eW heW Zov ≫ ·) hs1) _ hq1)
  refine ⟨⟨r,qem⟩,fun Y f hf=>Subtype.ext ?_,fun s' hs'=>Subtype.ext ?_⟩
  · have _:Etale f.1:=hRet f hf
    have _:Etale (xi eW heW Y):=y9 eW heW Y;have _:Etale (xi eW heW T):=y9 eW heW T
    have qai:Etale (xy eW heW f) :=
     MorphismProperty.of_postcomp @Etale (W':=@Etale) _ (xi eW heW T) inferInstance
      (by rw[xJ];infer_instance)
    have qfy:RP (xy eW heW f) :=⟨qai,Y,f,hf, 𝟙 _,id_comp _⟩
    have h1:=(hr (xy eW heW f) qfy).trans (hsf qfy Y f hf (𝟙 _) (id_comp _))
    exact h1.trans (by rw[id_appTop];rfl)
  · refine yz s'.1 fun Z l hl => ?_
    obtain ⟨hlet,Y,f,hf,u,hu⟩:=hl
    rw[hsf ⟨hlet,Y,f,hf,u,hu⟩ Y f hf u hu,← hu,comp_appTop,CommRingCat.comp_apply]
    exact congrArg u.appTop.hom (congrArg Subtype.val (hs' f hf)))
noncomputable def yB (m : ℕ):SpaceModule X where
 presheaf:=vK L eW heW e₀ m
 isSheaf:=vD L eW heW e₀ m
 smul T :=
  { toFun:=fun a =>
     { toFun:=fun s=>⟨(xi eW heW T).appTop.hom a*s.1,fun Q h₁ h₂ hh=>by
        have ha:h₂.appTop.hom ((xi eW heW T).appTop.hom a) =
         h₁.appTop.hom ((xi eW heW T).appTop.hom a):=by
         rw[← CommRingCat.comp_apply,← comp_appTop,← hh,comp_appTop,CommRingCat.comp_apply]
        rw[map_mul,map_mul,ha,s.2 Q h₁ h₂ hh];ring⟩
       map_zero':=Subtype.ext (mul_zero _)
       map_add':=fun _ _=>Subtype.ext (mul_add _ _ _) }
    map_one':=AddMonoidHom.ext fun s=>Subtype.ext (by
     show (xi eW heW T).appTop.hom 1*s.1=s.1;rw[map_one,one_mul])
    map_mul':=fun a b=>AddMonoidHom.ext fun s=>Subtype.ext (by
     show (xi eW heW T).appTop.hom (a*b)*s.1 =
      (xi eW heW T).appTop.hom a*((xi eW heW T).appTop.hom b*s.1)
     rw[map_mul,mul_assoc])
    map_zero':=AddMonoidHom.ext fun s=>Subtype.ext (by
     show (xi eW heW T).appTop.hom 0*s.1=0;rw[map_zero,zero_mul])
    map_add':=fun a b=>AddMonoidHom.ext fun s=>Subtype.ext (by
     show (xi eW heW T).appTop.hom (a+b)*s.1 =
      (xi eW heW T).appTop.hom a*s.1+(xi eW heW T).appTop.hom b*s.1
     rw[map_add,add_mul]) }
 map_smul {T₁ T₂} k a (s:zc L eW heW e₀ m T₂):=Subtype.ext (by
  show (xy eW heW k).appTop.hom ((xi eW heW T₂).appTop.hom a*s.1) =
   (xi eW heW T₁).appTop.hom (k.1.appTop.hom a)*(xy eW heW k).appTop.hom s.1
  rw[map_mul];congr 1
  rw[← CommRingCat.comp_apply,← comp_appTop,xJ,comp_appTop,CommRingCat.comp_apply])
lemma uW {m : ℕ} {T:SpaceOver X} (s:zc L eW heW e₀ m T) (e:xv L T) :
 let Pov:SpaceOver X:=⟨xR eW heW T,yoneda.map (xi eW heW T)≫T.map⟩
 ∃ a : Γ(T.dom, ⊤),(xi eW heW T).appTop.hom a = (xn L (xk (⟨xi eW heW T,rfl⟩:Pov⟶T) e)
   (xk (⟨xr eW heW T,(xj eW heW T).w.symm⟩:Pov⟶⟨W,eW⟩) e₀).1)^m *
   s.1:=by
 have _:Etale (xi eW heW T):=y9 eW heW T;have _:Surjective (xi eW heW T):=uj eW heW T
 let Pov:SpaceOver X:=⟨xR eW heW T,yoneda.map (xi eW heW T)≫T.map⟩
 let rP : Γ(xR eW heW T, ⊤) :=
  (xn L (xk (⟨xi eW heW T,rfl⟩:Pov⟶T) e)
   (xk (⟨xr eW heW T,(xj eW heW T).w.symm⟩:Pov⟶⟨W,eW⟩) e₀).1)^m *
   s.1
 have:∀ (Q:Scheme.{0}) (h₁ h₂:Q⟶xR eW heW T),
  h₁ ≫ xi eW heW T=h₂ ≫ xi eW heW T→h₁.appTop.hom rP=h₂.appTop.hom rP :=
  (fun Q h₁ h₂ hh=>by
  dsimp only[rP];rw[map_mul,map_mul,map_pow,map_pow,s.2 Q h₁ h₂ hh,← mul_assoc,← mul_pow]
  congr 1;congr 1;let Qov:SpaceOver X:=⟨Q,yoneda.map (h₁ ≫ xi eW heW T)≫T.map⟩
  let h₁':Qov⟶Pov:=⟨h₁,by dsimp only[Qov,Pov];rw[yoneda.map_comp,assoc]⟩
  let h₂':Qov⟶Pov:=⟨h₂,by
   dsimp only[Qov,Pov];rw[← assoc,← yoneda.map_comp,← hh,yoneda.map_comp,assoc]⟩
  have hc:∀ (h:Q⟶xR eW heW T) (h':Qov⟶Pov) (hh':h'.1=h) (hp:h≫xi eW heW T=h₁ ≫ xi eW heW T),
   h.appTop.hom (xn L (xk (⟨xi eW heW T,rfl⟩:Pov⟶T) e)
    (xk (⟨xr eW heW T,(xj eW heW T).w.symm⟩:Pov⟶⟨W,eW⟩) e₀).1) =
   xn L (xk (⟨h₁ ≫ xi eW heW T,rfl⟩:Qov⟶T) e) (xk (⟨h≫xr eW heW T,by
     rw[yoneda.map_comp,assoc,← (xj eW heW T).w,
      ← assoc,← yoneda.map_comp,hp]⟩:Qov⟶⟨W,eW⟩) e₀).1:=by
   intro h h' hh' hp;have hh0:h.appTop.hom=h'.1.appTop.hom:=by rw[hh']
   rw[hh0,← y4 L h',xT]
   have ha:h'≫(⟨xi eW heW T,rfl⟩:Pov⟶T)=⟨h₁ ≫ xi eW heW T,rfl⟩ :=
    Subtype.ext (by show h'.1 ≫ _ = _;rw[hh',hp])
   have hqov:yoneda.map (h≫xr eW heW T)≫eW=Qov.map:=by
    dsimp only[Qov];rw[yoneda.map_comp,assoc,← (xj eW heW T).w, ← assoc,← yoneda.map_comp,hp]
   have hb:L.presheaf.map h'.op (L.presheaf.map (op (⟨xr eW heW T,(xj eW heW T).w.symm⟩ :
     Pov⟶⟨W,eW⟩)) e₀.1) =
    L.presheaf.map (op (⟨h≫xr eW heW T,hqov⟩:Qov⟶⟨W,eW⟩)) e₀.1:=by
    rw[← map_comp_apply]
    exact congrArg (fun u=>L.presheaf.map u e₀.1)
     (congrArg Quiver.Hom.op (Subtype.ext (by show h'.1≫xr eW heW T=h≫xr eW heW T;rw[hh'])))
   rw[ha];exact congrArg (xn L _) hb
  rw[hc h₁ h₁' rfl rfl,hc h₂ h₂' rfl hh.symm]
  have htf:x4 L e₀ (h₁ ≫ xr eW heW T) (h₂ ≫ xr eW heW T) (yY eW heW hh) =
   xn L (xk (⟨h₂ ≫ xr eW heW T,by
    dsimp only[Qov];rw[hh,yoneda.map_comp,assoc, ← (xj eW heW T).w,← assoc,← yoneda.map_comp]⟩ :
    Qov⟶⟨W,eW⟩) e₀)
    (xk (⟨h₁ ≫ xr eW heW T,by
     rw[yoneda.map_comp,assoc,← (xj eW heW T).w,
      ← assoc,← yoneda.map_comp]⟩:Qov⟶⟨W,eW⟩) e₀).1:=by
   have qbr:yoneda.map (h₁ ≫ xi eW heW T)≫T.map =
    yoneda.map (h₂ ≫ xr eW heW T)≫eW:=by
    rw[hh,yoneda.map_comp,assoc,(xj eW heW T).w, ← assoc,← yoneda.map_comp]
   have hq1:yoneda.map (h₁ ≫ xr eW heW T)≫eW=Qov.map:=by
    dsimp only[Qov];rw[yoneda.map_comp,assoc,← (xj eW heW T).w, ← assoc,← yoneda.map_comp]
   dsimp only[x4]
   have hre:=yU L qbr.symm (xk (⟨h₂ ≫ xr eW heW T,qbr.symm⟩:Qov⟶⟨W,eW⟩) e₀)
    (xk (⟨h₁ ≫ xr eW heW T,hq1⟩:Qov⟶⟨W,eW⟩) e₀).1
   refine Eq.trans ?_ hre
   rw[xT]
   have ha:reindexMor qbr.symm≫(⟨h₂ ≫ xr eW heW T,qbr.symm⟩:Qov⟶⟨W,eW⟩) =
    ⟨h₂ ≫ xr eW heW T,rfl⟩:=Subtype.ext (id_comp _)
   have hb:L.presheaf.map (reindexMor qbr.symm).op
    (L.presheaf.map (op (⟨h₁ ≫ xr eW heW T,hq1⟩:Qov⟶⟨W,eW⟩)) e₀.1) =
    L.presheaf.map (op (⟨h₁ ≫ xr eW heW T,yY eW heW hh⟩ :
     (⟨Q,yoneda.map (h₂ ≫ xr eW heW T)≫eW⟩:SpaceOver X)⟶⟨W,eW⟩)) e₀.1:=by
    rw[← map_comp_apply];congr 1
   rw[ha];exact (congrArg (xn L _) hb).symm
  rw[htf,mul_comm (xn L _ _),← ze])
 obtain ⟨a,ha,_⟩:=qq (xi eW heW T) rP this;exact ⟨a,ha⟩
noncomputable def xD {m : ℕ} {T:SpaceOver X}
 (s:zc L eW heW e₀ m T) (e:xv L T) : Γ(T.dom, ⊤) :=
 (uW L eW heW e₀ s e).choose
lemma xZ {m : ℕ} {T:SpaceOver X} (s:zc L eW heW e₀ m T) (e:xv L T) :
 (xi eW heW T).appTop.hom (xD L eW heW e₀ s e) = (xn L (xk (⟨xi eW heW T,rfl⟩ :
    (⟨xR eW heW T,yoneda.map (xi eW heW T)≫T.map⟩:SpaceOver X)⟶T) e)
   (xk (⟨xr eW heW T,(xj eW heW T).w.symm⟩ :
    (⟨xR eW heW T,yoneda.map (xi eW heW T)≫T.map⟩:SpaceOver X)⟶⟨W,eW⟩)
    e₀).1)^m*s.1:=by
 exact (uW L eW heW e₀ s e).choose_spec
noncomputable def yu (m : ℕ) (T:SpaceOver X)
 (v:Fin m→L.presheaf.obj (op T)):zc L eW heW e₀ m T :=
 let Pov:SpaceOver X:=⟨xR eW heW T,yoneda.map (xi eW heW T)≫T.map⟩
 let eP:xv L Pov :=
  xk (⟨xr eW heW T,(xj eW heW T).w.symm⟩:Pov⟶⟨W,eW⟩) e₀
 ⟨∏ i:Fin m,xn L eP (L.presheaf.map (op (⟨xi eW heW T,rfl⟩:Pov⟶T)) (v i)),
  fun Q h₁ h₂ hh=>by
   let Q₂:SpaceOver X:=⟨Q,yoneda.map (h₂ ≫ xr eW heW T)≫eW⟩
   have uM:∀ (h:Q⟶xR eW heW T) (hp:h≫xi eW heW T=h₂ ≫ xi eW heW T) (i:Fin m),h.appTop.hom (xn L eP
     (L.presheaf.map (op (⟨xi eW heW T,rfl⟩:Pov⟶T)) (v i))) =
    xn L (xk (⟨h≫xr eW heW T,yY eW heW hp⟩:Q₂ ⟶ ⟨W,eW⟩) e₀)
     (L.presheaf.map (op (⟨h₂ ≫ xi eW heW T,by
      rw[yoneda.map_comp,assoc,(xj eW heW T).w,
       ← assoc,← yoneda.map_comp]⟩:Q₂ ⟶ T)) (v i)):=by
    intro h hp i
    let h':Q₂ ⟶ Pov:=⟨h,by
     dsimp only[Q₂,Pov];rw[← assoc,← yoneda.map_comp,hp,yoneda.map_comp,
      assoc,(xj eW heW T).w,← assoc,← yoneda.map_comp]⟩
    rw[← y4 L h',xT,← map_comp_apply]
    have qbi:L.presheaf.map (op (⟨xi eW heW T,rfl⟩:Pov⟶T)≫h'.op) (v i) =
     L.presheaf.map (h'≫(⟨xi eW heW T,rfl⟩:Pov⟶T)).op (v i):=by
     congr 2
    rw[qbi]
    have ha:h'≫(⟨xr eW heW T,(xj eW heW T).w.symm⟩:Pov⟶⟨W,eW⟩) =
     ⟨h≫xr eW heW T,yY eW heW hp⟩:=Subtype.ext rfl
    have hq2T:yoneda.map (h₂ ≫ xi eW heW T)≫T.map=Q₂.map:=by
     dsimp only[Q₂];rw[yoneda.map_comp,assoc,(xj eW heW T).w, ← assoc,← yoneda.map_comp]
    have hb:h'≫(⟨xi eW heW T,rfl⟩:Pov⟶T)=⟨h₂ ≫ xi eW heW T,hq2T⟩ :=Subtype.ext hp;rw[ha,hb];rfl
   rw[map_prod,map_prod]
   have hch:∀ i:Fin m,h₂.appTop.hom (xn L eP
     (L.presheaf.map (op (⟨xi eW heW T,rfl⟩:Pov⟶T)) (v i))) =
    x4 L e₀ (h₁ ≫ xr eW heW T) (h₂ ≫ xr eW heW T) (yY eW heW hh) * h₁.appTop.hom (xn L eP
      (L.presheaf.map (op (⟨xi eW heW T,rfl⟩:Pov⟶T)) (v i))):=fun i=>by
    rw[uM h₂ rfl i,uM h₁ hh i,ze L _ (xk (⟨h₁ ≫ xr eW heW T,yY eW heW hh⟩:Q₂ ⟶ ⟨W,eW⟩) e₀),mul_comm]
    rfl
   simp_rw [hch]
   rw[Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]⟩
lemma vp (m : ℕ) :
 IsMultilinearModMap L m (yB L eW heW e₀ m) (yu L eW heW e₀ m):=by
 refine ⟨fun {T₁ T₂} k v=>Subtype.ext ?_,fun T v i a b=>Subtype.ext ?_,
  fun T v i r a=>Subtype.ext ?_⟩
 · change (xy eW heW k).appTop.hom (yu L eW heW e₀ m T₂ v).1 =
    (yu L eW heW e₀ m T₁ (fun j=>L.presheaf.map k.op (v j))).1
   dsimp only[yu]
   rw[_root_.map_prod (xy eW heW k).appTop.hom];refine Finset.prod_congr rfl fun j _ => ?_
   let P₁:SpaceOver X:=⟨xR eW heW T₁,yoneda.map (xi eW heW T₁)≫T₁.map⟩
   let P₂:SpaceOver X:=⟨xR eW heW T₂,yoneda.map (xi eW heW T₂)≫T₂.map⟩
   let lk:P₁ ⟶ P₂:=⟨xy eW heW k,by
    dsimp only[P₁,P₂];rw[← assoc,← yoneda.map_comp,xJ,yoneda.map_comp,assoc,k.2]⟩
   rw[← y4 L lk,xT,← map_comp_apply, ← map_comp_apply]
   have ha:lk≫(⟨xr eW heW T₂,(xj eW heW T₂).w.symm⟩:P₂ ⟶ ⟨W,eW⟩) =
    ⟨xr eW heW T₁,(xj eW heW T₁).w.symm⟩:=Subtype.ext (yd eW heW k)
   have hb:op (⟨xi eW heW T₂,rfl⟩:P₂ ⟶ T₂)≫lk.op =
    k.op≫op (⟨xi eW heW T₁,rfl⟩:P₁ ⟶ T₁) :=
    congrArg Quiver.Hom.op (show lk≫(⟨xi eW heW T₂,rfl⟩:P₂ ⟶ T₂) =
     (⟨xi eW heW T₁,rfl⟩:P₁ ⟶ T₁)≫k from Subtype.ext (xJ eW heW k))
   rw[ha,hb]
 · change (yu L eW heW e₀ m T (Function.update v i (a+b))).1 =
    (yu L eW heW e₀ m T (Function.update v i a)).1 + (yu L eW heW e₀ m T (Function.update v i b)).1
   dsimp only[yu]
   rw[← Finset.mul_prod_erase Finset.univ _ (mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (mem_univ i)]
   let eP:xv L ⟨xR eW heW T,yoneda.map (xi eW heW T)≫T.map⟩ :=
    xk ⟨xr eW heW T,(xj eW heW T).w.symm⟩ e₀
   let pT:(⟨xR eW heW T,yoneda.map (xi eW heW T)≫T.map⟩:SpaceOver X)⟶T :=
    ⟨xi eW heW T,rfl⟩
   have qU:∀ c, ∏ j∈Finset.univ.erase i,xn L eP (L.presheaf.map (op pT) (Function.update v i c j)) =
    ∏ j∈Finset.univ.erase i,xn L eP (L.presheaf.map (op pT) (v j)):=fun c =>
    Finset.prod_congr rfl fun j hj=>by
     rw[Function.update_of_ne (Finset.ne_of_mem_erase hj)]
   dsimp only[eP,pT] at qU
   rw[qU (a+b),qU a,qU b,Function.update_self,Function.update_self,
    Function.update_self,map_add,kg,add_mul]
 · change (yu L eW heW e₀ m T (Function.update v i (L.smul T r a))).1 = (xi eW heW T).appTop.hom r *
     (yu L eW heW e₀ m T (Function.update v i a)).1
   dsimp only[yu]
   rw[← Finset.mul_prod_erase Finset.univ _ (mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (mem_univ i)]
   let eP:xv L ⟨xR eW heW T,yoneda.map (xi eW heW T)≫T.map⟩ :=
    xk ⟨xr eW heW T,(xj eW heW T).w.symm⟩ e₀
   let pT:(⟨xR eW heW T,yoneda.map (xi eW heW T)≫T.map⟩:SpaceOver X)⟶T :=
    ⟨xi eW heW T,rfl⟩
   have qU : ∏ j∈Finset.univ.erase i,
    xn L eP (L.presheaf.map (op pT) (Function.update v i (L.smul T r a) j)) =
    ∏ j∈Finset.univ.erase i,
     xn L eP (L.presheaf.map (op pT) (Function.update v i a j)) :=
    Finset.prod_congr rfl fun j hj=>by
     rw[Function.update_of_ne (Finset.ne_of_mem_erase hj),
      Function.update_of_ne (Finset.ne_of_mem_erase hj)]
   dsimp only[eP,pT] at qU
   have hms:L.presheaf.map (op pT) (L.smul T r a) =
    L.smul _ ((xi eW heW T).appTop.hom r) (L.presheaf.map (op pT) a):=L.map_smul pT r a
   dsimp only[pT] at hms;rw[qU,Function.update_self,Function.update_self,hms,qX,mul_assoc]
lemma vs {N:SpaceModule X} {m : ℕ}
 {ν:∀ U:SpaceOver X,(Fin m→L.presheaf.obj (op U))→N.presheaf.obj (op U)}
 (hν:IsMultilinearModMap L m N ν) (U:SpaceOver X)
 (r:Fin m → Γ(U.dom, ⊤)) (v:Fin m→L.presheaf.obj (op U)) :
 ν U (fun i=>L.smul U (r i) (v i))=N.smul U (∏ i:Fin m,r i) (ν U v):=by
 suffices h:∀ k : ℕ,k≤m →ν U (fun i:Fin m=>if i.1 < k then L.smul U (r i) (v i) else v i) =
   N.smul U (∏ i∈Finset.univ.filter (fun i:Fin m=>i.1 < k),r i) (ν U v) by
  have hm:=h m le_rfl
  have kS:Finset.univ.filter (fun i:Fin m=>i.1 < m)=Finset.univ :=
   Finset.filter_true_of_mem fun i _=>i.2
  rw[kS] at hm;simpa only[Fin.is_lt, ↓reduceIte] using hm
 intro k hk
 induction k with
 | zero =>
   have kS:Finset.univ.filter (fun i:Fin m=>i.1 < 0) = ∅ :=
    Finset.filter_false_of_mem fun i _=>Nat.not_lt_zero i.1
   rw[kS,Finset.prod_empty,map_one];simp only[Nat.not_lt_zero, ↓reduceIte];rfl
 | succ k ih =>
   let ik:Fin m:=⟨k,hk⟩
   let w:Fin m→L.presheaf.obj (op U) :=
    fun i=>if i.1 < k then L.smul U (r i) (v i) else v i
   have qfr:(fun i:Fin m=>if i.1 < k+1 then L.smul U (r i) (v i) else v i) =
    Function.update w ik (L.smul U (r ik) (v ik)):=by
    funext i
    by_cases hik:i=ik
    · subst hik;simp[ik]
    · have hne:i.1≠k:=fun h=>hik (Fin.ext h)
      rw[Function.update_of_ne hik];dsimp only[w];have qbl:i.1 < k+1↔i.1 < k:=by omega
      simp only[qbl]
   have qfF:Function.update w ik (v ik)=w:=by
    funext i
    by_cases hik:i=ik
    · subst hik;simp[w,ik]
    · rw[Function.update_of_ne hik]
   have kS:Finset.univ.filter (fun i:Fin m=>i.1 < k+1) =
    insert ik (Finset.univ.filter (fun i:Fin m=>i.1 < k)):=by
    ext i;simp only[mem_filter,mem_univ,true_and,Finset.mem_insert,Fin.ext_iff,ik];omega
   have qcp:ik ∉ Finset.univ.filter (fun i:Fin m=>i.1 < k):=by simp[ik]
   rw[qfr,hν.2.2 U w ik (r ik) (v ik),qfF,ih (Nat.le_of_lt hk),kS,Finset.prod_insert qcp,map_mul]
   rfl
lemma z3 (m : ℕ) :
 IsTensorPower L m (yB L eW heW e₀ m):=by
 refine ⟨yu L eW heW e₀ m,vp L eW heW e₀ m,fun N ν hν => ?_⟩
 have hshN:Presieve.IsSheaf (spaceBigEtaleTopology X)
  (N.presheaf ⋙ forget AddCommGrpCat.{0}) :=
  (yT (spaceBigEtaleTopology X) N.presheaf).mp N.isSheaf
 let Pov:∀ T:SpaceOver X,SpaceOver X :=
  fun T=>⟨xR eW heW T,yoneda.map (xi eW heW T)≫T.map⟩
 let ue:∀ T:SpaceOver X,Pov T⟶T:=fun T=>⟨xi eW heW T,rfl⟩
 let ww:∀ T:SpaceOver X,Pov T⟶⟨W,eW⟩ :=
  fun T=>⟨xr eW heW T,(xj eW heW T).w.symm⟩
 have uk:∀ (T:SpaceOver X) (s:zc L eW heW e₀ m T),∃! n:N.presheaf.obj (op T),
   N.presheaf.map (ue T).op n =
    N.smul (Pov T) s.1 (ν (Pov T) (fun _=>L.presheaf.map (ww T).op e₀.1)):=by
  intro T s;let R:Presieve T:=fun V g=>∃ h:V=Pov T,eqToHom h≫ue T=g
  have zh:Sieve.generate R∈spaceBigEtaleTopology X T :=Precoverage.generate_mem_toGrothendieck
    ⟨fun V g ⟨h,hg⟩=>by
     subst h;rw[← hg];simp only[eqToHom_refl,id_comp]
     exact y9 eW heW T,
     fun x=>let ⟨y,hy⟩:=(uj eW heW T).1 x
      ⟨Pov T,ue T,⟨rfl,id_comp _⟩,y,hy⟩⟩
  let n₀:N.presheaf.obj (op (Pov T)) :=
   N.smul (Pov T) s.1 (ν (Pov T) (fun _=>L.presheaf.map (ww T).op e₀.1))
  let fam:Presieve.FamilyOfElements (N.presheaf ⋙ forget AddCommGrpCat.{0}) R :=
   fun _ _ hg=>N.presheaf.map (eqToHom hg.choose).op n₀
  have hcomp:fam.Compatible:=fun Y₁ Y₂ Z h₁ h₂ g₁ g₂ hg₁ hg₂ heq=>by
   show N.presheaf.map h₁.op (N.presheaf.map (eqToHom hg₁.choose).op n₀) =
    N.presheaf.map h₂.op (N.presheaf.map (eqToHom hg₂.choose).op n₀)
   rw[← map_comp_apply,← map_comp_apply,← op_comp,← op_comp];let k₁:Z⟶Pov T:=h₁ ≫ eqToHom hg₁.choose
   let k₂:Z⟶Pov T:=h₂ ≫ eqToHom hg₂.choose
   have hk:k₁.1≫xi eW heW T=k₂.1≫xi eW heW T :=
    congrArg Subtype.val (show k₁ ≫ ue T=k₂ ≫ ue T by
     dsimp only[k₁,k₂];rw[assoc,hg₁.choose_spec,assoc,hg₂.choose_spec,heq])
   dsimp only[n₀];rw[N.map_smul,N.map_smul,hν.1 k₁,hν.1 k₂,s.2 Z.dom k₁.1 k₂.1 hk]
   have qcd:L.presheaf.map k₁.op (L.presheaf.map (ww T).op e₀.1) =
    L.smul Z (x4 L e₀ (k₁.1≫xr eW heW T) (k₂.1≫xr eW heW T) (yY eW heW hk))
     (L.presheaf.map k₂.op (L.presheaf.map (ww T).op e₀.1)):=by
    have hq2:Z.map=yoneda.map (k₂.1≫xr eW heW T)≫eW:=by
     rw[yoneda.map_comp,assoc,← (xj eW heW T).w, ← assoc,← yoneda.map_comp];exact k₂.2.symm
    let e₁:xv L Z:=xk (k₁ ≫ ww T) e₀;let e₂:xv L Z:=xk (k₂ ≫ ww T) e₀;have hsp:=(yJ L e₂ e₁.1).symm
    have htf:xn L e₂ e₁.1 = x4 L e₀ (k₁.1≫xr eW heW T) (k₂.1≫xr eW heW T)
      (yY eW heW hk):=by
     rw[← yU L hq2.symm e₂ e₁.1,xT]
     have ha:reindexMor hq2.symm≫(k₂ ≫ ww T)=⟨k₂.1≫xr eW heW T,rfl⟩ :=Subtype.ext (id_comp _)
     have hb:L.presheaf.map (reindexMor hq2.symm).op e₁.1 =
      L.presheaf.map (op (⟨k₁.1≫xr eW heW T,yY eW heW hk⟩ :
       (⟨Z.dom,yoneda.map (k₂.1≫xr eW heW T)≫eW⟩:SpaceOver X)⟶⟨W,eW⟩))
       e₀.1:=by
      dsimp only[e₁,xk];rw[← map_comp_apply];congr 1
     rw[ha];exact congrArg (xn L _) hb
    rw[htf] at hsp;simpa only[e₁,e₂,xk,op_comp,map_comp_apply] using hsp
   simp_rw [qcd]
   rw[vs L hν Z _ _,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
   have hsm:∀ (a b : Γ(Z.dom, ⊤)) (z:N.presheaf.obj (op Z)),
    N.smul Z a (N.smul Z b z)=N.smul Z (b*a) z:=fun a b z=>by
    rw[mul_comm,map_mul];rfl
   exact hsm _ _ _
  obtain ⟨n,hn,yz⟩:=((Presieve.isSheafFor_iff_generate R).mpr (hshN _ zh)) fam hcomp
  refine ⟨n, ?_,fun n' hn'=>yz n' fun V g hg => ?_⟩
  · have h0:N.presheaf.map (ue T).op n=fam (ue T) ⟨rfl,id_comp _⟩ :=hn (ue T) ⟨rfl,id_comp _⟩
    simpa only[fam,eqToHom_refl,op_id,map_id_apply] using h0
  · have help:∀ (h:V=Pov T),eqToHom h≫ue T=g →
     N.presheaf.map g.op n'=N.presheaf.map (eqToHom h).op n₀:=fun h he=>by
     subst h;rw[← he,op_comp,map_comp_apply,hn']
    exact help hg.choose hg.choose_spec
 let φ:yB L eW heW e₀ m⟶N :=
  ⟨{ app:=fun T=>AddCommGrpCat.ofHom
      { toFun:=fun s=>(uk T.unop s).choose
        map_zero':=((uk T.unop 0).choose_spec.2 0 (by
         change N.presheaf.map _ 0=N.smul _ 0 _;rw[map_zero,map_zero];rfl)).symm
        map_add':=fun s₁ s₂=>((uk T.unop (s₁ + s₂)).choose_spec.2
         ((uk T.unop s₁).choose+(uk T.unop s₂).choose) (by
          dsimp only;rw[map_add,(uk T.unop s₁).choose_spec.1,(uk T.unop s₂).choose_spec.1]
          change _ = N.smul (Pov T.unop) (s₁.1+s₂.1) _;rw[map_add];rfl)).symm }
     naturality:=fun {T₂ T₁} k=>by
      apply AddCommGrpCat.ext;intro s
      exact ((uk T₁.unop ((yB L eW heW e₀ m).presheaf.map k s)).choose_spec.2 (N.presheaf.map k (uk
        T₂.unop s).choose) (by
      dsimp only
      let lk:Pov T₁.unop⟶Pov T₂.unop:=⟨xy eW heW k.unop,by
       dsimp only[Pov];rw[← assoc,← yoneda.map_comp,xJ,yoneda.map_comp,assoc,k.unop.2]⟩
      have qeA:lk≫ue T₂.unop=ue T₁.unop≫k.unop :=Subtype.ext (xJ eW heW k.unop)
      have qeG:lk≫ww T₂.unop=ww T₁.unop :=Subtype.ext (yd eW heW k.unop)
      show N.presheaf.map (ue T₁.unop).op (N.presheaf.map k (uk T₂.unop s).choose) = _
      have qaO:N.presheaf.map (ue T₁.unop).op (N.presheaf.map k (uk T₂.unop s).choose) =
       N.presheaf.map lk.op (N.presheaf.map (ue T₂.unop).op (uk T₂.unop s).choose):=by
       rw[← map_comp_apply,← map_comp_apply,← Quiver.Hom.op_unop k, ← op_comp,← op_comp,qeA]
      rw[qaO,(uk T₂.unop s).choose_spec.1,N.map_smul,hν.1 lk]
      have hvec:(fun _:Fin m=>L.presheaf.map lk.op (L.presheaf.map (ww T₂.unop).op e₀.1)) =
       (fun _:Fin m=>L.presheaf.map (ww T₁.unop).op e₀.1) :=
       funext fun _=>by rw[← map_comp_apply,← op_comp,qeG]
      rw[hvec];rfl)).symm },
   fun T a (s:zc L eW heW e₀ m T) =>((uk T _).choose_spec.2 (N.smul T a (uk T s).choose) (by
     dsimp only;rw[N.map_smul,(uk T s).choose_spec.1]
     change N.smul (Pov T) _ (N.smul (Pov T) s.1 _)=N.smul (Pov T) (_ * s.1) _
     rw[map_mul];rfl)).symm⟩
 refine ⟨φ,fun T v=>((uk T _).choose_spec.2 (ν T v) ?_).symm,
  fun ψ hψ=>Subtype.ext (NatTrans.ext (funext fun T => ?_))⟩
 · dsimp only;rw[hν.1 (ue T) v]
   have hv:(fun i=>L.presheaf.map (ue T).op (v i)) = fun i=>L.smul (Pov T)
     (xn L (xk (ww T) e₀) (L.presheaf.map (ue T).op (v i)))
     (L.presheaf.map (ww T).op e₀.1) :=
    funext fun i=>(yJ L (xk (ww T) e₀) _).symm
   conv_lhs=>rw[hv]
   exact vs L hν (Pov T) _ _
 · apply AddCommGrpCat.ext;intro s;refine (uk T.unop s).choose_spec.2 (ψ.1.app T s) ?_
   have hnatψ:N.presheaf.map (ue T.unop).op (ψ.1.app T s) = ψ.1.app (op (Pov T.unop))
     ((yB L eW heW e₀ m).presheaf.map (ue T.unop).op s) :=
    (congr_hom (ψ.1.naturality (ue T.unop).op) s).symm
   dsimp only;rw[hnatψ]
   have hseq:(yB L eW heW e₀ m).presheaf.map (ue T.unop).op s =
    (yB L eW heW e₀ m).smul (Pov T.unop) s.1 (yu L eW heW e₀ m (Pov T.unop)
      (fun _=>L.presheaf.map (ww T.unop).op e₀.1)):=by
    apply Subtype.ext
    change (xy eW heW (ue T.unop)).appTop.hom s.1 = (xi eW heW (Pov T.unop)).appTop.hom s.1 *
      (yu L eW heW e₀ m (Pov T.unop) _).1
    dsimp only[yu]
    have hhh:xi eW heW (Pov T.unop)≫xi eW heW T.unop =
     xy eW heW (ue T.unop)≫xi eW heW T.unop :=
     (xJ eW heW (ue T.unop)).symm
    rw[s.2 _ (xi eW heW (Pov T.unop)) (xy eW heW (ue T.unop)) hhh,
     Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_comm]
    congr 2
    have hq:xy eW heW (ue T.unop)≫xr eW heW T.unop =
     xr eW heW (Pov T.unop):=yd eW heW (ue T.unop)
    let P2:=Pov (Pov T.unop)
    have qdC:P2.map =
     yoneda.map (xy eW heW (ue T.unop)≫xr eW heW T.unop)≫eW:=by
     rw[hq];exact (xj eW heW (Pov T.unop)).w
    rw[← yU L qdC.symm _ _,xT]
    have ha:reindexMor qdC.symm≫ww (Pov T.unop) =
     ⟨xy eW heW (ue T.unop)≫xr eW heW T.unop,rfl⟩ :=
     Subtype.ext ((id_comp _).trans hq.symm)
    have hb:L.presheaf.map (reindexMor qdC.symm).op
     (L.presheaf.map (ue (Pov T.unop)).op (L.presheaf.map (ww T.unop).op e₀.1)) =
     L.presheaf.map (Quiver.Hom.op (⟨xi eW heW (Pov T.unop)≫xr eW heW T.unop,yY eW heW hhh⟩ :
       (⟨xR eW heW (Pov T.unop),yoneda.map (xy eW heW (ue T.unop)≫xr eW heW T.unop)≫eW⟩ :
         SpaceOver X)⟶⟨W,eW⟩)) e₀.1:=by
     rw[← map_comp_apply,← map_comp_apply]
     exact congrArg (fun u=>L.presheaf.map u e₀.1) (congrArg Quiver.Hom.op (Subtype.ext (by
      show (𝟙 _ ≫ xi eW heW (Pov T.unop))≫xr eW heW T.unop =
       xi eW heW (Pov T.unop)≫xr eW heW T.unop;rw[id_comp])))
    rw[ha];exact (congrArg (xn L _) hb).symm
   exact (congrArg (ψ.1.app (op (Pov T.unop))) hseq).trans
    ((ψ.2 (Pov T.unop) s.1 _).trans (congrArg (N.smul (Pov T.unop) s.1) (hψ (Pov T.unop) _)))
def uY (M:SpaceModule X):Type 1 :={s:∀ U:SpaceOver X,M.presheaf.obj (op U) //
  ∀ {U V:SpaceOver X} (g:U⟶V),M.presheaf.map g.op (s V)=s U}
noncomputable def ud (m : ℕ) (b : Γ(W, ⊤))
 (hcoc:∀ (Q:Scheme.{0}) (q₁ q₂:Q⟶W) (hq:yoneda.map q₁ ≫ eW=yoneda.map q₂ ≫ eW),
  q₂.appTop.hom b=(x4 L e₀ q₁ q₂ hq)^m*q₁.appTop.hom b) :
 uY (yB L eW heW e₀ m) :=
 ⟨fun T=>⟨(xr eW heW T).appTop.hom b,fun Q h₁ h₂ hh=>by
  have ha:∀ h:Q⟶xR eW heW T,h.appTop.hom ((xr eW heW T).appTop.hom b) =
    (h≫xr eW heW T).appTop.hom b:=fun h=>by rw[comp_appTop];rfl
  rw[ha,ha];exact hcoc Q _ _ (yY eW heW hh)⟩,
  fun {T₁ T₂} k=>Subtype.ext (by
   show (xy eW heW k).appTop.hom ((xr eW heW T₂).appTop.hom b) = (xr eW heW T₁).appTop.hom b
   rw[← CommRingCat.comp_apply,← comp_appTop,yd])⟩
lemma zP (m : ℕ) (b : Γ(W, ⊤))
 (hcoc:∀ (Q:Scheme.{0}) (q₁ q₂:Q⟶W) (hq:yoneda.map q₁ ≫ eW=yoneda.map q₂ ≫ eW),
  q₂.appTop.hom b=(x4 L e₀ q₁ q₂ hq)^m*q₁.appTop.hom b) :
 xD L eW heW e₀ ((ud L eW heW e₀ m b hcoc).1 ⟨W,eW⟩) e₀ = b:=by
 apply yr eW heW ⟨W,eW⟩;refine (xZ L eW heW e₀ _ e₀).trans ?_
 exact (hcoc _ (xr eW heW ⟨W,eW⟩) (xi eW heW ⟨W,eW⟩) (xj eW heW ⟨W,eW⟩).w.symm).symm
end CoverPow
noncomputable def vS (K:Type) [Field K] {X:Scheme.{0}ᵒᵖ ⥤ Type}
 (f:X⟶yoneda.obj (Spec (.of K))) {L M₁ M₂:SpaceModule X} {m : ℕ}
 (h₁:IsTensorPower L m M₁) (h₂:IsTensorPower L m M₂) :
 GlobalSections K f M₁ ≃ₗ[K] GlobalSections K f M₂:=by
 let μ₁:=h₁.choose;have hμ₁:=h₁.choose_spec.1;have huniv₁:=h₁.choose_spec.2;let μ₂:=h₂.choose
 have hμ₂:=h₂.choose_spec.1;have huniv₂:=h₂.choose_spec.2;let φ:M₁ ⟶ M₂:=(huniv₁ M₂ μ₂ hμ₂).choose
 have hφ:∀ U v, φ.1.app (op U) (μ₁ U v) = μ₂ U v:=(huniv₁ M₂ μ₂ hμ₂).choose_spec.1
 let ψ:M₂ ⟶ M₁:=(huniv₂ M₁ μ₁ hμ₁).choose
 have hψ:∀ U v, ψ.1.app (op U) (μ₂ U v) = μ₁ U v:=(huniv₂ M₁ μ₁ hμ₁).choose_spec.1
 have hφψ : φ ≫ ψ = 𝟙 M₁ :=
  ((huniv₁ M₁ μ₁ hμ₁).choose_spec.2 (φ ≫ ψ) fun U v=>by
   show ψ.1.app (op U) (φ.1.app (op U) (μ₁ U v)) = μ₁ U v
   rw[hφ,hψ]).trans
   ((huniv₁ M₁ μ₁ hμ₁).choose_spec.2 (𝟙 M₁) fun _ _=>rfl).symm
 have hψφ : ψ ≫ φ = 𝟙 M₂ :=
  ((huniv₂ M₂ μ₂ hμ₂).choose_spec.2 (ψ ≫ φ) fun U v=>by
   show φ.1.app (op U) (ψ.1.app (op U) (μ₂ U v)) = μ₂ U v
   rw[hψ,hφ]).trans
   ((huniv₂ M₂ μ₂ hμ₂).choose_spec.2 (𝟙 M₂) fun _ _=>rfl).symm
 exact
  { toFun:=fun s=>⟨fun U => φ.1.app (op U) (s.1 U),fun {U V} g =>
     (congr_hom (φ.1.naturality g.op).symm (s.1 V)).trans (congrArg (φ.1.app (op U)).hom (s.2 g))⟩
    invFun:=fun s=>⟨fun U => ψ.1.app (op U) (s.1 U),fun {U V} g =>
     (congr_hom (ψ.1.naturality g.op).symm (s.1 V)).trans (congrArg (ψ.1.app (op U)).hom (s.2 g))⟩
    left_inv:=fun s=>Subtype.ext (funext fun U =>
     congr_hom (NatTrans.congr_app (congrArg Subtype.val hφψ) (op U)) (s.1 U))
    right_inv:=fun s=>Subtype.ext (funext fun U =>
     congr_hom (NatTrans.congr_app (congrArg Subtype.val hψφ) (op U)) (s.1 U))
    map_add':=fun s t=>Subtype.ext (funext fun U=>map_add (φ.1.app (op U)).hom _ _)
    map_smul':=fun c s=>Subtype.ext (funext fun U => φ.2 U _ (s.1 U)) }
noncomputable def uH {X₁ X₂:Scheme.{0}ᵒᵖ ⥤ Type} {h:X₁ ⟶ X₂}
 {L₁:SpaceModule X₁} {L₂:SpaceModule X₂} (eL:PullbackModIso h L₁ L₂)
 (T:SpaceOver X₁) (e:xv L₂ ⟨T.dom,T.map≫h⟩):xv L₁ T :=
 ⟨(eL.1 T).symm e.1,fun V g=>by
  let g':(⟨V.dom,V.map≫h⟩:SpaceOver X₂)⟶⟨T.dom,T.map≫h⟩ :=
   ⟨g.1,(assoc _ _ _).symm.trans (congrArg (· ≫ h) g.2)⟩
  have hmap:∀ r : Γ(V.dom, ⊤),eL.1 V (L₁.smul V r (L₁.presheaf.map g.op ((eL.1 T).symm e.1))) =
    L₂.smul ⟨V.dom,V.map≫h⟩ r (L₂.presheaf.map g'.op e.1):=fun r=>by
   rw[eL.2.2,eL.2.1];congr 2;exact (eL.1 T).apply_symm_apply e.1
  refine ⟨fun r₁ r₂ hr=>(e.2 _ g').1 ?_,fun y => ?_⟩
  · exact (hmap r₁).symm.trans ((congrArg (eL.1 V) hr).trans (hmap r₂))
  · obtain ⟨r,hr⟩:=(e.2 _ g').2 (eL.1 V y)
    exact ⟨r,(eL.1 V).injective ((hmap r).trans hr)⟩⟩
noncomputable def xz {X₁ X₂:Scheme.{0}ᵒᵖ ⥤ Type} {h:X₁ ⟶ X₂}
 {L₁:SpaceModule X₁} {L₂:SpaceModule X₂} (eL:PullbackModIso h L₁ L₂)
 (T:SpaceOver X₁) (e:xv L₁ T):xv L₂ ⟨T.dom,T.map≫h⟩ :=
 ⟨eL.1 T e.1,fun V g=>by
  let V₁:SpaceOver X₁:=⟨V.dom,yoneda.map g.1≫T.map⟩;let g₁:V₁ ⟶ T:=⟨g.1,rfl⟩
  have hv:V₁.map≫h=V.map:=by dsimp only[V₁];rw[assoc,g.2]
  have hmap:∀ r : Γ(V.dom, ⊤),L₂.presheaf.map (reindexMor hv.symm).op
    (eL.1 V₁ (L₁.smul V₁ r (L₁.presheaf.map g₁.op e.1))) =
    L₂.smul V r (L₂.presheaf.map g.op (eL.1 T e.1)):=fun r=>by
   rw[eL.2.2,eL.2.1,L₂.map_smul (reindexMor hv.symm),← map_comp_apply]
   have hid:(reindexMor hv.symm).1.appTop.hom r=r:=by
    change (Scheme.Hom.appTop (𝟙 V.dom)).hom r=r;rw[id_appTop];rfl
   rw[hid];congr 2
  let eqv:L₁.presheaf.obj (op V₁) ≃ L₂.presheaf.obj (op V) :=
   (eL.1 V₁).toEquiv.trans (reindexEquiv L₂ hv.symm).toEquiv
  have hcomp:(fun r=>L₂.smul V r (L₂.presheaf.map g.op (eL.1 T e.1))) =
   eqv ∘ (fun r=>L₁.smul V₁ r (L₁.presheaf.map g₁.op e.1)) :=
   funext fun r=>(hmap r).symm
  rw[hcomp];exact eqv.bijective.comp (e.2 V₁ g₁)⟩
lemma uh {X₁ X₂:Scheme.{0}ᵒᵖ ⥤ Type} {h:X₁ ⟶ X₂}
 {L₁:SpaceModule X₁} {L₂:SpaceModule X₂} (eL:PullbackModIso h L₁ L₂)
 (T:SpaceOver X₁) (e:xv L₁ T) (s:L₁.presheaf.obj (op T)) :
 xn L₂ (xz eL T e) (eL.1 T s)=xn L₁ e s :=
 zx L₂ (xz eL T e) (by
  change L₂.smul _ _ (eL.1 T e.1)=eL.1 T s;rw[← eL.2.2,yJ])
lemma x3 {X:Scheme.{0}ᵒᵖ ⥤ Type} (L:SpaceModule X) {W:Scheme.{0}}
 (eW:yoneda.obj W⟶X) (heW:IsSpaceEtaleCover eW) (e₀:xv L ⟨W,eW⟩)
 {m : ℕ} (σ:uY (yB L eW heW e₀ m))
 {T₁ T₂:SpaceOver X} (k:T₁ ⟶ T₂) (e:xv L T₂) :
 k.1.appTop.hom (xD L eW heW e₀ (σ.1 T₂) e) =
  xD L eW heW e₀ (σ.1 T₁) (xk k e):=by
 apply yr eW heW T₁;refine Eq.trans ?_ (xZ L eW heW e₀ (σ.1 T₁) (xk k e)).symm
 have h1:(xi eW heW T₁).appTop.hom (k.1.appTop.hom (xD L eW heW e₀ (σ.1 T₂) e)) =
  (xy eW heW k).appTop.hom
   ((xi eW heW T₂).appTop.hom (xD L eW heW e₀ (σ.1 T₂) e)):=by
  rw[← CommRingCat.comp_apply,← comp_appTop,← xJ,comp_appTop,CommRingCat.comp_apply]
 have hσk:(xy eW heW k).appTop.hom (σ.1 T₂).1=(σ.1 T₁).1 :=congrArg Subtype.val (σ.2 k)
 rw[h1,xZ L eW heW e₀ (σ.1 T₂) e,map_mul,map_pow,hσk];congr 2
 let P₁:SpaceOver X:=⟨xR eW heW T₁,yoneda.map (xi eW heW T₁)≫T₁.map⟩
 let P₂:SpaceOver X:=⟨xR eW heW T₂,yoneda.map (xi eW heW T₂)≫T₂.map⟩
 let lk:P₁ ⟶ P₂:=⟨xy eW heW k,by
  dsimp only[P₁,P₂];rw[← assoc,← yoneda.map_comp,xJ,yoneda.map_comp,assoc,k.2]⟩
 rw[← y4 L lk,xT,xT]
 have ha:lk≫(⟨xi eW heW T₂,rfl⟩:P₂ ⟶ T₂)=(⟨xi eW heW T₁,rfl⟩:P₁ ⟶ T₁)≫k :=Subtype.ext (xJ eW heW k)
 have hb:L.presheaf.map lk.op (L.presheaf.map (op (⟨xr eW heW T₂,(xj eW heW T₂).w.symm⟩ :
   P₂ ⟶ ⟨W,eW⟩)) e₀.1) =
  L.presheaf.map (op (⟨xr eW heW T₁,(xj eW heW T₁).w.symm⟩ :
   P₁ ⟶ ⟨W,eW⟩)) e₀.1:=by
  rw[← map_comp_apply]
  exact congrArg (fun u=>L.presheaf.map u e₀.1) (congrArg Quiver.Hom.op (Subtype.ext (yd eW heW k)))
 rw[ha];exact congrArg (xn L _) hb
lemma zq {X:Scheme.{0}ᵒᵖ ⥤ Type} (L:SpaceModule X) {W:Scheme.{0}}
 (eW:yoneda.obj W⟶X) (heW:IsSpaceEtaleCover eW) (e₀:xv L ⟨W,eW⟩)
 {m : ℕ} {T:SpaceOver X} (s:zc L eW heW e₀ m T)
 (e₁ e₂:xv L T) :
 xD L eW heW e₀ s e₂ =
  (xn L e₂ e₁.1)^m*xD L eW heW e₀ s e₁:=by
 apply yr eW heW T;rw[xZ];symm;let Pov:SpaceOver X:=⟨xR eW heW T,yoneda.map (xi eW heW T)≫T.map⟩
 rw[map_mul,map_pow,xZ,← mul_assoc,← mul_pow];congr 2
 rw[← y4 L (⟨xi eW heW T,rfl⟩:Pov⟶T) e₂ e₁.1,mul_comm]
 exact (ze L (xk (⟨xi eW heW T,rfl⟩:Pov⟶T) e₂) (xk (⟨xi eW heW T,rfl⟩:Pov⟶T) e₁) _).symm
lemma wN {A C:Type} [CommRing A] [CommRing C] (φ:A →+* C) (qbC:RingHom.Flat φ) (J:Ideal C)
 (uk:let _:Algebra A C := φ.toAlgebra
  Ideal.map (Algebra.TensorProduct.includeLeft (R:=A) (S:=A) (A:=C) (B:=C)).toRingHom J ≤
   Ideal.map (Algebra.TensorProduct.includeRight (R:=A) (A:=C) (B:=C)).toRingHom J) :
 Ideal.map φ (Ideal.comap φ J)=J:=by
 let _:Algebra A C := φ.toAlgebra;have _:Module.Flat A C:=qbC
 refine le_antisymm Ideal.map_comap_le fun c hc => ?_
 let I:Ideal A:=Ideal.comap φ J;let qdP:C →ₗ[A] (C⧸J):=(Submodule.mkQ J).restrictScalars A
 let ψ₁:TensorProduct A C C →ₗ[A] TensorProduct A C (C⧸J) :=
  LinearMap.lTensor C qdP
 let S:Ideal (TensorProduct A C C) :=
  { carrier:={z | ∀ r:TensorProduct A C C, ψ₁ (r*z)=0}
    add_mem':=fun {u v} hu hv r=>by rw[mul_add,map_add,hu r,hv r,add_zero]
    zero_mem':=fun r=>by rw[mul_zero,map_zero]
    smul_mem':=fun r' {z} hz r=>by rw[smul_eq_mul,← mul_assoc];exact hz (r*r') }
 have hleS:Ideal.map (Algebra.TensorProduct.includeRight (R:=A) (A:=C) (B:=C)).toRingHom J ≤
  S:=Ideal.map_le_iff_le_comap.mpr fun y hy r=>by
  refine TensorProduct.induction_on r (by rw[zero_mul,map_zero])
   (fun c₁ c₂ => ?_) (fun u v hu hv=>by rw[add_mul,map_add,hu,hv,add_zero])
  change ψ₁ ((c₁ ⊗ₜ[A] c₂)*(1 ⊗ₜ[A] y))=0;rw[Algebra.TensorProduct.tmul_mul_tmul,mul_one]
  have h0:Submodule.mkQ J (c₂ * y)=0 :=
   (eq_zero_iff_mem (I:=J)).mpr (J.mul_mem_left c₂ hy)
  show LinearMap.lTensor C qdP (c₁ ⊗ₜ[A] (c₂ * y))=0
  rw[LinearMap.lTensor_tmul];change c₁ ⊗ₜ[A] Submodule.mkQ J (c₂ * y)=0
  rw[h0,TensorProduct.tmul_zero]
 have hc1:c ⊗ₜ[A] (Ideal.Quotient.mk J 1)=0:=by
  have zh:(Algebra.TensorProduct.includeLeft (R:=A) (S:=A) (A:=C) (B:=C)).toRingHom c ∈
   S:=hleS (uk (mem_map_of_mem _ hc))
  have h0:=zh 1;rw[one_mul] at h0;exact h0
 let φlin:A →ₗ[A] C :=
  { toFun := φ,map_add':=map_add φ
    map_smul':=fun r a=>by show φ (r*a) = φ r * φ a;exact map_mul φ r a }
 let ι:(A⧸I) →ₗ[A] (C⧸J) :=
  Submodule.liftQ I (qdP.comp φlin)
   (fun a ha=>by
    show Ideal.Quotient.mk J (φ a)=0
    exact (eq_zero_iff_mem (I:=J)).mpr ha)
 have hι_inj:Injective ι:=fun q₁ q₂ h=>by
  obtain ⟨a,rfl⟩:=Submodule.Quotient.mk_surjective I q₁
  obtain ⟨b,rfl⟩:=Submodule.Quotient.mk_surjective I q₂
  change Ideal.Quotient.mk J (φ a)=Ideal.Quotient.mk J (φ b) at h
  change Ideal.Quotient.mk I a=Ideal.Quotient.mk I b;rw[← sub_eq_zero,← map_sub,← map_sub] at h
  rw[← sub_eq_zero,← map_sub]
  exact (eq_zero_iff_mem (I:=I)).mpr
   ((eq_zero_iff_mem (I:=J)).mp h)
 have hcI:c ⊗ₜ[A] (Ideal.Quotient.mk I 1)=0 :=
  Module.Flat.lTensor_preserves_injective_linearMap ι hι_inj (by
   rw[map_zero,LinearMap.lTensor_tmul];change c ⊗ₜ[A] Ideal.Quotient.mk J (φ 1)=0
   rw[map_one];exact hc1)
 let I':Ideal C:=Ideal.map φ I
 let blin:C →ₗ[A] (A⧸I) →ₗ[A] (C⧸I') :=
  { toFun:=fun x=>Submodule.liftQ I
     { toFun:=fun a=>Ideal.Quotient.mk I' (φ a*x)
       map_add':=fun a₁ a₂=>by rw[map_add,add_mul,map_add]
       map_smul':=fun r a=>by
        show Ideal.Quotient.mk I' (φ (r*a)*x) =
         Ideal.Quotient.mk I' (φ r)*Ideal.Quotient.mk I' (φ a*x)
        rw[← map_mul,map_mul φ,mul_assoc] }
     (fun a ha=>(eq_zero_iff_mem (I:=I')).mpr (I'.mul_mem_right x (mem_map_of_mem φ ha)))
    map_add':=fun x₁ x₂=>LinearMap.ext fun q=>by
     obtain ⟨a,rfl⟩:=Submodule.Quotient.mk_surjective I q
     show Ideal.Quotient.mk I' (φ a*(x₁ + x₂)) =
      Ideal.Quotient.mk I' (φ a*x₁)+Ideal.Quotient.mk I' (φ a*x₂)
     rw[mul_add,map_add]
    map_smul':=fun r x=>LinearMap.ext fun q=>by
     obtain ⟨a,rfl⟩:=Submodule.Quotient.mk_surjective I q
     show Ideal.Quotient.mk I' (φ a*(φ r*x)) = Ideal.Quotient.mk I' (φ r*(φ a*x))
     ring_nf }
 have h0:=congrArg (TensorProduct.lift blin) hcI;rw[map_zero,TensorProduct.lift.tmul] at h0
 change Ideal.Quotient.mk I' (φ 1*c)=0 at h0;rw[map_one,one_mul] at h0
 exact (eq_zero_iff_mem (I:=I')).mp h0
lemma uS {A C:Type} [CommRing A] [CommRing C] (φ:A →+* C)
 (_:RingHom.Flat φ) (hsurj:Function.Surjective (PrimeSpectrum.comap φ)) :
 Injective φ ∧ ∀ I:Ideal A,Ideal.comap φ (Ideal.map φ I)=I:=by
 have qcc:∀ K:Ideal A,K≠⊤→Ideal.map φ K≠⊤:=fun K hK htop=>by
  obtain ⟨𝔪,h𝔪,hK𝔪⟩:=K.exists_le_maximal hK;obtain ⟨𝔭,h𝔭⟩:=hsurj ⟨𝔪,h𝔪.isPrime⟩
  have hle:Ideal.map φ K ≤ 𝔭.asIdeal:=Ideal.map_le_iff_le_comap.mpr
   (hK𝔪.trans (le_of_eq (congrArg PrimeSpectrum.asIdeal h𝔭).symm))
  exact 𝔭.isPrime.ne_top (top_le_iff.mp (htop▸hle))
 have qdu:∀ I:Ideal A,RingHom.Flat φ → Ideal.comap φ (Ideal.map φ I)=I:=fun I hfl=>by
  let _:Algebra A C := φ.toAlgebra;have _:Module.Flat A C:=hfl
  refine le_antisymm (fun a ha => ?_) Ideal.le_comap_map
  let J:Ideal A :=
   { carrier:={r | r*a∈I}
     add_mem':=fun {u v} hu hv=>by show (u+v)*a∈I;rw[add_mul];exact I.add_mem hu hv
     zero_mem':=by show 0*a∈I;rw[zero_mul];exact I.zero_mem
     smul_mem':=fun s {u} hu=>by
      show (s*u)*a∈I;rw[mul_assoc];exact I.mul_mem_left s hu }
  let f:(A⧸J) →ₗ[A] (A⧸I) :=
   Submodule.liftQ J
    { toFun:=fun r=>Ideal.Quotient.mk I (r*a)
      map_add':=fun r₁ r₂=>by rw[add_mul,map_add]
      map_smul':=fun s r=>by
       show Ideal.Quotient.mk I (s*r*a)=Ideal.Quotient.mk I s*Ideal.Quotient.mk I (r*a)
       rw[← map_mul,mul_assoc] }
    (fun r hr=>by
     show Ideal.Quotient.mk I (r*a)=0
     exact (eq_zero_iff_mem (I:=I)).mpr hr)
  have qdV:Injective f:=fun q₁ q₂ hq=>by
   obtain ⟨r₁,rfl⟩:=Submodule.Quotient.mk_surjective J q₁
   obtain ⟨r₂,rfl⟩:=Submodule.Quotient.mk_surjective J q₂
   change Ideal.Quotient.mk I (r₁ * a)=Ideal.Quotient.mk I (r₂ * a) at hq
   change Ideal.Quotient.mk J r₁ = Ideal.Quotient.mk J r₂
   rw[← sub_eq_zero,← map_sub,← sub_mul] at hq;rw[← sub_eq_zero,← map_sub]
   exact (eq_zero_iff_mem (I:=J)).mpr
    ((eq_zero_iff_mem (I:=I)).mp hq)
  have qb8:=Module.Flat.lTensor_preserves_injective_linearMap (M:=C) f qdV
  have h1a:(1:C) ⊗ₜ[A] Ideal.Quotient.mk I a=0:=by
   let I':Ideal C:=Ideal.map φ I
   have zh:∀ c∈I',c ⊗ₜ[A] Ideal.Quotient.mk I 1=(0:TensorProduct A C (A⧸I)) :=
    fun c hc=>Submodule.span_induction
     (fun _ ⟨b,hb,hbc⟩=>by
      rw[← hbc]
      have h1 : φ b ⊗ₜ[A] Ideal.Quotient.mk I 1=(1:C) ⊗ₜ[A] Ideal.Quotient.mk I b:=by
       have hba:b • (1:C) = φ b:=mul_one (φ b);rw[← hba,TensorProduct.smul_tmul];congr 1
       show Ideal.Quotient.mk I (b*1) = _;rw[mul_one]
      rw[h1,(eq_zero_iff_mem (I:=I)).mpr hb,TensorProduct.tmul_zero])
     (TensorProduct.zero_tmul _ _)
     (fun u v _ _ hu hv=>by rw[TensorProduct.add_tmul,hu,hv,add_zero])
     (fun d u _ hu=>by
      let qe0:C →ₗ[A] C :=
       { toFun:=fun x=>d*x
         map_add':=mul_add d
         map_smul':=fun r x=>by show d*(φ r*x) = φ r*(d*x);ring }
      have:=congrArg (LinearMap.rTensor (A⧸I) qe0) hu
      simpa[qe0] using this) hc
   have h0:=zh (φ a) ha
   have heq : φ a ⊗ₜ[A] Ideal.Quotient.mk I 1=(1:C) ⊗ₜ[A] Ideal.Quotient.mk I a:=by
    have haa:a • (1:C) = φ a:=mul_one (φ a);rw[← haa,TensorProduct.smul_tmul];congr 1
    show Ideal.Quotient.mk I (a*1) = _;rw[mul_one]
   exact heq.symm.trans h0
  have h1J:(1:C) ⊗ₜ[A] Ideal.Quotient.mk J 1=0:=qb8 (by
   rw[map_zero,LinearMap.lTensor_tmul]
   show (1:C) ⊗ₜ[A] Ideal.Quotient.mk I (1*a)=0;rw[one_mul];exact h1a)
  let J':Ideal C:=Ideal.map φ J
  let toJ:TensorProduct A C (A⧸J) →ₗ[A] (C⧸J') :=
   TensorProduct.lift
    { toFun:=fun c=>Submodule.liftQ J
       { toFun:=fun r=>Ideal.Quotient.mk J' (φ r*c)
         map_add':=fun r₁ r₂=>by rw[map_add,add_mul,map_add]
         map_smul':=fun s r=>by
          show Ideal.Quotient.mk J' (φ (s*r)*c) =
           Ideal.Quotient.mk J' (φ s)*Ideal.Quotient.mk J' (φ r*c)
          rw[← map_mul,map_mul φ,mul_assoc] }
       (fun r hr=>by
        show Ideal.Quotient.mk J' (φ r*c)=0
        exact (eq_zero_iff_mem (I:=J')).mpr (J'.mul_mem_right c (mem_map_of_mem φ hr)))
      map_add':=fun c₁ c₂=>LinearMap.ext fun q=>by
       obtain ⟨r,rfl⟩:=Submodule.Quotient.mk_surjective J q
       show Ideal.Quotient.mk J' (φ r*(c₁ + c₂)) =
        Ideal.Quotient.mk J' (φ r*c₁)+Ideal.Quotient.mk J' (φ r*c₂)
       rw[mul_add,map_add]
      map_smul':=fun s c=>LinearMap.ext fun q=>by
       obtain ⟨r,rfl⟩:=Submodule.Quotient.mk_surjective J q
       show Ideal.Quotient.mk J' (φ r*(φ s*c)) =
        Ideal.Quotient.mk J' (φ s)*Ideal.Quotient.mk J' (φ r*c)
       rw[← map_mul];congr 1;ring }
  have qfH:(1:C)∈J':=by
   have:=congrArg toJ h1J
   rw[map_zero,TensorProduct.lift.tmul] at this;change Ideal.Quotient.mk J' (φ 1*1)=0 at this
   rw[map_one,one_mul] at this;exact (eq_zero_iff_mem (I:=J')).mp this
  have qfs:J=⊤:=by
   by_contra hJne
   exact qcc J hJne (Ideal.eq_top_of_isUnit_mem J' qfH isUnit_one)
  have qfq:(1:A)∈J:=qfs▸Submodule.mem_top;have h1a':1*a∈I:=qfq;rwa[one_mul] at h1a'
 have hcm:=fun I=>qdu I ‹RingHom.Flat φ›
 exact ⟨fun a b hab=>by
  have:a - b∈Ideal.comap φ (Ideal.map φ (⊥:Ideal A)):=by
   simp only[Ideal.map_bot,Ideal.mem_comap,Ideal.mem_bot,map_sub,hab,sub_self]
  rw[hcm ⊥,Ideal.mem_bot] at this;exact sub_eq_zero.mp this,hcm⟩
lemma zH {V U:Scheme.{0}} [IsAffine V] [IsAffine U] (p:V⟶U) [Etale p] [Surjective p] :
 RingHom.Flat p.appTop.hom ∧
  Function.Surjective (PrimeSpectrum.comap p.appTop.hom):=by
 refine ⟨appTop (@Flat) p inferInstance,fun x => ?_⟩
 have hnat:V.isoSpec.hom≫Spec.map p.appTop=p≫U.isoSpec.hom :=(toSpecΓ_naturality p).symm
 obtain ⟨u,hu⟩:=(inferInstance:Surjective U.isoSpec.hom).1 x
 obtain ⟨v,hv⟩:=(inferInstance:Surjective p).1 u;refine ⟨V.isoSpec.hom.base v, ?_⟩
 change (V.isoSpec.hom≫Spec.map p.appTop).base v=x
 rw[hnat];show U.isoSpec.hom.base (p.base v)=x;rw[hv,hu]
lemma yX {X:Scheme.{0}ᵒᵖ ⥤ Type} {S:Scheme.{0}} [IsAffine S]
 (f:X⟶yoneda.obj S) (hsep:IsSpaceSeparated f)
 {U W V:Scheme.{0}} [IsAffine U] [IsAffine W]
 {gU:yoneda.obj U⟶X} {gW:yoneda.obj W⟶X}
 {p:V⟶U} {q:V⟶W}
 (hpb:IsPullback (yoneda.map p) (yoneda.map q) gU gW) :
 IsAffine V:=by
 let fU:U⟶S:=yonedaEquiv (gU≫f);let fW:W⟶S:=yonedaEquiv (gW≫f);have hfU:yoneda.map fU=gU≫f:=xS _
 have hfW:yoneda.map fW=gW≫f:=xS _;let P₀:Scheme.{0}:=pullback fU fW
 let a:yoneda.obj P₀ ⟶ X:=yoneda.map (pullback.fst fU fW)≫gU
 let b:yoneda.obj P₀ ⟶ X:=yoneda.map (pullback.snd fU fW)≫gW
 have hab:a≫f=b≫f:=by
  simp only[a,b,assoc,← hfU,← hfW,← yoneda.map_comp,pullback.condition]
 obtain ⟨V',c,p₂,uG,hcl⟩:=hsep P₀ a b hab;have _:IsClosedImmersion c:=hcl
 have _:IsAffine V':=isAffine_of_isAffineHom c
 have qe1:p≫fU=q≫fW:=yoneda.map_injective (by
  rw[yoneda.map_comp,yoneda.map_comp,hfU,hfW,← assoc,← assoc,hpb.w])
 let u₀:V⟶P₀:=pullback.lift p q qe1
 have hu₀:yoneda.map u₀ ≫ Limits.prod.lift a b=(yoneda.map p≫gU)≫Limits.diag X:=by
  apply Limits.prod.hom_ext
  · rw[assoc,Limits.prod.lift_fst,assoc,diag_fst',comp_id]
    dsimp only[a,u₀];rw[← assoc,← yoneda.map_comp,pullback.lift_fst]
  · rw[assoc,Limits.prod.lift_snd,assoc,diag_snd',comp_id]
    dsimp only[b,u₀];rw[← assoc,← yoneda.map_comp,pullback.lift_snd,hpb.w]
 let α:V⟶V':=yonedaEquiv (uG.lift (yoneda.map u₀) (yoneda.map p≫gU) hu₀)
 have hαc : α ≫ c=u₀:=yoneda.map_injective (by
  rw[yoneda.map_comp];dsimp only[α];rw[xS];exact lift_fst _ _ _ _)
 have qe7:yoneda.map (c≫pullback.fst fU fW)≫gU =
  yoneda.map (c≫pullback.snd fU fW)≫gW:=by
  have h1:=congrArg (· ≫ Limits.prod.fst) uG.w;have h2:=congrArg (· ≫ Limits.prod.snd) uG.w
  rw[assoc,Limits.prod.lift_fst,assoc,diag_fst',comp_id] at h1
  rw[assoc,Limits.prod.lift_snd,assoc,diag_snd',comp_id] at h2;dsimp only[a,b] at h1 h2
  rw[yoneda.map_comp,yoneda.map_comp,assoc,assoc];exact h1.trans h2.symm
 let β:V'⟶V:=yonedaEquiv (hpb.lift
  (yoneda.map (c≫pullback.fst fU fW))
  (yoneda.map (c≫pullback.snd fU fW)) qe7)
 have hβp : β ≫ p=c≫pullback.fst fU fW:=yoneda.map_injective (by
  rw[yoneda.map_comp];dsimp only[β];rw[xS];exact lift_fst _ _ _ _)
 have hβq : β ≫ q=c≫pullback.snd fU fW:=yoneda.map_injective (by
  rw[yoneda.map_comp];dsimp only[β];rw[xS];exact lift_snd _ _ _ _)
 have hαβ : α ≫ β = 𝟙 V:=yoneda.map_injective (hpb.hom_ext
  (by rw[yoneda.map_id,id_comp,← yoneda.map_comp,assoc,hβp,← assoc,hαc];dsimp only[u₀]
      rw[pullback.lift_fst])
  (by rw[yoneda.map_id,id_comp,← yoneda.map_comp,assoc,hβq,← assoc,hαc];dsimp only[u₀]
      rw[pullback.lift_snd]))
 have hβα : β ≫ α = 𝟙 V':=yoneda.map_injective (uG.hom_ext (by
   have h1:(β ≫ α)≫c=c:=by
    rw[assoc,hαc];apply pullback.hom_ext
    · rw[assoc,pullback.lift_fst,hβp]
    · rw[assoc,pullback.lift_snd,hβq]
   rw[yoneda.map_id,id_comp,← yoneda.map_comp,h1])
  (by
   have hα2:yoneda.map α ≫ p₂ = yoneda.map p≫gU:=by
    dsimp only[α];rw[xS];exact lift_snd _ _ _ _
   have h1:=congrArg (· ≫ Limits.prod.fst) uG.w
   rw[assoc,Limits.prod.lift_fst,assoc,diag_fst',comp_id] at h1
   rw[yoneda.map_id,id_comp,yoneda.map_comp,assoc,hα2,
    ← assoc,← yoneda.map_comp,hβp,yoneda.map_comp,assoc];exact h1))
 have _:IsIso α:=⟨β,hαβ,hβα⟩;exact .of_isIso α
lemma zT {X:Scheme.{0}ᵒᵖ ⥤ Type}
 {S:Scheme.{0}} [IsAffine S] (f:X⟶yoneda.obj S) (hsep:IsSpaceSeparated f)
 {B:Type} [CommRing B] (eW:yoneda.obj (Spec (.of B))⟶X) (heW:IsSpaceEtaleCover eW)
 (J:Ideal B)
 (hJ_any:∀ {Q:Scheme.{0}} (q₁ q₂:Q⟶Spec (.of B)),yoneda.map q₁ ≫ eW=yoneda.map q₂ ≫ eW →
   Ideal.map ((ΓSpecIso (.of B)).inv≫q₁.appTop).hom J =
    Ideal.map ((ΓSpecIso (.of B)).inv≫q₂.appTop).hom J)
 (T:Scheme.{0}) (g:yoneda.obj T⟶X) :
 ∃ (ZT:Scheme.{0}) (ιT:ZT⟶T),IsClosedImmersion ιT ∧ ∀ (S':Scheme.{0}) (h:S'⟶T),
   (∀ (Q:Scheme.{0}) (u:Q⟶S') (q:Q⟶Spec (.of B)),yoneda.map u≫(yoneda.map h≫g)=yoneda.map q≫eW →
    ∀ c∈J,((ΓSpecIso (.of B)).inv≫q.appTop).hom c=0) ↔
   ∃ l:S'⟶ZT,l ≫ ιT=h:=by
 let W:Scheme.{0}:=Spec (.of B)
 let toB:∀ {Q:Scheme.{0}} (q:Q⟶W),B →+* Γ(Q, ⊤) :=
  fun q=>((ΓSpecIso (.of B)).inv≫q.appTop).hom
 have zg:∀ {Q₁ Q₂:Scheme.{0}} (k:Q₁ ⟶ Q₂) (q:Q₂ ⟶ W),
  toB (k≫q)=k.appTop.hom.comp (toB q):=fun k q=>by
  ext x;dsimp only[toB,RingHom.comp_apply];rw[comp_appTop,← assoc];rfl
 have hV:∀ U:T.affineOpens, ∃ (V:Scheme.{0}) (p:V⟶(U:Scheme.{0})) (q:V⟶W),
  IsPullback (yoneda.map p) (yoneda.map q) (yoneda.map U.1.ι ≫ g) eW ∧
   Etale p∧Surjective p∧IsAffine V:=fun U=>by
  have _:IsAffine (U:Scheme.{0}):=U.2;let Uov:SpaceOver X:=⟨U,yoneda.map U.1.ι ≫ g⟩
  exact ⟨xR eW heW Uov,xi eW heW Uov,xr eW heW Uov,xj eW heW Uov,y9 eW heW Uov,uj eW heW Uov,
   yX f hsep (xj eW heW Uov)⟩
 let vZ:∀ (U:T.affineOpens) {V:Scheme.{0}},(V⟶(U:Scheme.{0})) →
  Γ(T,U.1) →+* Γ(V, ⊤):=fun U {_} p=>(U.1.topIso.inv≫p.appTop).hom
 have kO:∀ (U:T.affineOpens) {V:Scheme.{0}} (p:V⟶(U:Scheme.{0})),Etale p→Surjective p→IsAffine V →
  RingHom.Flat (vZ U p) ∧ (∀ K₁ K₂:Ideal Γ(T,U.1),
    Ideal.map (vZ U p) K₁ = Ideal.map (vZ U p) K₂ → K₁ = K₂):=by
  intro U V p het hsurj haff;have _:IsAffine (U:Scheme.{0}):=U.2
  have _:Etale p:=het;have _:Surjective p:=hsurj;have _:IsAffine V:=haff;obtain ⟨hfl,hcs⟩:=zH p
  let eU:=U.1.topIso.commRingCatIsoToRingEquiv.symm
  have qer:RingHom.Flat (vZ U p) :=RingHom.Flat.comp (RingHom.Flat.of_bijective eU.bijective) hfl
  have hcs':Function.Surjective (PrimeSpectrum.comap (vZ U p)):=fun x=>by
   have _:x.asIdeal.IsPrime:=x.isPrime
   have hpr:(Ideal.map eU.toRingHom x.asIdeal).IsPrime :=Ideal.map_isPrime_of_equiv eU
   obtain ⟨y,hy⟩:=hcs ⟨Ideal.map eU.toRingHom x.asIdeal,hpr⟩;refine ⟨y,PrimeSpectrum.ext ?_⟩
   show Ideal.comap eU.toRingHom (Ideal.comap p.appTop.hom y.asIdeal)=x.asIdeal
   have hy':Ideal.comap p.appTop.hom y.asIdeal=Ideal.map eU.toRingHom x.asIdeal :=
    congrArg PrimeSpectrum.asIdeal hy
   rw[hy'];ext a;exact ⟨fun ha=>by
    obtain ⟨b,hb,hba⟩:=(Ideal.mem_map_iff_of_surjective _ eU.surjective).mp ha
    rwa[eU.injective hba] at hb,fun ha=>mem_map_of_mem _ ha⟩
  have hcm:=(uS (vZ U p) qer hcs').2;exact ⟨qer,fun K₁ K₂ hK=>by rw[← hcm K₁,← hcm K₂,hK]⟩
 let IU:∀ U:T.affineOpens,Ideal Γ(T,U.1):=fun U =>
  Ideal.comap (vZ U (hV U).choose_spec.choose)
   (Ideal.map (toB (hV U).choose_spec.choose_spec.choose) J)
 have qQ:∀ (U:T.affineOpens) {V:Scheme.{0}} (p:V⟶(U:Scheme.{0})) (q:V⟶W),
  Etale p→Surjective p→IsAffine V →
  yoneda.map (p≫U.1.ι)≫g=yoneda.map q≫eW →
   Ideal.map (vZ U p) (IU U)=Ideal.map (toB q) J:=by
  intro U V p q het hsurj haff hpq;let V₀:=(hV U).choose;let p₀:=(hV U).choose_spec.choose
  let q₀:=(hV U).choose_spec.choose_spec.choose
  obtain ⟨hpb₀,het₀,hsurj₀,haff₀⟩:=(hV U).choose_spec.choose_spec.choose_spec
  have _:IsAffine (U:Scheme.{0}):=U.2
  have _:Etale p₀:=het₀;have _:Surjective p₀:=hsurj₀;have _:IsAffine V₀:=haff₀
  have hmap₀:Ideal.map (vZ U p₀) (IU U)=Ideal.map (toB q₀) J:=by
   refine wN (vZ U p₀) (kO U p₀ het₀ hsurj₀ haff₀).1 (Ideal.map (toB q₀) J) ?_
   let _:Algebra Γ(T,U.1) Γ(V₀, ⊤):=(vZ U p₀).toAlgebra
   let D:=TensorProduct Γ(T,U.1) Γ(V₀, ⊤) Γ(V₀, ⊤)
   let i₁ : Γ(V₀, ⊤) →+* D :=
    (Algebra.TensorProduct.includeLeft (R := Γ(T,U.1)) (S := Γ(T,U.1))
     (A := Γ(V₀, ⊤)) (B := Γ(V₀, ⊤))).toRingHom
   let i₂ : Γ(V₀, ⊤) →+* D :=
    (Algebra.TensorProduct.includeRight (R := Γ(T,U.1))
     (A := Γ(V₀, ⊤)) (B := Γ(V₀, ⊤))).toRingHom
   let g₁:Spec (.of D)⟶V₀:=Spec.map (ofHom i₁)≫V₀.isoSpec.inv
   let g₂:Spec (.of D)⟶V₀:=Spec.map (ofHom i₂)≫V₀.isoSpec.inv
   have qdp:g₁ ≫ p₀ = g₂ ≫ p₀:=by
    have hi:p₀.appTop≫ofHom i₁ = p₀.appTop≫ofHom i₂:=by
     rw[← cancel_epi U.1.topIso.inv,← assoc,← assoc];apply hom_ext;ext a
     exact (Algebra.TensorProduct.includeLeft.commutes a).trans
      (Algebra.TensorProduct.includeRight.commutes a).symm
    have hnat:p₀ ≫ (U:Scheme.{0}).isoSpec.hom=V₀.isoSpec.hom≫Spec.map p₀.appTop :=
     toSpecΓ_naturality p₀
    have uM:∀ i' : Γ(V₀, ⊤) →+* D,(Spec.map (ofHom i')≫V₀.isoSpec.inv)≫p₀ ≫
      (U:Scheme.{0}).isoSpec.hom =
     Spec.map (p₀.appTop≫ofHom i'):=fun i'=>by
     rw[hnat,assoc,inv_hom_id_assoc,← Spec.map_comp]
    rw[← cancel_mono (U:Scheme.{0}).isoSpec.hom]
    exact (assoc g₁ p₀ _).trans ((uM i₁).trans
     ((congrArg Spec.map hi).trans ((uM i₂).symm.trans (assoc g₂ p₀ _).symm)))
   have hJd:=hJ_any (g₁ ≫ q₀) (g₂ ≫ q₀) (by
    have qbF:∀ m:Spec (.of D)⟶V₀,
     yoneda.map (m≫q₀)≫eW=yoneda.map (m≫p₀)≫yoneda.map U.1.ι ≫ g:=fun m=>by
     rw[yoneda.map_comp,yoneda.map_comp,assoc,assoc,hpb₀.w]
    rw[qbF g₁,qbF g₂,qdp])
   change Ideal.map (toB (g₁ ≫ q₀)) J=Ideal.map (toB (g₂ ≫ q₀)) J at hJd
   rw[zg,zg,← Ideal.map_map,← Ideal.map_map] at hJd
   have kr:∀ (i' : Γ(V₀, ⊤) →+* D) (K:Ideal Γ(V₀, ⊤)),Ideal.map i' K =
     Ideal.map (ΓSpecIso (.of D)).hom.hom
      (Ideal.map (Spec.map (ofHom i')≫V₀.isoSpec.inv).appTop.hom K):=by
    intro i' K;rw[Ideal.map_map];congr 1
    have h1:(Spec.map (ofHom i')≫V₀.isoSpec.inv).appTop ≫
     (ΓSpecIso (.of D)).hom=ofHom i':=by
     rw[comp_appTop,assoc,ΓSpecIso_naturality, ← assoc]
     have h2:V₀.isoSpec.inv.appTop≫(ΓSpecIso Γ(V₀, ⊤)).hom = 𝟙 Γ(V₀, ⊤):=by
      have h3:V₀.isoSpec.inv.appTop≫V₀.toSpecΓ.appTop = 𝟙 Γ(V₀, ⊤):=by
       change V₀.isoSpec.inv.appTop≫V₀.isoSpec.hom.appTop = 𝟙 Γ(V₀, ⊤)
       rw[← comp_appTop,Iso.hom_inv_id,id_appTop]
      rwa[Scheme.toSpecΓ_appTop V₀] at h3
     exact (congrArg (· ≫ ofHom i') h2).trans (id_comp _)
    exact congrArg CommRingCat.Hom.hom h1.symm
   exact le_of_eq (by rw[kr i₁,kr i₂,hJd])
  have _:Etale p:=het;have _:Surjective p:=hsurj;have _:IsAffine V:=haff;let Q:=pullback p p₀
  let π₁:Q⟶V:=pullback.fst p p₀;let π₂:Q⟶V₀:=pullback.snd p p₀;obtain ⟨qbU,hcs1⟩:=zH π₁
  have qeo:=(uS π₁.appTop.hom qbU hcs1).2
  refine (qeo _).symm.trans (Eq.trans (congrArg (Ideal.comap _) ?_) (qeo _))
  have hπ_comm : π₁.appTop.hom.comp (vZ U p) = π₂.appTop.hom.comp (vZ U p₀):=by
   ext a;change (U.1.topIso.inv≫(π₁ ≫ p).appTop).hom a = (U.1.topIso.inv≫(π₂ ≫ p₀).appTop).hom a
   rw[pullback.condition]
  rw[Ideal.map_map,hπ_comm,← Ideal.map_map,hmap₀,Ideal.map_map,Ideal.map_map, ← zg,← zg]
  exact hJ_any (π₂ ≫ q₀) (π₁ ≫ q) (by
   have h1:(π₂ ≫ p₀)≫U.1.ι = π₁ ≫ p≫U.1.ι:=by
    rw[← pullback.condition,assoc]
   calc yoneda.map (π₂ ≫ q₀)≫eW
       = yoneda.map ((π₂ ≫ p₀)≫U.1.ι)≫g:=by
           simp only[yoneda.map_comp,assoc];rw[← hpb₀.w]
     _ = yoneda.map (π₁ ≫ q)≫eW:=by
           rw[h1,yoneda.map_comp,assoc,hpq,← assoc,← yoneda.map_comp])
 let Idata:Scheme.IdealSheafData T :=
  { ideal:=IU
    map_ideal_basicOpen:=fun U r=>by
     let Ur:T.affineOpens:=T.affineBasicOpen r;have hle:Ur.1≤U.1:=T.basicOpen_le r
     let V:=(hV U).choose;let p:=(hV U).choose_spec.choose
     let q:=(hV U).choose_spec.choose_spec.choose
     obtain ⟨hpb,het,hsurj,haff⟩:=(hV U).choose_spec.choose_spec.choose_spec
     have _:IsAffine (U:Scheme.{0}):=U.2;have _:IsAffine (Ur:Scheme.{0}):=Ur.2
     have _:Etale p:=het;have _:Surjective p:=hsurj;have _:IsAffine V:=haff
     let inc:(Ur:Scheme.{0})⟶(U:Scheme.{0}):=T.homOfLE hle;let Vr:Scheme.{0}:=pullback inc p
     let pr:Vr⟶(Ur:Scheme.{0}):=pullback.fst inc p;let jV:Vr⟶V:=pullback.snd inc p
     refine (kO Ur pr inferInstance inferInstance inferInstance).2 _ _ ?_
     have hinc:pr≫Ur.1.ι = jV≫p≫U.1.ι:=by
      have hi':inc≫U.1.ι = Ur.1.ι:=homOfLE_ι T hle
      rw[← hi'];exact (assoc pr inc _).symm.trans
       ((congrArg (· ≫ U.1.ι) pullback.condition).trans (assoc jV p _))
     have hq_r:yoneda.map (pr≫Ur.1.ι)≫g=yoneda.map (jV≫q)≫eW:=by
      rw[hinc];simp only[yoneda.map_comp,assoc];rw[hpb.w]
     rw[qQ Ur pr (jV≫q) inferInstance inferInstance inferInstance hq_r]
     refine (Ideal.map_map _ _).trans ?_
     have zI:(vZ Ur pr).comp (T.presheaf.map (homOfLE hle).op).hom =
      jV.appTop.hom.comp (vZ U p):=by
      ext a
      change (T.presheaf.map (homOfLE hle).op≫Ur.1.topIso.inv≫pr.appTop).hom a =
       (U.1.topIso.inv≫(jV≫p).appTop).hom a
      have h1:T.presheaf.map (homOfLE hle).op≫Ur.1.topIso.inv =
       U.1.topIso.inv≫inc.appTop:=by
       rw[topIso_inv,topIso_inv,Scheme.Hom.appTop,Scheme.homOfLE_app]
       exact ((T.presheaf.map_comp _ _).symm.trans (congrArg T.presheaf.map (elim _ _))).trans
        (T.presheaf.map_comp _ _)
      rw[← assoc,h1,assoc,← comp_appTop,pullback.condition]
     refine (congrArg (Ideal.map · (IU U)) zI).trans ?_
     rw[← Ideal.map_map,qQ U p q het hsurj haff (by rw[yoneda.map_comp,assoc,hpb.w]),
      Ideal.map_map,← zg] }
 refine ⟨Idata.subscheme,Idata.subschemeι,inferInstance,fun S' h => ?_⟩
 have qbM:(∃ l:S'⟶Idata.subscheme,l≫Idata.subschemeι = h) ↔
  ∀ U:T.affineOpens,IU U≤ker (h.app U.1).hom:=by
  constructor
  · rintro ⟨l,rfl⟩ U a ha
    show ((l≫Idata.subschemeι).app U.1).hom a=0
    have h0:(Idata.subschemeι.app U.1).hom a=0:=by
     rw[Idata.subschemeι_app U,CommRingCat.comp_apply]
     have hq:(ofHom (Ideal.Quotient.mk (IU U))).hom a=0 :=
      (eq_zero_iff_mem (I:=IU U)).mpr ha
     rw[hq,map_zero]
    rw[Scheme.Hom.comp_app];change (l.app _).hom ((Idata.subschemeι.app U.1).hom a)=0
    rw[h0,map_zero]
  · intro hle
    have qaT:Idata.subschemeι.ker≤h.ker:=by
     rw[Idata.ker_subschemeι];exact Scheme.IdealSheafData.le_ofIdeals_iff.mpr hle
    exact ⟨IsClosedImmersion.lift Idata.subschemeι h qaT,
     IsClosedImmersion.lift_fac Idata.subschemeι h qaT⟩
 rw[qbM];refine ⟨fun hZ U a ha => ?_,fun hle Q u q huq c hc => ?_⟩
 · have wu:∀ x:h ⁻¹ᵁ U.1,
    ∃ Wx:S'.Opens,IsAffineOpen Wx∧x.1∈Wx∧Wx≤h ⁻¹ᵁ U.1:=fun x=>by
    obtain ⟨_,⟨Wx,hWx,rfl⟩,hxW,vo⟩ :=
     S'.isBasis_affineOpens.exists_subset_of_mem_open x.2 (h ⁻¹ᵁ U.1).2
    exact ⟨Wx,hWx,hxW,vo⟩
   refine TopCat.Sheaf.eq_of_locally_eq' S'.sheaf (fun x:h ⁻¹ᵁ U.1=>(wu x).choose)
    (h ⁻¹ᵁ U.1) (fun x=>homOfLE (wu x).choose_spec.2.2)
    (fun y hy=>mem_iSup.mpr ⟨⟨y,hy⟩,(wu ⟨y,hy⟩).choose_spec.2.1⟩)
    ((h.app U.1).hom a) 0 fun x => ?_
   rw[map_zero];let Wx:=(wu x).choose;have _:IsAffine (Wx:Scheme.{0}):=(wu x).choose_spec.1
   have vo:Wx≤h ⁻¹ᵁ U.1:=(wu x).choose_spec.2.2;have _:IsAffine (U:Scheme.{0}):=U.2
   let hU:(Wx:Scheme.{0})⟶(U:Scheme.{0}):=h.resLE U.1 Wx vo;let V:=(hV U).choose
   let p:=(hV U).choose_spec.choose;let q:=(hV U).choose_spec.choose_spec.choose
   obtain ⟨hpb,het,hsurj,haff⟩:=(hV U).choose_spec.choose_spec.choose_spec
   have _:Etale p:=het;have _:Surjective p:=hsurj;have _:IsAffine V:=haff;let Q:=pullback hU p
   let π₁:Q⟶(Wx:Scheme.{0}):=pullback.fst hU p;let π₂:Q⟶V:=pullback.snd hU p
   obtain ⟨qbU,hcs1⟩:=zH π₁
   suffices h0:Wx.topIso.inv.hom ((S'.presheaf.map (homOfLE vo).op).hom ((h.app U.1).hom a))=0 from
    Wx.topIso.commRingCatIsoToRingEquiv.symm.injective (h0.trans (map_zero _).symm)
   apply (uS π₁.appTop.hom qbU hcs1).1;rw[map_zero]
   have zI : π₁.appTop.hom (Wx.topIso.inv.hom
    ((S'.presheaf.map (homOfLE vo).op).hom ((h.app U.1).hom a))) =
    π₂.appTop.hom (vZ U p a):=by
    change (h.app U.1≫S'.presheaf.map (homOfLE vo).op ≫
     Wx.topIso.inv ≫ π₁.appTop).hom a=(U.1.topIso.inv≫(π₂ ≫ p).appTop).hom a
    have h1:U.1.topIso.inv≫hU.appTop =
     h.app U.1≫S'.presheaf.map (homOfLE vo).op≫Wx.topIso.inv:=by
     have hcomp:hU.appTop=(h ∣_ U.1).appTop≫(S'.homOfLE vo).appTop :=comp_appTop _ _
     rw[hcomp,Scheme.Hom.appTop,morphismRestrict_app',Scheme.Hom.appTop,
      Scheme.homOfLE_app,topIso_inv,topIso_inv,
      Scheme.Hom.app_eq_appLE]
     have ha:=Scheme.Hom.map_appLE h
      (show (h ⁻¹ᵁ U.1).ι ''ᵁ ((h ∣_ U.1) ⁻¹ᵁ ⊤)≤h ⁻¹ᵁ (U.1.ι ''ᵁ ⊤) from
       fun y ⟨z,_,hz⟩=>hz▸⟨(h ∣_ U.1).base z,trivial,
        by change ((h ∣_ U.1)≫U.1.ι).base z=h.base ((h ⁻¹ᵁ U.1).ι.base z)
           rw[morphismRestrict_ι];rfl⟩)
      (eqToHom U.1.isOpenEmbedding_obj_top).op
     have hb:=Scheme.Hom.appLE_map h (show (h ⁻¹ᵁ U.1).ι ''ᵁ ((h ∣_ U.1) ⁻¹ᵁ ⊤)≤h ⁻¹ᵁ U.1 from
       fun y ⟨z,_,hz⟩=>hz▸z.2)
      (homOfLE (show Wx.ι ''ᵁ ((S'.homOfLE vo) ⁻¹ᵁ ⊤) ≤ (h ⁻¹ᵁ U.1).ι ''ᵁ ((h ∣_ U.1) ⁻¹ᵁ ⊤) from
       fun y ⟨z,_,hz⟩=>⟨⟨y,vo (hz▸z.2)⟩,trivial,rfl⟩)).op
     have hc:=Scheme.Hom.appLE_map h (le_rfl:h ⁻¹ᵁ U.1≤h ⁻¹ᵁ U.1) (homOfLE vo).op
     have hd:=Scheme.Hom.appLE_map h vo (eqToHom Wx.isOpenEmbedding_obj_top).op
     refine ((assoc _ _ _).symm.trans ((congrArg (· ≫ _) ha).trans hb)).trans ?_
     exact hd.symm.trans ((congrArg (· ≫ _) hc.symm).trans (assoc _ _ _))
    have qag:U.1.topIso.inv≫(π₂ ≫ p).appTop =
     h.app U.1≫S'.presheaf.map (homOfLE vo).op≫Wx.topIso.inv ≫ π₁.appTop:=by
     rw[← pullback.condition,comp_appTop,← assoc,h1];simp only[assoc];rfl
    exact congrArg (fun φ : Γ(T,U.1) ⟶ Γ(Q, ⊤) => φ.hom a) qag.symm
   rw[zI]
   have zh:vZ U p a∈Ideal.map (toB q) J :=
    qQ U p q het hsurj haff (by rw[yoneda.map_comp,assoc,hpb.w]) ▸ mem_map_of_mem (vZ U p) ha
   have qaF:Ideal.map (toB q) J≤Ideal.comap π₂.appTop.hom ⊥ :=
    Ideal.map_le_iff_le_comap.mpr fun c hc=>Ideal.mem_bot.mpr (by
     show π₂.appTop.hom (toB q c)=0
     rw[← RingHom.comp_apply,← zg];refine hZ Q (π₁ ≫ Wx.ι) (π₂ ≫ q) ?_ c hc
     have h1:(π₁ ≫ Wx.ι)≫h = π₂ ≫ p≫U.1.ι:=by
      have hr:hU≫U.1.ι = Wx.ι ≫ h:=resLE_comp_ι h vo;rw[assoc,← hr,← assoc,pullback.condition,assoc]
     rw[← assoc,← yoneda.map_comp,h1];simp only[yoneda.map_comp,assoc];rw[hpb.w])
   exact Ideal.mem_bot.mp (qaF zh)
 · refine TopCat.Sheaf.eq_of_locally_eq' Q.sheaf
    (fun U:T.affineOpens=>(u≫h) ⁻¹ᵁ U.1) ⊤ (fun _=>homOfLE le_top)
    (fun y _=>by
     obtain ⟨_,⟨U,hU,rfl⟩,hyU,_⟩ :=T.isBasis_affineOpens.exists_subset_of_mem_open
       (Set.mem_univ ((u≫h).base y)) isOpen_univ
     exact mem_iSup.mpr ⟨⟨U,hU⟩,hyU⟩)
    (toB q c) 0 fun U => ?_
   rw[map_zero];let V:=(hV U).choose;let p:=(hV U).choose_spec.choose
   let qV:=(hV U).choose_spec.choose_spec.choose
   obtain ⟨hpb,het,hsurj,haff⟩:=(hV U).choose_spec.choose_spec.choose_spec
   let OU:Q.Opens:=(u≫h) ⁻¹ᵁ U.1;let uU:(OU:Scheme.{0})⟶(U:Scheme.{0}):=(u≫h).resLE U.1 OU le_rfl
   have qbc:yoneda.map uU≫(yoneda.map U.1.ι ≫ g) =
    yoneda.map (OU.ι ≫ q)≫eW:=by
    calc yoneda.map uU≫yoneda.map U.1.ι ≫ g
        = yoneda.map OU.ι ≫ yoneda.map u≫yoneda.map h≫g:=by
            rw[← assoc,← yoneda.map_comp,resLE_comp_ι]
            simp only[yoneda.map_comp,assoc]
      _ = yoneda.map (OU.ι ≫ q)≫eW:=by
            rw[huq,yoneda.map_comp,assoc]
   let l:(OU:Scheme.{0})⟶V :=
    yonedaEquiv (hpb.lift (yoneda.map uU) (yoneda.map (OU.ι ≫ q)) qbc)
   have hlp:l≫p=uU:=yoneda.map_injective (by
    rw[yoneda.map_comp];dsimp only[l];rw[xS];exact lift_fst _ _ _ _)
   have hlq:l≫qV=OU.ι ≫ q:=yoneda.map_injective (by
    rw[yoneda.map_comp];dsimp only[l];rw[xS];exact lift_snd _ _ _ _)
   suffices h0:OU.topIso.inv.hom ((Q.presheaf.map (homOfLE (le_top:OU≤⊤)).op).hom (toB q c))=0 from
    OU.topIso.commRingCatIsoToRingEquiv.symm.injective (h0.trans (map_zero _).symm)
   have qdL:OU.topIso.inv.hom ((Q.presheaf.map (homOfLE le_top).op).hom (toB q c)) =
    toB (OU.ι ≫ q) c:=by
    have h1:Q.presheaf.map (homOfLE (le_top:OU≤⊤)).op≫OU.topIso.inv=OU.ι.appTop:=by
     rw[topIso_inv,Scheme.Opens.ι_appTop]
     exact (Q.presheaf.map_comp _ _).symm.trans (congrArg Q.presheaf.map (elim _ _))
    rw[zg];dsimp only[toB,RingHom.comp_apply,CommRingCat.hom_comp]
    exact congrArg (fun φ : Γ(Q, ⊤) ⟶ Γ(OU, ⊤) => φ.hom _) h1
   rw[qdL,← hlq,zg,RingHom.comp_apply]
   have zh:toB qV c∈Ideal.map (vZ U p) (IU U) :=
    qQ U p qV het hsurj haff (by rw[yoneda.map_comp,assoc,hpb.w]) ▸ mem_map_of_mem (toB qV) hc
   suffices qaF:Ideal.map (vZ U p) (IU U)≤Ideal.comap l.appTop.hom ⊥ from Ideal.mem_bot.mp (qaF zh)
   refine Ideal.map_le_iff_le_comap.mpr fun a ha=>Ideal.mem_bot.mpr ?_
   change (U.1.topIso.inv≫(l≫p).appTop).hom a=0;rw[hlp]
   have h1:U.1.topIso.inv≫uU.appTop =
    (u≫h).app U.1≫OU.topIso.inv:=by
    have hcomp:uU.appTop=((u≫h) ∣_ U.1).appTop≫(Q.homOfLE (le_rfl:OU ≤ _)).appTop :=comp_appTop _ _
    rw[hcomp,Scheme.Hom.appTop,morphismRestrict_app',Scheme.Hom.appTop,
     Scheme.homOfLE_app,topIso_inv,topIso_inv,
     Scheme.Hom.app_eq_appLE]
    have ha:=Scheme.Hom.map_appLE (u≫h)
     (show ((u≫h) ⁻¹ᵁ U.1).ι ''ᵁ (((u≫h) ∣_ U.1) ⁻¹ᵁ ⊤)≤(u≫h) ⁻¹ᵁ (U.1.ι ''ᵁ ⊤) from
      fun y ⟨z,_,hz⟩=>hz▸⟨((u≫h) ∣_ U.1).base z,trivial,by
       change (((u≫h) ∣_ U.1)≫U.1.ι).base z=(u≫h).base (((u≫h) ⁻¹ᵁ U.1).ι.base z)
       rw[morphismRestrict_ι];rfl⟩)
     (eqToHom U.1.isOpenEmbedding_obj_top).op
    have hb:=Scheme.Hom.appLE_map (u≫h)
     (show ((u≫h) ⁻¹ᵁ U.1).ι ''ᵁ (((u≫h) ∣_ U.1) ⁻¹ᵁ ⊤)≤(u≫h) ⁻¹ᵁ U.1 from fun y ⟨z,_,hz⟩=>hz▸z.2)
     (homOfLE (show OU.ι ''ᵁ ((Q.homOfLE (le_rfl:OU ≤ _)) ⁻¹ᵁ ⊤) ≤
      ((u≫h) ⁻¹ᵁ U.1).ι ''ᵁ (((u≫h) ∣_ U.1) ⁻¹ᵁ ⊤) from
      fun y ⟨z,_,hz⟩=>⟨⟨y,hz▸z.2⟩,trivial,rfl⟩)).op
    have hd:=Scheme.Hom.appLE_map (u≫h) (le_rfl:OU ≤ _) (eqToHom OU.isOpenEmbedding_obj_top).op
    refine ((assoc _ _ _).symm.trans ((congrArg (· ≫ _) ha).trans hb)).trans ?_
    exact rfl.trans hd.symm
   have hu0:((u≫h).app U.1).hom a=0:=by
    rw[Scheme.Hom.comp_app];change (u.app _).hom ((h.app U.1).hom a)=0;rw[hle U ha,map_zero]
   rw[h1,CommRingCat.comp_apply,hu0,map_zero]
lemma zX {X:Scheme.{0}ᵒᵖ ⥤ Type} (hX:IsAlgebraicSpace X)
 {S:Scheme.{0}} [IsAffine S] (f:X⟶yoneda.obj S) (hsep:IsSpaceSeparated f)
 {B:Type} [CommRing B] (eW:yoneda.obj (Spec (.of B))⟶X) (heW:IsSpaceEtaleCover eW)
 (J:Ideal B)
 (qdK:∀ (Q:Scheme.{0}) (q₁ q₂:Q⟶Spec (.of B)),IsPullback (yoneda.map q₁) (yoneda.map q₂) eW eW →
   Ideal.map ((ΓSpecIso (.of B)).inv≫q₁.appTop).hom J =
    Ideal.map ((ΓSpecIso (.of B)).inv≫q₂.appTop).hom J) :
 ∃ (Z:Scheme.{0}ᵒᵖ ⥤ Type) (i:Z⟶X),IsAlgebraicSpace Z∧HasSchematicProp @IsClosedImmersion i ∧
  spaceImage (i≫f) = {s:S | ∃ 𝔭:PrimeSpectrum B,J ≤ 𝔭.asIdeal ∧
    (yonedaEquiv (eW≫f)).base 𝔭 = s}:=by
 let W:Scheme.{0}:=Spec (.of B)
 let toB:∀ {Q:Scheme.{0}} (q:Q⟶W),B →+* Γ(Q, ⊤) :=
  fun q=>((ΓSpecIso (.of B)).inv≫q.appTop).hom
 have zg:∀ {Q₁ Q₂:Scheme.{0}} (k:Q₁ ⟶ Q₂) (q:Q₂ ⟶ W),
  toB (k≫q)=k.appTop.hom.comp (toB q):=fun k q=>by
  ext x;dsimp only[toB,RingHom.comp_apply];rw[comp_appTop,← assoc];rfl
 have hJ_any:∀ {Q:Scheme.{0}} (q₁ q₂:Q⟶W),yoneda.map q₁ ≫ eW=yoneda.map q₂ ≫ eW →
   Ideal.map (toB q₁) J=Ideal.map (toB q₂) J:=fun {Q} q₁ q₂ hq=>by
  let kh:=xj eW heW ⟨W,eW⟩
  let k:Q⟶xR eW heW ⟨W,eW⟩ :=
   yonedaEquiv (kh.lift (yoneda.map q₁) (yoneda.map q₂) hq)
  have hk₁:k≫xi eW heW ⟨W,eW⟩=q₁:=yoneda.map_injective (by
   rw[yoneda.map_comp];dsimp only[k];rw[xS];exact lift_fst _ _ _ _)
  have hk₂:k≫xr eW heW ⟨W,eW⟩=q₂:=yoneda.map_injective (by
   rw[yoneda.map_comp];dsimp only[k];rw[xS];exact lift_snd _ _ _ _)
  rw[← hk₁,← hk₂,zg,zg,← Ideal.map_map,← Ideal.map_map,qdK _ _ _ kh]
 let Zcond:∀ {T:Scheme.{0}},(yoneda.obj T⟶X)→Prop:=fun {T} g =>
  ∀ (Q:Scheme.{0}) (u:Q⟶T) (q:Q⟶W),yoneda.map u≫g=yoneda.map q≫eW→∀ c∈J,toB q c=0
 let Z:Scheme.{0}ᵒᵖ ⥤ Type :=
  { obj:=fun T=>{x:X.obj T // Zcond (yonedaEquiv.symm x)}
    map:=fun {T₁ T₂} k=>TypeCat.ofHom fun x=>⟨X.map k x.1,fun Q u q huq c hc=>by
     refine x.2 Q (u≫k.unop) q ?_ c hc
     have hnat:yoneda.map k.unop≫yonedaEquiv.symm x.1 =
      yonedaEquiv.symm (X.map k x.1) :=
      yonedaEquiv.injective (by
       simp[yonedaEquiv])
     rw[yoneda.map_comp,assoc,hnat];exact huq⟩
    map_id:=fun T=>by
     ext x
     show (X.map (𝟙 T)) x.1=x.1;rw[CategoryTheory.Functor.map_id];rfl
    map_comp:=fun k₁ k₂=>by
     ext x
     show (X.map (k₁ ≫ k₂)) x.1=(X.map k₂) ((X.map k₁) x.1)
     rw[Functor.map_comp];rfl }
 let i:Z⟶X :=
  { app:=fun _=>TypeCat.ofHom Subtype.val
    naturality:=fun _ _ _=>rfl }
 have _:Mono i:=⟨fun f₁ f₂ h12=>by
  ext S' x;exact congr_hom (NatTrans.congr_app h12 S') x⟩
 let qba:∀ {U:Scheme.{0}} (g:yoneda.obj U⟶X),Zcond g→(yoneda.obj U⟶Z) :=
  fun {U} g hg =>
   { app:=fun S'=>TypeCat.ofHom fun k =>
      ⟨g.app S' k,fun Q u q huq c hc=>by
       have heq:yonedaEquiv.symm (g.app S' k)=yoneda.map k≫g :=yonedaEquiv.injective (by
         rw[apply_symm_apply];change g.app S' k=g.app S' (𝟙 S'.unop≫k);rw[id_comp])
       rw[heq] at huq;exact hg Q (u≫k) q (by rw[yoneda.map_comp,assoc,huq]) c hc⟩
     naturality:=fun S₁ S₂ m=>by
      ext k;exact congr_hom (g.naturality m) k }
 have k0:∀ {U:Scheme.{0}} (g:yoneda.obj U⟶X) (hg:Zcond g),
  qba g hg≫i=g:=fun {_} _ _=>by ext S' k;rfl
 have qcA:HasSchematicProp @IsClosedImmersion i:=fun T g=>by
  obtain ⟨ZT, ιT,hcl,qbl⟩ :=zT f hsep eW heW J @hJ_any T g;have _:IsClosedImmersion ιT:=hcl
  let pZ:=qba (yoneda.map ιT≫g) ((qbl ZT ιT).mpr ⟨𝟙 ZT,id_comp ιT⟩)
  have zI:yoneda.map ιT≫g=pZ≫i :=(k0 (yoneda.map ιT≫g) ((qbl ZT ιT).mpr ⟨𝟙 ZT,id_comp ιT⟩)).symm
  have qt:∀ (s:PullbackCone g i) (S':Scheme.{0}ᵒᵖ) (x:s.pt.obj S'),
   ∃ l:S'.unop⟶ZT,l ≫ ιT=s.fst.app S' x:=fun s S' x=>by
   refine (qbl S'.unop (s.fst.app S' x)).mp ?_
   have h1:=congr_hom (NatTrans.congr_app s.condition S') x
   have heq:yoneda.map (s.fst.app S' x)≫g=yonedaEquiv.symm (s.snd.app S' x).1 :=
    yonedaEquiv.injective (by rw[apply_symm_apply];exact h1)
   rw[heq];exact (s.snd.app S' x).2
  refine ⟨ZT, ιT,pZ,⟨⟨zI⟩,⟨PullbackCone.IsLimit.mk zI (fun s =>
    { app:=fun S'=>TypeCat.ofHom fun x=>(qt s S' x).choose
      naturality:=fun S₁ S₂ m=>by
       ext x;refine (cancel_mono ιT).mp ?_
       show (qt s S₂ (s.pt.map m x)).choose ≫ ιT = (m.unop≫(qt s S₁ x).choose) ≫ ιT
       rw[assoc,(qt s S₁ x).choose_spec,(qt s S₂ _).choose_spec]
       exact congr_hom (s.fst.naturality m) x })
   (fun s=>by ext S' x;exact (qt s S' x).choose_spec)
   (fun s=>by
    rw[← cancel_mono i,assoc,← zI,← assoc,← s.condition]
    congr 1;ext S' x;exact (qt s S' x).choose_spec)
   (fun s d hd₁ _=>by
    ext S' x;refine (cancel_mono ιT).mp ?_
    exact (congr_hom (NatTrans.congr_app hd₁ S') x).trans (qt s S' x).choose_spec.symm)⟩⟩,hcl⟩
 have qbh:IsAlgebraicSpace Z:=by
  refine ⟨?_, ?_, ?_⟩
  · rw[isSheaf_iff_isSheaf_of_type]
    have hshX:Presieve.IsSheaf Scheme.fppfTopology X :=(isSheaf_iff_isSheaf_of_type _ _).mp hX.1
    intro T ST hST fam hcomp
    obtain ⟨x,hx,yz⟩:=hshX ST hST (fun _ k hk=>(fam k hk).1)
     (fun _ _ _ h₁ h₂ _ _ hg₁ hg₂ heq=>congrArg Subtype.val (hcomp h₁ h₂ hg₁ hg₂ heq))
    have hxZ:Zcond (yonedaEquiv.symm x):=fun Q u q huq c hc=>by
     have qey:=GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
      (yoneda.obj (Spec (.of (Polynomial ℤ)))) (ST.pullback u)
      (Scheme.fppfTopology.pullback_stable u hST)
     let qu:∀ Y:Scheme.{0}, Γ(Y, ⊤)→(Y⟶Spec (.of (Polynomial ℤ))):=fun Y s =>
      Y.toSpecΓ ≫ Spec.map (ofHom (Polynomial.eval₂RingHom (Int.castRingHom _) s))
     have qbT:∀ {Y₁ Y₂:Scheme.{0}} (k:Y₁ ⟶ Y₂) (s : Γ(Y₂, ⊤)),
      k≫qu Y₂ s=qu Y₁ (k.appTop.hom s):=fun k s=>by
      dsimp only[qu];rw[Scheme.toSpecΓ_naturality_assoc k,← Spec.map_comp];congr 2;apply hom_ext
      refine Polynomial.ringHom_ext' (RingHom.ext fun n => ?_) ?_
      · simp only[CommRingCat.hom_comp,CommRingCat.hom_ofHom,RingHom.comp_apply,
         Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C]
        exact map_intCast k.appTop.hom n
      · simp only[CommRingCat.hom_comp,CommRingCat.hom_ofHom,RingHom.comp_apply,
         Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X]
     have qeO:qu Q (toB q c)=qu Q 0 :=qey.isSeparatedFor (fun V k _=>qu V 0) _ _
       (fun V k (hk:ST.arrows (k≫u))=>by
        show k≫qu Q (toB q c)=qu V 0
        rw[qbT];congr 1;rw[← RingHom.comp_apply,← zg];refine (fam (k≫u) hk).2 V (𝟙 V) (k≫q) ?_ c hc
        rw[yoneda.map_id,id_comp,yoneda.map_comp,assoc,← huq, ← assoc,← yoneda.map_comp]
        have hxk:yonedaEquiv.symm (X.map (k≫u).op x) =
         yoneda.map (k≫u)≫yonedaEquiv.symm x :=
         yonedaEquiv.injective (by simp[yonedaEquiv])
        rw[← hxk,hx (k≫u) hk])
       (fun V k _=>by show k≫qu Q 0=qu V 0;rw[qbT,map_zero])
     have hleft:∀ s : Γ(Q, ⊤),
      ((ΓSpecIso (.of (Polynomial ℤ))).inv≫(qu Q s).appTop).hom Polynomial.X=s :=
      fun s=>by
       dsimp only[qu]
       rw[comp_appTop,← assoc,← ΓSpecIso_inv_naturality,
        assoc,Scheme.toSpecΓ_appTop,Iso.inv_hom_id,comp_id]
       exact Polynomial.eval₂_X _ s
     rw[← hleft (toB q c),qeO,hleft 0]
    exact ⟨⟨x,hxZ⟩,fun _ k hk=>Subtype.ext (hx k hk),
     fun y hy=>Subtype.ext (yz y.1 fun _ k hk=>congrArg Subtype.val (hy k hk))⟩
  · intro T g
    let a:yoneda.obj T⟶Z:=g≫Limits.prod.fst;let b:yoneda.obj T⟶Z:=g≫Limits.prod.snd
    obtain ⟨V,p₁,pX,hpbX,_⟩:=hX.2.1 T (Limits.prod.lift (a≫i) (b≫i))
    have hp12:p₁ |> fun p₁=>yoneda.map p₁ ≫ a≫i=yoneda.map p₁ ≫ b≫i:=by
     have h1:=congrArg (· ≫ Limits.prod.fst) hpbX.w;have h2:=congrArg (· ≫ Limits.prod.snd) hpbX.w
     have h1':yoneda.map p₁ ≫ a≫i=pX:=by
      simpa only[a,assoc,Limits.prod.lift_fst,diag_fst',comp_id] using h1
     have h2':yoneda.map p₁ ≫ b≫i=pX:=by
      simpa only[b,assoc,Limits.prod.lift_snd,diag_snd',comp_id] using h2
     exact h1'.trans h2'.symm
    have zI:yoneda.map p₁ ≫ g=(yoneda.map p₁ ≫ a)≫Limits.diag Z:=by
     apply Limits.prod.hom_ext
     · simp only[a,assoc,diag_fst',comp_id]
     · simp only[a,assoc,diag_snd',comp_id]
       rw[← cancel_mono i];simpa only[a,b,assoc] using hp12.symm
    refine ⟨V,p₁,yoneda.map p₁ ≫ a,⟨⟨zI⟩,⟨PullbackCone.IsLimit.mk zI
     (fun s=>hpbX.lift s.fst (s.snd≫i) (by
      apply Limits.prod.hom_ext
      · have h1:=congrArg (· ≫ Limits.prod.fst) s.condition
        simp only[assoc,diag_fst',comp_id] at h1;simp only[a,assoc,Limits.prod.lift_fst,comp_id]
        simpa only[assoc] using congrArg (· ≫ i) h1
      · have h2:=congrArg (· ≫ Limits.prod.snd) s.condition
        simp only[assoc,diag_snd',comp_id] at h2;simp only[b,assoc,Limits.prod.lift_snd,comp_id]
        simpa only[assoc] using congrArg (· ≫ i) h2))
     (fun s=>lift_fst _ _ _ _)
     (fun s=>by
      rw[← cancel_mono i,← assoc,← assoc,lift_fst];simp only[assoc]
      have h1:=congrArg (· ≫ Limits.prod.fst) s.condition;simp only[assoc,diag_fst',comp_id] at h1
      simpa only[a,assoc] using congrArg (· ≫ i) h1)
     (fun s d hd₁ _=>hpbX.hom_ext (by rw[hd₁,lift_fst]) (by
       rw[lift_snd];have h1:=congrArg (· ≫ Limits.prod.fst) hpbX.w
       have h1':yoneda.map p₁ ≫ a≫i=pX:=by
        simpa only[a,assoc,Limits.prod.lift_fst,diag_fst',comp_id] using h1
       rw[← h1',← assoc,hd₁];have hs1:=congrArg (· ≫ Limits.prod.fst) s.condition
       simp only[assoc,diag_fst',comp_id] at hs1
       simpa only[a,assoc] using congrArg (· ≫ i) hs1))⟩⟩,trivial⟩
  · obtain ⟨ZW, ιW,eZ,hpbW,_⟩:=qcA W eW
    refine ⟨ZW,eZ,fun T z => ?_⟩
    let kw:=xj eW heW ⟨T,z≫i⟩;let p:=xi eW heW ⟨T,z≫i⟩;let q:=xr eW heW ⟨T,z≫i⟩
    let qZ:xR eW heW ⟨T,z≫i⟩⟶ZW:=yonedaEquiv
     (hpbW.lift (yoneda.map q) (yoneda.map p≫z) (by rw[← kw.w,assoc]))
    have hqZ_ι:qZ ≫ ιW=q:=yoneda.map_injective (by
     rw[yoneda.map_comp];dsimp only[qZ];rw[xS];exact lift_fst _ _ _ _)
    have qbD:yoneda.map qZ≫eZ=yoneda.map p≫z:=by
     dsimp only[qZ];rw[xS];exact lift_snd _ _ _ _
    refine ⟨_,p,yoneda.map qZ,⟨⟨qbD.symm⟩,⟨PullbackCone.IsLimit.mk qbD.symm
     (fun s=>kw.lift s.fst (s.snd≫yoneda.map ιW) (by
      rw[assoc,hpbW.w,← assoc,s.condition,assoc]))
     (fun s=>lift_fst _ _ _ _)
     (fun s=>hpbW.hom_ext (by rw[assoc,← yoneda.map_comp,hqZ_ι,lift_snd])
      (by rw[assoc,qbD,IsPullback.lift_fst_assoc,s.condition]))
     (fun s d hd₁ hd₂=>kw.hom_ext (by rw[hd₁,lift_fst])
      (by rw[lift_snd,← hd₂,assoc,← yoneda.map_comp,hqZ_ι]))⟩⟩,
     y9 eW heW ⟨T,z≫i⟩,uj eW heW ⟨T,z≫i⟩⟩
 refine ⟨Z,i,qbh,qcA,Set.ext fun s=>⟨?_, ?_⟩⟩
 · rintro ⟨Ω,hΩ,yΩ,zΩ,hzy,pt,rfl⟩
   let _:Field Ω:=hΩ;let TΩ:SpaceOver X:=⟨Spec (.of Ω),zΩ ≫ i⟩;let pE:=xi eW heW TΩ
   let qE:=xr eW heW TΩ;obtain ⟨e,he⟩:=(uj eW heW TΩ).1 pt
   have hzΩ:Zcond (zΩ ≫ i):=by
    have heq:zΩ ≫ i=yonedaEquiv.symm (zΩ.app (op (Spec (.of Ω))) (𝟙 _)).1 :=
     yonedaEquiv.injective (by rw[apply_symm_apply];rfl)
    rw[heq];exact (zΩ.app (op (Spec (.of Ω))) (𝟙 _)).2
   have q5:∀ c∈J,toB qE c=0:=hzΩ _ pE qE (xj eW heW TΩ).w;refine ⟨qE.base e,fun c hc => ?_, ?_⟩
   · have hqE:qE=(xR eW heW TΩ).toSpecΓ ≫
      Spec.map ((ΓSpecIso (.of B)).inv≫qE.appTop):=by
      rw[Spec.map_comp,← Scheme.toSpecΓ_naturality_assoc qE];simp
     have hpt:qE.base e=PrimeSpectrum.comap (toB qE) ((xR eW heW TΩ).toSpecΓ.base e) :=
      congrArg (fun m:xR eW heW TΩ ⟶ W=>m.base e) hqE
     rw[hpt];show toB qE c∈((xR eW heW TΩ).toSpecΓ.base e).asIdeal
     rw[q5 c hc];exact Ideal.zero_mem _
   · have qci:qE≫yonedaEquiv (eW≫f)=pE≫yΩ:=yoneda.map_injective (by
      rw[yoneda.map_comp,yoneda.map_comp,xS,← assoc, ← (xj eW heW TΩ).w,assoc,assoc,hzy])
     show (qE≫yonedaEquiv (eW≫f)).base e=yΩ.base pt
     rw[qci];show yΩ.base (pE.base e)=yΩ.base pt;rw[he]
 · rintro ⟨𝔭,hJ𝔭,rfl⟩
   have _ : 𝔭.asIdeal.IsPrime := 𝔭.isPrime;let Ω:Type := 𝔭.asIdeal.ResidueField
   let φ:CommRingCat.of B⟶CommRingCat.of Ω:=ofHom (algebraMap B Ω);let qΩ:Spec (.of Ω)⟶W:=Spec.map φ
   let pt:Spec (.of Ω):=(⟨⊥,Ideal.isPrime_bot⟩:PrimeSpectrum Ω)
   have hpt:qΩ.base pt = 𝔭 :=PrimeSpectrum.ext (Ideal.ker_algebraMap_residueField 𝔭.asIdeal)
   have q5:∀ c∈J,toB qΩ c=0:=fun c hc=>by
    have qaT:c∈ker (algebraMap B Ω):=by
     rw[Ideal.ker_algebraMap_residueField];exact hJ𝔭 hc
    have hnat:(ΓSpecIso (.of B)).inv≫qΩ.appTop =
     φ ≫ (ΓSpecIso (.of Ω)).inv :=
     (ΓSpecIso_inv_naturality φ).symm
    change ((ΓSpecIso (.of B)).inv≫qΩ.appTop).hom c=0;rw[hnat,CommRingCat.comp_apply]
    show (ΓSpecIso (.of Ω)).inv.hom (algebraMap B Ω c)=0
    rw[mem_ker.mp qaT,map_zero]
   have hzΩ:Zcond (yoneda.map qΩ ≫ eW):=fun Q u q huq c hc=>by
    have zh:toB q c∈Ideal.map (toB (u≫qΩ)) J :=hJ_any (u≫qΩ) q huq▸mem_map_of_mem (toB q) hc
    refine Ideal.mem_bot.mp ((Ideal.map_le_iff_le_comap.mpr fun d hd => ?_) zh)
    show toB (u≫qΩ) d=0
    rw[zg,RingHom.comp_apply,q5 d hd,map_zero]
   let zΩ:=qba (yoneda.map qΩ ≫ eW) hzΩ
   refine ⟨Ω,inferInstance,qΩ ≫ yonedaEquiv (eW≫f),zΩ, ?_,pt, ?_⟩
   · rw[← assoc,k0 _ hzΩ,yoneda.map_comp,assoc,xS]
   · show (yonedaEquiv (eW≫f)).base (qΩ.base pt) = _;rw[hpt]
end A6
open A6
open AlgebraicGeometry CategoryTheory Limits Opposite BigOperators
namespace A7
section FinProd
variable {r : ℕ} (B:Fin r→Type) [∀ i,CommRing (B i)]
def yZ (i:Fin r):∀ j:Fin r,B j :=fun j=>if j=i then 1 else 0
def uR (i:Fin r):(∀ j:Fin r,B j) →+* B i :=Pi.evalRingHom B i
lemma ql (i:Fin r):uR B i (yZ B i)=1:=by
 simp[uR,yZ]
lemma qg {i j:Fin r} (h:i≠j):yZ B i*yZ B j=0:=by
 funext k;by_cases hki:k=i
 · subst hki;simp[yZ,h]
 · simp[yZ,hki]
lemma qae:∑ i:Fin r,yZ B i=1:=by
 funext k;simp[yZ]
def x5 (i:Fin r):(Spec (.of (∀ j:Fin r,B j))).Opens :=PrimeSpectrum.basicOpen (yZ B i)
lemma zb:(⨆ i:Fin r,x5 B i)=⊤ :=
 top_le_iff.mp fun 𝔭 _=>by
  by_contra h
  have zh:∀ i:Fin r,yZ B i ∈ 𝔭.asIdeal:=fun i=>by
   by_contra hi
   exact h (mem_iSup.mpr ⟨i,hi⟩)
  have h1:(1:∀ j,B j) ∈ 𝔭.asIdeal :=qae B▸Ideal.sum_mem 𝔭.asIdeal fun i _=>zh i
  exact 𝔭.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
lemma yF {i j:Fin r} (h:i≠j):x5 B i⊓x5 B j=⊥ :=
 le_bot_iff.mp fun 𝔭 ⟨hi,hj⟩=>by
  have wz:yZ B i*yZ B j ∈ 𝔭.asIdeal:=by
   rw[qg B h];exact 𝔭.asIdeal.zero_mem
  exact (𝔭.isPrime.mem_or_mem wz).elim hi hj
lemma uw (i:Fin r) :
 @IsLocalization.Away (∀ j,B j) _ (yZ B i) (B i) _ (uR B i).toAlgebra:=by
 let _:Algebra (∀ j,B j) (B i):=(uR B i).toAlgebra;refine IsLocalization.Away.mk (yZ B i) ?_ ?_ ?_
 · change IsUnit (uR B i (yZ B i));rw[ql];exact isUnit_one
 · intro b
   exact ⟨0,fun j=>if h:j=i then h▸b else 0,by
    show b*uR B i (yZ B i)^0=uR B i _;simp[uR]⟩
 · intro x y hxy
   use 1
   funext j;simp only[pow_one,Pi.mul_apply,yZ];by_cases hji:j=i
   · subst hji;simp only[↓reduceIte,one_mul];exact hxy
   · simp[hji]
noncomputable def yf (i:Fin r) :
 Spec (.of (B i))⟶Spec (.of (∀ j:Fin r,B j)) :=
 Spec.map (ofHom (uR B i))
instance q9 (i:Fin r):IsOpenImmersion (yf B i):=by
 let _:Algebra (∀ j,B j) (B i):=(uR B i).toAlgebra;have _:IsLocalization.Away (yZ B i) (B i):=uw B i
 exact AlgebraicGeometry.IsOpenImmersion.of_isLocalization (yZ B i)
lemma w0 (i:Fin r) :
 Set.range (yf B i).base=(x5 B i:Set (Spec (.of (∀ j,B j)))):=by
 let _:Algebra (∀ j,B j) (B i):=(uR B i).toAlgebra;have _:IsLocalization.Away (yZ B i) (B i):=uw B i
 exact PrimeSpectrum.localization_away_comap_range (B i) (yZ B i)
noncomputable def y5 (i:Fin r) :
 (x5 B i:Scheme.{0})≅Spec (.of (B i)) :=
 (IsOpenImmersion.isoOfRangeEq (x5 B i).ι (yf B i) (Subtype.range_val.trans (w0 B i).symm))
lemma wT (i:Fin r) :
 (y5 B i).hom≫yf B i=(x5 B i).ι :=
 IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
lemma zKι (i:Fin r) :
 (y5 B i).inv≫(x5 B i).ι = yf B i :=
 IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _
noncomputable def vL {T:Scheme.{0}} (k:T⟶Spec (.of (∀ j,B j))) (i:Fin r) :
 ((k ⁻¹ᵁ x5 B i:T.Opens):Scheme.{0})⟶Spec (.of (B i)) :=
 (k ∣_ x5 B i)≫(y5 B i).hom
lemma yN {T:Scheme.{0}} (k:T⟶Spec (.of (∀ j,B j))) (i:Fin r) :
 vL B k i≫yf B i=(k ⁻¹ᵁ x5 B i).ι ≫ k:=by
 dsimp only[vL];rw[assoc,wT,morphismRestrict_ι]
lemma zr {T Y:Scheme.{0}} (O:Fin r→T.Opens) (hO:(⨆ i,O i)=⊤) (wh:∀ {i j:Fin r},i≠j→O i⊓O j=⊥)
 (u:∀ i:Fin r,(O i:Scheme.{0})⟶Y) :
 ∃! g:T⟶Y, ∀ i:Fin r,(O i).ι ≫ g=u i:=by
 classical
 let S:Sieve T:=Sieve.ofArrows (fun i:Fin r=>(O i:Scheme.{0})) (fun i=>(O i).ι)
 have hS:S∈Scheme.fppfTopology T:=by
  refine Precoverage.generate_mem_toGrothendieck ⟨fun x => ?_, ?_⟩
  · let x' : ↥T:=x
    have hx:x'∈⨆ i,O i:=hO.symm▸trivial;obtain ⟨i,hi⟩:=(mem_iSup (s:=O) (x:=x')).mp hx
    exact ⟨(O i:Scheme.{0}),Scheme.forget.map (O i).ι,
     Presieve.map.of (ofArrows.mk i),(⟨x,hi⟩:(O i:Scheme.{0})),rfl⟩
  · rintro _ _ ⟨i⟩;exact ⟨inferInstance,inferInstance⟩
 have hsh:=GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj Y) S hS
 have kp:∀ {V:Scheme.{0}} {f:V⟶T} (v:V) (i j:Fin r) (a:V⟶(O i:Scheme.{0})) (b:V⟶(O j:Scheme.{0})),
  a≫(O i).ι = f→b≫(O j).ι = f→i=j:=by
  intro V f v i j a b ha hb
  have hi:i=j:=by
   by_contra hij
   have zh:f.base v∈O i⊓O j :=⟨by rw[← ha];exact (a.base v).2,by rw[← hb];exact (b.base v).2⟩
   rw[wh hij] at zh;exact zh
  exact hi
 let R:Presieve T:=ofArrows (fun i:Fin r=>(O i:Scheme.{0})) (fun i=>(O i).ι)
 let fam:Presieve.FamilyOfElements (yoneda.obj Y) R:=fun V f hf =>
  if hne:Nonempty V then
   let va:∃ (i:Fin r) (a:V⟶(O i:Scheme.{0})),a≫(O i).ι = f:=by
    obtain ⟨i⟩:=hf;exact ⟨i, 𝟙 _,id_comp _⟩
   va.choose_spec.choose≫u va.choose
  else
   have _:IsEmpty V:=not_nonempty_iff.mp hne
   (isInitialOfIsEmpty (X:=V)).to Y
 have y6:∀ (i:Fin r),fam (O i).ι (ofArrows.mk i)=u i:=fun i=>by
  dsimp only[fam]
  split_ifs with hne
  · obtain ⟨v⟩:=hne
    have va:∃ (j:Fin r) (a:(O i:Scheme.{0})⟶(O j:Scheme.{0})),
     a≫(O j).ι = (O i).ι:=⟨i, 𝟙 _,id_comp _⟩
    have heq:=kp v va.choose i va.choose_spec.choose (𝟙 _) va.choose_spec.choose_spec (id_comp _)
    have:∀ (j:Fin r) (a:(O i:Scheme.{0})⟶(O j:Scheme.{0})),
     j=i→a≫(O j).ι = (O i).ι → a≫u j=u i:=by
     rintro k a rfl h;rw[(cancel_mono (O k).ι).mp (h.trans (id_comp _).symm),id_comp]
    exact this _ _ heq va.choose_spec.choose_spec
  · have _:IsEmpty (O i:Scheme.{0}):=not_nonempty_iff.mp hne
    exact (isInitialOfIsEmpty (X:=(O i:Scheme.{0}))).hom_ext _ _
 have hcomp:fam.Compatible:=fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ heq=>by
  by_cases hZ:Nonempty Z
  · obtain ⟨z⟩:=hZ
    obtain ⟨i₁⟩:=hf₁;obtain ⟨i₂⟩:=hf₂;rw[y6 i₁,y6 i₂];have hi12:=kp z i₁ i₂ g₁ g₂ rfl heq.symm
    subst hi12;have h12:g₁ = g₂:=(cancel_mono (O i₁).ι).mp heq
    show g₁ ≫ u i₁ = g₂ ≫ u i₁;rw[h12]
  · have _:IsEmpty Z:=not_nonempty_iff.mp hZ
    exact (isInitialOfIsEmpty (X:=Z)).hom_ext _ _
 obtain ⟨g,hg,yz⟩:=((Presieve.isSheafFor_iff_generate R).mpr hsh) fam hcomp
 refine ⟨g,fun i=>(hg (O i).ι (ofArrows.mk i)).trans (y6 i),
  fun g' hg'=>yz g' fun V f hf=>by obtain ⟨i⟩:=hf;rw[y6 i];exact hg' i⟩
lemma qap (R:Type) [CommRing R] [∀ i,Algebra R (B i)] [∀ i,Module.Flat R (B i)] :
 Module.Flat R (∀ i:Fin r,B i) :=
 Module.Flat.of_linearEquiv (DirectSum.linearEquivFunOnFintype R (Fin r) B).symm
lemma wK (R:Type) [CommRing R] [∀ i,Algebra R (B i)] (hft:∀ i:Fin r,Algebra.FiniteType R (B i)) :
 Algebra.FiniteType R (∀ i:Fin r,B i):=by
 classical
 choose S hS using fun i=>(hft i).out
 let emb:∀ i:Fin r,B i→(∀ j:Fin r,B j) :=
  fun i b j=>if h:j=i then h▸b else 0
 let G:Finset (∀ j:Fin r,B j) :=
  Finset.univ.image (yZ B) ∪ Finset.univ.biUnion fun i=>(S i).image (emb i)
 refine ⟨⟨G,top_le_iff.mp fun x _ => ?_⟩⟩
 have hx:x=∑ i:Fin r,yZ B i*emb i (x i):=by
  funext j;simp[yZ,emb]
 rw[hx]
 refine Subalgebra.sum_mem _ fun i _=>Subalgebra.mul_mem _
  (Algebra.subset_adjoin (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (mem_univ i))))
  ?_
 have zh:x i∈Algebra.adjoin R (S i:Set (B i)):=(hS i).symm▸trivial
 refine Algebra.adjoin_induction (fun s hs=>Algebra.subset_adjoin (Finset.mem_union_right _
   (Finset.mem_biUnion.mpr ⟨i,mem_univ i,Finset.mem_image_of_mem _ hs⟩)))
  (fun a=>by
   have:emb i (algebraMap R (B i) a)=algebraMap R (∀ j,B j) a*yZ B i:=by
    funext j;by_cases h:j=i
    · subst h;simp[emb,yZ]
    · simp[emb,yZ,h]
   rw[this]
   exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ a)
    (Algebra.subset_adjoin (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (mem_univ i)))))
  (fun u v _ _ hu hv=>by
   have:emb i (u+v)=emb i u+emb i v:=by
    funext j;by_cases h:j=i <;> [subst h;skip] <;> simp[emb, *]
   rw[this];exact Subalgebra.add_mem _ hu hv)
  (fun u v _ _ hu hv=>by
   have:emb i (u*v)=emb i u*emb i v:=by
    funext j;by_cases h:j=i <;> [subst h;skip] <;> simp[emb, *]
   rw[this];exact Subalgebra.mul_mem _ hu hv)
  zh
lemma qH (R:Type) [CommRing R] [IsNoetherianRing R] [∀ i,Algebra R (B i)]
 (hft:∀ i:Fin r,Algebra.FiniteType R (B i)) :
 IsNoetherianRing (∀ i:Fin r,B i) :=
 have _:Algebra.FiniteType R (∀ i:Fin r,B i):=wK B R hft
 Algebra.FiniteType.isNoetherianRing R (∀ i:Fin r,B i)
end FinProd
section PiSpace
open OMA.S_mo_212651
lemma uJ {T:Scheme.{0}} {r : ℕ} (O:Fin r→T.Opens) (hO:(⨆ i,O i)=⊤) :
 Sieve.ofArrows (fun i:Fin r=>(O i:Scheme.{0})) (fun i=>(O i).ι) ∈
  Scheme.fppfTopology T:=by
 refine Precoverage.generate_mem_toGrothendieck ⟨fun x => ?_, ?_⟩
 · let x' : ↥T:=x
   have hx:x'∈⨆ i,O i:=hO.symm▸trivial;obtain ⟨i,hi⟩:=(mem_iSup (s:=O) (x:=x')).mp hx
   exact ⟨(O i:Scheme.{0}),Scheme.forget.map (O i).ι,
    Presieve.map.of (ofArrows.mk i),(⟨x,hi⟩:(O i:Scheme.{0})),rfl⟩
 · rintro _ _ ⟨i⟩;exact ⟨inferInstance,inferInstance⟩
lemma zi {X:Scheme.{0}ᵒᵖ ⥤ Type}
 (hX:Presieve.IsSheaf Scheme.fppfTopology X) (Z:Scheme.{0}) [IsEmpty Z] :
 Subsingleton (X.obj (op Z)):=by
 have qdv:(⊥:Sieve Z)∈Scheme.fppfTopology Z:=by
  have heq:(⊥:Sieve Z)=Sieve.generate (⊥:Presieve Z) :=
   le_antisymm bot_le (fun _ _ ⟨_,_,_,h,_⟩=>False.elim h)
  rw[heq]
  exact Precoverage.generate_mem_toGrothendieck
   ⟨fun z=>(IsEmpty.false (z : ↥Z)).elim,fun _ _ h=>False.elim h⟩
 obtain ⟨_,_,yz⟩:=hX (⊥:Sieve Z) qdv (fun _ _ h=>False.elim h) (fun _ _ _ _ _ _ _ h=>False.elim h)
 exact ⟨fun a b=>(yz a fun _ _ h=>False.elim h).trans (yz b fun _ _ h=>False.elim h).symm⟩
lemma vg {X:Scheme.{0}ᵒᵖ ⥤ Type} (hX:Presieve.IsSheaf Scheme.fppfTopology X)
 {T:Scheme.{0}} {r : ℕ} (O:Fin r→T.Opens) (hO:(⨆ i,O i)=⊤)
 (wh:∀ {i j:Fin r},i≠j→O i⊓O j=⊥)
 (u:∀ i:Fin r,yoneda.obj (O i:Scheme.{0})⟶X) :
 ∃! g:yoneda.obj T⟶X, ∀ i:Fin r,yoneda.map (O i).ι ≫ g=u i:=by
 classical
 let R:Presieve T:=ofArrows (fun i:Fin r=>(O i:Scheme.{0})) (fun i=>(O i).ι)
 have hsh:=(Presieve.isSheafFor_iff_generate R).mpr (hX _ (uJ O hO))
 have ke:∀ {V:Scheme.{0}} {f:V⟶T} (v:V) (i j:Fin r) (a:V⟶(O i:Scheme.{0})) (b:V⟶(O j:Scheme.{0})),
  a≫(O i).ι = f→b≫(O j).ι = f→i=j:=by
  intro V f v i j a b ha hb;by_contra hij
  have zh:f.base v∈O i⊓O j :=⟨by rw[← ha];exact (a.base v).2,by rw[← hb];exact (b.base v).2⟩
  rw[wh hij] at zh;exact zh
 let fam:Presieve.FamilyOfElements X R:=fun V f hf =>
  let va:∃ (i:Fin r) (a:V⟶(O i:Scheme.{0})),a≫(O i).ι = f:=by
   obtain ⟨i⟩:=hf;exact ⟨i, 𝟙 _,id_comp _⟩
  X.map va.choose_spec.choose.op (yonedaEquiv (u va.choose))
 have y6:∀ i:Fin r,fam (O i).ι (ofArrows.mk i)=yonedaEquiv (u i) :=
  fun i=>by
   dsimp only[fam];by_cases hne:Nonempty (O i:Scheme.{0})
   · obtain ⟨v⟩:=hne
     have va:∃ (j:Fin r) (a:(O i:Scheme.{0})⟶(O j:Scheme.{0})),
      a≫(O j).ι = (O i).ι:=⟨i, 𝟙 _,id_comp _⟩
     have heq:=ke v va.choose i va.choose_spec.choose (𝟙 _) va.choose_spec.choose_spec (id_comp _)
     have:∀ (j:Fin r) (a:(O i:Scheme.{0})⟶(O j:Scheme.{0})),j=i→a≫(O j).ι = (O i).ι →
       X.map a.op (yonedaEquiv (u j))=yonedaEquiv (u i):=by
      rintro k a rfl ha
      have ha1:a = 𝟙 _:=(cancel_mono (O k).ι).mp (ha.trans (id_comp _).symm)
      rw[ha1,op_id,X.map_id];rfl
     exact this _ _ heq va.choose_spec.choose_spec
   · have _:IsEmpty (O i:Scheme.{0}):=not_nonempty_iff.mp hne
     have _:=zi hX (O i:Scheme.{0});exact elim _ _
 have hcomp:fam.Compatible:=fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ heq=>by
  by_cases hZ:Nonempty Z
  · obtain ⟨z⟩:=hZ
    obtain ⟨i₁⟩:=hf₁;obtain ⟨i₂⟩:=hf₂;rw[y6 i₁,y6 i₂];have hi:=ke z i₁ i₂ g₁ g₂ rfl heq.symm
    subst hi;rw[(cancel_mono (O i₁).ι).mp heq]
  · have _:IsEmpty Z:=not_nonempty_iff.mp hZ
    have _:=zi hX Z;exact elim _ _
 obtain ⟨x,hx,yz⟩:=hsh fam hcomp
 have hnat:∀ (g:yoneda.obj T⟶X) (i:Fin r),
  X.map (O i).ι.op (yonedaEquiv g)=yonedaEquiv (yoneda.map (O i).ι ≫ g):=fun g i=>by
  exact (congr_hom (g.naturality (O i).ι.op) (𝟙 T)).symm.trans (congrArg (g.app _) ((comp_id
    _).trans (id_comp _).symm))
 refine ⟨yonedaEquiv.symm x,fun i=>yonedaEquiv.injective (by
  rw[← hnat,apply_symm_apply,hx _ (ofArrows.mk i),y6]),
  fun g' hg'=>yonedaEquiv.injective (by
   rw[apply_symm_apply];refine yz (yonedaEquiv g') fun V f hf => ?_
   obtain ⟨i⟩:=hf;rw[y6,hnat,hg' i])⟩
noncomputable def yv {X:Scheme.{0}ᵒᵖ ⥤ Type} (hX:IsAlgebraicSpace X)
 {r : ℕ} (B:Fin r→Type) [∀ i,CommRing (B i)]
 (g:∀ i:Fin r,yoneda.obj (Spec (.of (B i)))⟶X) :
 yoneda.obj (Spec (.of (∀ j:Fin r,B j)))⟶X :=
 (vg ((isSheaf_iff_isSheaf_of_type _ _).mp hX.1) (x5 B) (zb B) (fun h=>yF B h)
  (fun i=>yoneda.map (y5 B i).hom≫g i)).choose
lemma zz {X:Scheme.{0}ᵒᵖ ⥤ Type} (hX:IsAlgebraicSpace X) {r : ℕ} (B:Fin r→Type) [∀ i,CommRing (B i)]
 (g:∀ i:Fin r,yoneda.obj (Spec (.of (B i)))⟶X) (i:Fin r) :
 yoneda.map (x5 B i).ι ≫ yv hX B g=yoneda.map (y5 B i).hom≫g i :=
 (vg ((isSheaf_iff_isSheaf_of_type _ _).mp hX.1) (x5 B) (zb B) (fun h=>yF B h)
  (fun i=>yoneda.map (y5 B i).hom≫g i)).choose_spec.1 i
lemma xX {X:Scheme.{0}ᵒᵖ ⥤ Type} (hX:IsAlgebraicSpace X) {r : ℕ} (B:Fin r→Type) [∀ i,CommRing (B i)]
 (g:∀ i:Fin r,yoneda.obj (Spec (.of (B i)))⟶X) (i:Fin r) :
 yoneda.map (yf B i)≫yv hX B g=g i:=by
 rw[← zKι B i,yoneda.map_comp,assoc,zz,
  ← assoc,← yoneda.map_comp,Iso.inv_hom_id,yoneda.map_id,id_comp]
lemma vh {X:Scheme.{0}ᵒᵖ ⥤ Type} {T W Vtot:Scheme.{0}}
 (p:Vtot⟶T) (q:Vtot⟶W) (t:yoneda.obj T⟶X) (g:yoneda.obj W⟶X)
 (zI:yoneda.map p≫t=yoneda.map q≫g)
 (huniv:∀ {S:Scheme.{0}} (a:S⟶T) (b:S⟶W),yoneda.map a≫t=yoneda.map b≫g →∃ l:S⟶Vtot,(l≫p=a∧l≫q=b) ∧
   ∀ l':S⟶Vtot,l'≫p=a∧l'≫q=b→l'=l) :
 IsPullback (yoneda.map p) (yoneda.map q) t g:=by
 have hc:∀ (s:PullbackCone t g) (S':Scheme.{0}ᵒᵖ) (y:s.pt.obj S'),
  yoneda.map (s.fst.app S' y)≫t=yoneda.map (s.snd.app S' y)≫g:=fun s S' y =>
  yonedaEquiv.injective ((congrArg (t.app S') (id_comp _)).trans
   ((congr_hom (NatTrans.congr_app s.condition S') y).trans (congrArg (g.app S') (id_comp _).symm)))
 refine ⟨⟨zI⟩,⟨PullbackCone.IsLimit.mk zI (fun s => ?_) (fun s => ?_) (fun s => ?_)
  (fun s d h1 h2 => ?_)⟩⟩
 · exact
    { app:=fun S'=>TypeCat.ofHom fun y=>(huniv _ _ (hc s S' y)).choose
      naturality:=fun {S₁ S₂} k=>by
       ext y;symm;apply (huniv _ _ (hc s S₂ (s.pt.map k y))).choose_spec.2
       have hf:=(huniv _ _ (hc s S₁ y)).choose_spec.1
       exact ⟨(assoc _ _ _).trans ((congrArg (k.unop ≫ ·) hf.1).trans
        (congr_hom (s.fst.naturality k) y).symm),
        (assoc _ _ _).trans ((congrArg (k.unop ≫ ·) hf.2).trans
         (congr_hom (s.snd.naturality k) y).symm)⟩ }
 · ext S' y;exact (huniv _ _ (hc s S' y)).choose_spec.1.1
 · ext S' y;exact (huniv _ _ (hc s S' y)).choose_spec.1.2
 · ext S' y
   exact (huniv _ _ (hc s S' y)).choose_spec.2 (d.app S' y) ⟨congr_hom (NatTrans.congr_app h1 S') y,
     congr_hom (NatTrans.congr_app h2 S') y⟩
lemma ui {X:Scheme.{0}ᵒᵖ ⥤ Type} (hX:IsAlgebraicSpace X) {r : ℕ} (B:Fin r→Type) [∀ i,CommRing (B i)]
 (g:∀ i:Fin r,yoneda.obj (Spec (.of (B i)))⟶X)
 (het:∀ i:Fin r,HasSchematicProp @Etale (g i))
 (hsurj:∀ (T:Scheme.{0}) (t:yoneda.obj T⟶X) (x:T),
  ∃ (i:Fin r) (V:Scheme.{0}) (p:V⟶T) (q:V⟶Spec (.of (B i))),
   IsPullback (yoneda.map p) (yoneda.map q) t (g i)∧x∈Set.range p.base) :
 IsSpaceEtaleCover (yv hX B g):=by
 intro T t
 choose V p qy hpb hpet using fun i=>het i T t
 let q:∀ i,V i⟶Spec (.of (B i)):=fun i=>yonedaEquiv (qy i)
 have hqy:∀ i,yoneda.map (q i)=qy i:=fun i=>yonedaEquiv.symm_apply_apply (qy i)
 have hpb:∀ i,IsPullback (yoneda.map (p i)) (yoneda.map (q i)) t (g i):=fun i=>by
  rw[hqy i];exact hpb i
 have _:∀ i,Etale (p i):=hpet;let W:=Spec (.of (∀ j:Fin r,B j));let qdq:=yv hX B g
 let Vtot:Scheme.{0} := ∐ V;let q3:Vtot⟶T:=Sigma.desc p
 let kf:Vtot⟶W:=Sigma.desc (fun i=>q i≫yf B i);let 𝒰:=AlgebraicGeometry.sigmaOpenCover V
 have qbx:Etale q3 :=
  let _:IsZariskiLocalAtSource @Etale:=HasRingHomProperty.instIsZariskiLocalAtSource (P:=@Etale)
    (Q:=RingHom.Etale)
  IsZariskiLocalAtSource.of_openCover (P:=@Etale) 𝒰 fun i=>by
   let i':Fin r:=i
   show Etale (Sigma.ι V i'≫Sigma.desc p);rw[Sigma.ι_desc];infer_instance
 have k7:Surjective q3:=⟨fun x=>by
  obtain ⟨i,V',p',q',uG,y',hy'⟩:=hsurj T t x
  let l:V'⟶V i:=yonedaEquiv ((hpb i).lift (yoneda.map p') (yoneda.map q') uG.w)
  have hlp:l≫p i=p':=yoneda.map_injective (by
   exact (yoneda.map_comp _ _).trans ((congrArg (· ≫ _) (yonedaEquiv.symm_apply_apply _)).trans
     (lift_fst _ _ _ _)))
  refine ⟨(Sigma.ι V i).base (l.base y'), ?_⟩
  change (l≫Sigma.ι V i≫q3).base y'=x;rw[Sigma.ι_desc,hlp];exact hy'⟩
 have zI:yoneda.map q3≫t=yoneda.map kf≫qdq:=by
  let S:Sieve Vtot:=Sieve.ofArrows V (fun i=>Sigma.ι V i)
  have hS:S∈Scheme.fppfTopology Vtot:=by
   refine Precoverage.generate_mem_toGrothendieck ⟨fun z => ?_, ?_⟩
   · let z' : ↥Vtot:=z
     let i := 𝒰.idx z';obtain ⟨v,hv⟩ := 𝒰.covers z'
     exact ⟨V i,Scheme.forget.map (Sigma.ι V i),Presieve.map.of (ofArrows.mk i),v,hv⟩
   · rintro _ _ ⟨i⟩
     have _:IsOpenImmersion (Sigma.ι V i):=inferInstance;exact ⟨inferInstance,inferInstance⟩
  obtain ⟨_,_,yz⟩:=((Presieve.isSheafFor_iff_generate
   (ofArrows V (fun i=>Sigma.ι V i))).mpr (((isSheaf_iff_isSheaf_of_type _ _).mp hX.1) S hS))
   (fun _ f _=>X.map f.op (yonedaEquiv (yoneda.map q3≫t)))
   (fun _ _ _ g₁ g₂ _ _ _ _ h12=>by
    rw[← map_comp_apply,← map_comp_apply,← op_comp,← op_comp,h12])
  have hnat:∀ (u:yoneda.obj Vtot⟶X) (i:Fin r),
   X.map (Sigma.ι V i).op (yonedaEquiv u)=yonedaEquiv (yoneda.map (Sigma.ι V i)≫u) :=
   fun u i=>(congr_hom (u.naturality (Sigma.ι V i).op) (𝟙 Vtot)).symm.trans (congrArg (u.app _)
     ((comp_id _).trans (id_comp _).symm))
  refine yonedaEquiv.injective ((yz _ fun _ _ _=>rfl).trans (yz _ fun _ _ hf => ?_).symm)
  obtain ⟨i⟩:=hf;dsimp only
  rw[hnat,hnat,← assoc,← assoc,← yoneda.map_comp,← yoneda.map_comp,
   Sigma.ι_desc,Sigma.ι_desc,(hpb i).w,yoneda.map_comp,assoc,xX]
 have qa1:∀ {S':Scheme.{0}} (a:S'⟶T) (b:S'⟶W),yoneda.map a≫t=yoneda.map b≫qdq →
  ∃! l:S'⟶Vtot,l≫q3=a∧l≫kf=b:=fun {S'} a b hab=>by
  let O:Fin r→S'.Opens:=fun i=>b ⁻¹ᵁ x5 B i
  have hO:(⨆ i,O i)=⊤:=top_le_iff.mp fun z _=>by
   have hz:b.base z∈⨆ i,x5 B i:=(zb B).symm▸trivial
   obtain ⟨i,hi⟩:=(mem_iSup (s:=x5 B) (x:=b.base z)).mp hz;exact (mem_iSup (s:=O) (x:=z)).mpr ⟨i,hi⟩
  have wh:∀ {i j:Fin r},i≠j→O i⊓O j=⊥:=fun {i j} hij =>
   le_bot_iff.mp fun z ⟨h1,h2⟩=>by
    have hm:b.base z∈x5 B i⊓x5 B j:=⟨h1,h2⟩;rw[yF B hij] at hm;exact hm
  let bi:∀ i,(O i:Scheme.{0})⟶Spec (.of (B i)):=fun i=>vL B b i
  have hwi:∀ i,yoneda.map ((O i).ι ≫ a)≫t=yoneda.map (bi i)≫g i:=fun i=>by
   rw[yoneda.map_comp,assoc,hab,← assoc,← yoneda.map_comp, ← yN B b i,yoneda.map_comp,assoc,xX]
  let li:∀ i,(O i:Scheme.{0})⟶V i:=fun i =>
   yonedaEquiv ((hpb i).lift (yoneda.map ((O i).ι ≫ a)) (yoneda.map (bi i)) (hwi i))
  have qcL:∀ i,li i≫p i=(O i).ι ≫ a:=fun i=>yoneda.map_injective (by
   exact (yoneda.map_comp _ _).trans ((congrArg (· ≫ _) (yonedaEquiv.symm_apply_apply _)).trans
     (lift_fst _ _ _ _)))
  have qcH:∀ i,li i≫q i=bi i:=fun i=>yoneda.map_injective (by
   exact (yoneda.map_comp _ _).trans ((congrArg (· ≫ _) (yonedaEquiv.symm_apply_apply _)).trans
     (lift_snd _ _ _ _)))
  obtain ⟨l,hl,qcr⟩:=zr O hO wh (fun i=>li i≫Sigma.ι V i)
  have hlp:l≫q3=a:=by
   obtain ⟨_,_,hu⟩:=zr O hO wh (fun i=>(O i).ι ≫ a)
   refine (hu _ fun i => ?_).trans (hu a fun _=>rfl).symm
   rw[← assoc,hl i,assoc,Sigma.ι_desc,qcL]
  have hlq:l≫kf=b:=by
   obtain ⟨_,_,hu⟩:=zr O hO wh (fun i=>(O i).ι ≫ b)
   refine (hu _ fun i => ?_).trans (hu b fun _=>rfl).symm
   rw[← assoc,hl i,assoc,Sigma.ι_desc,← assoc,qcH,yN]
  refine ⟨l,⟨hlp,hlq⟩,fun l' ⟨hlp',hlq'⟩=>qcr l' fun i => ?_⟩
  have _:IsOpenImmersion (Sigma.ι V i):=inferInstance
  have wU:Set.range ((O i).ι ≫ l').base⊆Set.range (Sigma.ι V i).base:=by
   rintro _ ⟨z,rfl⟩
   let j:Fin r := 𝒰.idx (((O i).ι ≫ l').base z);obtain ⟨vj,hvj⟩ := 𝒰.covers (((O i).ι ≫ l').base z)
   have hji:j=i:=by
    by_contra hne
    have hbj:b.base ((O i).ι.base z)∈x5 B j:=by
     rw[← hlq']
     have hqt:kf.base (((O i).ι ≫ l').base z)=(q j≫yf B j).base vj:=by
      refine (congrArg kf.base hvj).symm.trans ?_
      show (Sigma.ι V j≫Sigma.desc (fun k=>q k≫yf B k)).base vj = _;rw[Sigma.ι_desc]
     show kf.base (((O i).ι ≫ l').base z)∈(x5 B j:Set W)
     rw[hqt,← w0 B j];exact ⟨(q j).base vj,rfl⟩
    have hm:b.base z.1∈x5 B i⊓x5 B j:=⟨z.2,hbj⟩;rw[yF B (Ne.symm hne)] at hm;exact hm
   exact (fun (k:Fin r) (hk:k=i) (vk:V k) (hvk:(Sigma.ι V k).base vk = _) =>
    hk▸(⟨vk,hvk⟩:∃ v:V k,(Sigma.ι V k).base v = _)) j hji vj hvj
  let d:(O i:Scheme.{0})⟶V i:=IsOpenImmersion.lift (Sigma.ι V i) ((O i).ι ≫ l') wU
  have qal:d≫Sigma.ι V i=(O i).ι ≫ l' :=IsOpenImmersion.lift_fac (Sigma.ι V i) ((O i).ι ≫ l') wU
  have qeQ:d=li i:=yoneda.map_injective ((hpb i).hom_ext
   (by rw[← yoneda.map_comp,← yoneda.map_comp,qcL]
       congr 1
       calc d≫p i=d≫Sigma.ι V i≫q3:=by rw[Sigma.ι_desc]
         _ = ((O i).ι ≫ l')≫q3:=by rw[← assoc,qal]
         _ = (O i).ι ≫ a:=by rw[assoc,hlp'])
   (by rw[← yoneda.map_comp,← yoneda.map_comp,qcH]
       congr 1;apply (cancel_mono (yf B i)).mp;rw[yN]
       calc (d≫q i)≫yf B i=d≫Sigma.ι V i≫kf:=by
             rw[assoc,Sigma.ι_desc]
         _ = (O i).ι ≫ l'≫kf:=by rw[← assoc,qal,assoc]
         _ = (O i).ι ≫ b:=by rw[hlq']))
  rw[← qal,qeQ]
 exact ⟨Vtot,q3,yoneda.map kf,vh q3 kf t qdq zI (fun a b h=>qa1 a b h),qbx,k7⟩
lemma za {X:Scheme.{0}ᵒᵖ ⥤ Type} (L:SpaceModule X)
 (Z:SpaceOver X) [IsEmpty Z.dom]:Subsingleton (L.presheaf.obj (op Z)):=by
 have hsh:=(yT (spaceBigEtaleTopology X) L.presheaf).mp L.isSheaf
 have qdv:(⊥:Sieve Z)∈spaceBigEtaleTopology X Z:=by
  have heq:(⊥:Sieve Z)=Sieve.generate (⊥:Presieve Z) :=
   le_antisymm bot_le (fun _ _ ⟨_,_,_,h,_⟩=>False.elim h)
  rw[heq]
  exact Precoverage.generate_mem_toGrothendieck
   ⟨fun _ _ h=>False.elim h,fun z=>(IsEmpty.false z).elim⟩
 obtain ⟨_,_,yz⟩:=hsh (⊥:Sieve Z) qdv (fun _ _ h=>False.elim h) (fun _ _ _ _ _ _ _ h=>False.elim h)
 exact ⟨fun a b=>(yz a fun _ _ h=>False.elim h).trans (yz b fun _ _ h=>False.elim h).symm⟩
lemma zl {X:Scheme.{0}ᵒᵖ ⥤ Type} (L:SpaceModule X)
 (T:SpaceOver X) {r : ℕ} (O:Fin r→T.dom.Opens) (hO:(⨆ i,O i)=⊤)
 (wh:∀ {i j:Fin r},i≠j→O i⊓O j=⊥)
 (u:∀ i:Fin r,L.presheaf.obj (op (⟨(O i:Scheme.{0}),yoneda.map (O i).ι ≫ T.map⟩ : SpaceOver X))) :
 ∃! s:L.presheaf.obj (op T), ∀ i:Fin r,L.presheaf.map (Quiver.Hom.op (⟨(O i).ι,rfl⟩ :
   (⟨(O i:Scheme.{0}),yoneda.map (O i).ι ≫ T.map⟩:SpaceOver X)⟶T)) s=u i:=by
 classical
 let Uov:Fin r→SpaceOver X:=fun i=>⟨(O i:Scheme.{0}),yoneda.map (O i).ι ≫ T.map⟩
 let ιov:∀ i:Fin r,Uov i⟶T:=fun i=>⟨(O i).ι,rfl⟩;let R:Presieve T:=ofArrows Uov ιov
 have hR:Sieve.generate R∈spaceBigEtaleTopology X T :=Precoverage.generate_mem_toGrothendieck
   ⟨by rintro _ _ ⟨i⟩;change Etale (O i).ι;infer_instance,
    fun x=>by
     obtain ⟨i,hi⟩:=(mem_iSup (s:=O) (x:=x)).mp (hO.symm▸trivial)
     exact ⟨Uov i, ιov i,ofArrows.mk i,⟨x,hi⟩,rfl⟩⟩
 have hsh:=(Presieve.isSheafFor_iff_generate R).mpr
  (((yT (spaceBigEtaleTopology X) L.presheaf).mp L.isSheaf) _ hR)
 have ke:∀ {V:SpaceOver X} {f:V⟶T} (v:V.dom) (i j:Fin r)
  (a:V⟶Uov i) (b:V⟶Uov j),a ≫ ιov i=f→b ≫ ιov j=f→i=j :=
  by
   intro V f v i j a b ha hb;by_contra hij
   have zh:f.1.base v∈O i⊓O j :=⟨by rw[← congrArg Subtype.val ha];exact (a.1.base v).2,
     by rw[← congrArg Subtype.val hb];exact (b.1.base v).2⟩
   rw[wh hij] at zh;exact zh
 let fam:Presieve.FamilyOfElements (L.presheaf ⋙ forget AddCommGrpCat.{0}) R:=fun V f hf =>
  let va:∃ (i:Fin r) (a:V⟶Uov i),a ≫ ιov i=f:=by
   obtain ⟨i⟩:=hf;exact ⟨i, 𝟙 _,id_comp _⟩
  L.presheaf.map va.choose_spec.choose.op (u va.choose)
 have y6:∀ i:Fin r,fam (ιov i) (ofArrows.mk i)=u i:=fun i=>by
  dsimp only[fam];by_cases hne:Nonempty (O i:Scheme.{0})
  · obtain ⟨v⟩:=hne
    have va:∃ (j:Fin r) (a:Uov i⟶Uov j),a ≫ ιov j = ιov i :=⟨i, 𝟙 _,id_comp _⟩
    have heq:=ke v va.choose i va.choose_spec.choose (𝟙 _) va.choose_spec.choose_spec (id_comp _)
    have:∀ (j:Fin r) (a:Uov i⟶Uov j),j=i→a ≫ ιov j = ιov i →
     L.presheaf.map a.op (u j)=u i:=by
     rintro k a rfl ha
     have ha1:a = 𝟙 _:=Subtype.ext ((cancel_mono (O k).ι).mp
      ((congrArg Subtype.val ha).trans (id_comp _).symm))
     rw[ha1,op_id,L.presheaf.map_id];rfl
    exact this _ _ heq va.choose_spec.choose_spec
  · have _:IsEmpty (Uov i).dom:=not_nonempty_iff.mp hne
    exact @elim _ (za L (Uov i)) _ _
 have hcomp:fam.Compatible:=fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ heq=>by
  by_cases hZ:Nonempty Z.dom
  · obtain ⟨z⟩:=hZ
    obtain ⟨i₁⟩:=hf₁;obtain ⟨i₂⟩:=hf₂;rw[y6 i₁,y6 i₂];have hi:=ke z i₁ i₂ g₁ g₂ rfl heq.symm
    subst hi;have qdp:g₁ = g₂:=Subtype.ext ((cancel_mono (O i₁).ι).mp (congrArg Subtype.val heq))
    rw[qdp]
  · have _:IsEmpty Z.dom:=not_nonempty_iff.mp hZ
    exact @elim _ (za L Z) _ _
 obtain ⟨s,hs,yz⟩:=hsh fam hcomp
 exact ⟨s,fun i=>(hs (ιov i) (ofArrows.mk i)).trans (y6 i),
  fun s' hs'=>yz s' fun V f hf=>by obtain ⟨i⟩:=hf;rw[y6];exact hs' i⟩
noncomputable def zB {X:Scheme.{0}ᵒᵖ ⥤ Type} (hX:IsAlgebraicSpace X)
 (L:SpaceModule X) {r : ℕ} (B:Fin r→Type) [∀ i,CommRing (B i)]
 (g:∀ i:Fin r,yoneda.obj (Spec (.of (B i)))⟶X)
 (e:∀ i:Fin r,xv L ⟨Spec (.of (B i)),g i⟩) :
 L.presheaf.obj (op (⟨Spec (.of (∀ j:Fin r,B j)),yv hX B g⟩:SpaceOver X)) :=
 let T:SpaceOver X:=⟨Spec (.of (∀ j:Fin r,B j)),yv hX B g⟩
 let Upi:Fin r→SpaceOver X:=fun j =>
  ⟨(x5 B j:Scheme.{0}),yoneda.map (x5 B j).ι ≫ T.map⟩
 (zl L T (x5 B) (zb B) (fun h=>yF B h) fun j=>L.presheaf.map (Quiver.Hom.op (⟨(y5 B j).hom,
   (zz hX B g j).symm⟩:Upi j⟶⟨Spec (.of (B j)),g j⟩)) (e j).1).choose
lemma wo {X:Scheme.{0}ᵒᵖ ⥤ Type} (hX:IsAlgebraicSpace X)
 (L:SpaceModule X) {r : ℕ} (B:Fin r→Type) [∀ i,CommRing (B i)]
 (g:∀ i:Fin r,yoneda.obj (Spec (.of (B i)))⟶X)
 (e:∀ i:Fin r,xv L ⟨Spec (.of (B i)),g i⟩) (i:Fin r) :
 let T:SpaceOver X:=⟨Spec (.of (∀ j:Fin r,B j)),yv hX B g⟩
 let Upi:SpaceOver X:=⟨(x5 B i:Scheme.{0}),yoneda.map (x5 B i).ι ≫ T.map⟩
 L.presheaf.map (Quiver.Hom.op (⟨(x5 B i).ι,rfl⟩:Upi⟶T)) (zB hX L B g e) =
 L.presheaf.map (Quiver.Hom.op (⟨(y5 B i).hom,
  (zz hX B g i).symm⟩:Upi⟶⟨Spec (.of (B i)),g i⟩)) (e i).1 :=
 by
  let T:SpaceOver X:=⟨Spec (.of (∀ j:Fin r,B j)),yv hX B g⟩
  let Upi:Fin r→SpaceOver X:=fun j =>
   ⟨(x5 B j:Scheme.{0}),yoneda.map (x5 B j).ι ≫ T.map⟩
  exact (zl L T (x5 B) (zb B) (fun h=>yF B h) fun j =>L.presheaf.map (Quiver.Hom.op (⟨(y5 B j).hom,
     (zz hX B g j).symm⟩:Upi j⟶⟨Spec (.of (B j)),g j⟩))
     (e j).1).choose_spec.1 i
lemma uN {X:Scheme.{0}ᵒᵖ ⥤ Type} (hX:IsAlgebraicSpace X)
 (L:SpaceModule X) {r : ℕ} (B:Fin r→Type) [∀ i,CommRing (B i)]
 (g:∀ i:Fin r,yoneda.obj (Spec (.of (B i)))⟶X)
 (e:∀ i:Fin r,xv L ⟨Spec (.of (B i)),g i⟩) (i:Fin r) :
 L.presheaf.map (Quiver.Hom.op (⟨yf B i,xX hX B g i⟩ : (⟨Spec (.of (B i)),g i⟩:SpaceOver X) ⟶
   ⟨Spec (.of (∀ j:Fin r,B j)),yv hX B g⟩))
  (zB hX L B g e)=(e i).1:=by
 let T:SpaceOver X:=⟨Spec (.of (∀ j:Fin r,B j)),yv hX B g⟩
 let Upi:SpaceOver X:=⟨(x5 B i:Scheme.{0}),yoneda.map (x5 B i).ι ≫ T.map⟩
 let k₁:(⟨Spec (.of (B i)),g i⟩:SpaceOver X)⟶Upi :=
  ⟨(y5 B i).inv,by
   dsimp only[Upi,T];rw[← assoc,← yoneda.map_comp,zKι,xX]⟩
 let k₂:Upi⟶⟨Spec (.of (B i)),g i⟩ :=
  ⟨(y5 B i).hom,(zz hX B g i).symm⟩
 have hcomp:(⟨yf B i,xX hX B g i⟩ : (⟨Spec (.of (B i)),g i⟩:SpaceOver X)⟶T) =
  k₁ ≫ (⟨(x5 B i).ι,rfl⟩:Upi⟶T) :=
  Subtype.ext (show yf B i=(y5 B i).inv≫(x5 B i).ι from (zKι B i).symm)
 rw[hcomp,op_comp,map_comp_apply,wo hX L B g e i, ← map_comp_apply,← op_comp]
 have hid:k₁ ≫ k₂ = 𝟙 _:=Subtype.ext (Iso.inv_hom_id _);rw[hid,op_id,L.presheaf.map_id];rfl
noncomputable def vt {X:Scheme.{0}ᵒᵖ ⥤ Type} (hX:IsAlgebraicSpace X)
 (L:SpaceModule X) {r : ℕ} (B:Fin r→Type) [∀ i,CommRing (B i)]
 (g:∀ i:Fin r,yoneda.obj (Spec (.of (B i)))⟶X)
 (e:∀ i:Fin r,xv L ⟨Spec (.of (B i)),g i⟩) :
 xv L ⟨Spec (.of (∀ j:Fin r,B j)),yv hX B g⟩ :=
 ⟨zB hX L B g e,fun V k=>by
  let O:Fin r→V.dom.Opens:=fun i=>k.1 ⁻¹ᵁ x5 B i
  have hO:(⨆ i,O i)=⊤:=top_le_iff.mp fun z _=>by
   obtain ⟨i,hi⟩:=(mem_iSup (s:=x5 B) (x:=k.1.base z)).mp ((zb B).symm▸trivial)
   exact (mem_iSup (s:=O) (x:=z)).mpr ⟨i,hi⟩
  have wh:∀ {i j:Fin r},i≠j→O i⊓O j=⊥:=fun {i j} hij =>
   le_bot_iff.mp fun z ⟨h1,h2⟩=>by
    have hm:k.1.base z∈x5 B i⊓x5 B j:=⟨h1,h2⟩;rw[yF B hij] at hm;exact hm
  let Vov:Fin r→SpaceOver X:=fun i=>⟨(O i:Scheme.{0}),yoneda.map (O i).ι ≫ V.map⟩
  let ιV:∀ i,Vov i⟶V:=fun i=>⟨(O i).ι,rfl⟩
  let fi:∀ i,Vov i⟶⟨Spec (.of (B i)),g i⟩:=fun i =>
   ⟨vL B k.1 i,by
    dsimp only[Vov];rw[← xX hX B g i,← assoc,← yoneda.map_comp,yN,yoneda.map_comp,assoc,k.2]⟩
  have qbn:∀ i,L.presheaf.map (ιV i).op (L.presheaf.map k.op (zB hX L B g e)) =
   L.presheaf.map (fi i).op (e i).1:=fun i=>by
   rw[← uN hX L B g e i,← map_comp_apply, ← map_comp_apply,← op_comp,← op_comp]
   exact congrArg (fun m=>L.presheaf.map m (zB hX L B g e))
    (congrArg Quiver.Hom.op (Subtype.ext (yN B k.1 i).symm))
  have qi:∀ (rf:∀ i:Fin r, Γ((O i:Scheme.{0}), ⊤)),
   ∃! a : Γ(V.dom, ⊤), ∀ i:Fin r,(O i).ι.appTop.hom a=rf i:=fun rf=>by
   classical
   let R0:Presieve V.dom:=ofArrows (fun i=>(O i:Scheme.{0})) (fun i=>(O i).ι)
   have ke:∀ {Z:Scheme.{0}} (z:Z) (i j:Fin r) (a:Z⟶(O i:Scheme.{0})) (b:Z⟶(O j:Scheme.{0})),
    a≫(O i).ι = b≫(O j).ι → i=j:=fun z i j a b hab=>by
    by_contra hij
    have hm:(a≫(O i).ι).base z∈O i⊓O j :=⟨(a.base z).2,by rw[hab];exact (b.base z).2⟩
    rw[wh hij] at hm;exact hm
   let sf:∀ ⦃W':Scheme.{0}⦄ (l:W'⟶V.dom),R0 l → Γ(W', ⊤):=fun W' l hl =>
    let hs:∃ (i:Fin r) (a:W'⟶(O i:Scheme.{0})),a≫(O i).ι = l:=by
     obtain ⟨i⟩:=hl;exact ⟨i, 𝟙 _,id_comp _⟩
    hs.choose_spec.choose.appTop.hom (rf hs.choose)
   have w8:∀ i:Fin r,sf (O i).ι (ofArrows.mk i)=rf i:=fun i=>by
    dsimp only[sf];by_cases hne:Nonempty (O i:Scheme.{0})
    · obtain ⟨z⟩:=hne
      have hs:∃ (j:Fin r) (a:(O i:Scheme.{0})⟶(O j:Scheme.{0})),
       a≫(O j).ι = (O i).ι:=⟨i, 𝟙 _,id_comp _⟩
      have heq:=ke z hs.choose i hs.choose_spec.choose (𝟙 _)
       (hs.choose_spec.choose_spec.trans (id_comp _).symm)
      have:∀ (j:Fin r) (a:(O i:Scheme.{0})⟶(O j:Scheme.{0})),
       j=i→a≫(O j).ι = (O i).ι → a.appTop.hom (rf j)=rf i:=by
       rintro j a rfl ha
       rw[(cancel_mono (O j).ι).mp (ha.trans (id_comp _).symm),id_appTop];rfl
      exact this _ _ heq hs.choose_spec.choose_spec
    · have _:IsEmpty (O i:Scheme.{0}):=not_nonempty_iff.mp hne
      exact elim _ _
   obtain ⟨a,ha,yz⟩:=vP R0 (by rintro _ _ ⟨i⟩;infer_instance)
    (fun x=>by
     obtain ⟨i,hi⟩:=(mem_iSup (s:=O) (x:=x)).mp (hO.symm▸trivial)
     exact ⟨(O i:Scheme.{0}),(O i).ι,ofArrows.mk i,⟨x,hi⟩,rfl⟩)
    sf
    (fun _ _ Z _ _ h₁ h₂ hl₁ hl₂ heq=>by
     by_cases hZ:Nonempty Z
     · obtain ⟨z⟩:=hZ;obtain ⟨i₁⟩:=hl₁;obtain ⟨i₂⟩:=hl₂;rw[w8 i₁,w8 i₂]
       have hi:=ke z i₁ i₂ h₁ h₂ heq;subst hi;rw[(cancel_mono (O i₁).ι).mp heq]
     · have _:IsEmpty Z:=not_nonempty_iff.mp hZ
       exact elim _ _)
   exact ⟨a,fun i=>(ha _ (ofArrows.mk i)).trans (w8 i),
    fun a' ha'=>yz a' fun _ _ hl=>by obtain ⟨i⟩:=hl;rw[w8];exact ha' i⟩
  refine ⟨fun a₁ a₂ h12 => ?_,fun s => ?_⟩
  · refine ((qi fun i=>(O i).ι.appTop.hom a₁).choose_spec.2 a₁ (fun _=>rfl)).trans
     ((qi fun i=>(O i).ι.appTop.hom a₁).choose_spec.2 a₂ fun i => ?_).symm
    refine ((e i).2 (Vov i) (fi i)).1 ?_
    have hc:=congrArg (L.presheaf.map (ιV i).op) h12
    rw[L.map_smul,L.map_smul,qbn i] at hc;exact hc.symm
  · choose rf hrf using fun i=>((e i).2 (Vov i) (fi i)).2 (L.presheaf.map (ιV i).op s)
    obtain ⟨a,ha,_⟩:=qi rf;refine ⟨a, ?_⟩
    obtain ⟨_,_,yz⟩:=zl L V O hO wh (fun i=>L.presheaf.map (ιV i).op s)
    refine (yz _ fun i => ?_).trans (yz s fun _=>rfl).symm
    rw[L.map_smul,qbn i];change L.smul (Vov i) ((O i).ι.appTop.hom a) _ = _;rw[ha i];exact hrf i⟩
lemma zS {X:Scheme.{0}ᵒᵖ ⥤ Type} (hX:IsAlgebraicSpace X)
 (L:SpaceModule X) {r : ℕ} (B:Fin r→Type) [∀ i,CommRing (B i)]
 (g:∀ i:Fin r,yoneda.obj (Spec (.of (B i)))⟶X)
 (e:∀ i:Fin r,xv L ⟨Spec (.of (B i)),g i⟩) (i:Fin r) :
 xk (⟨yf B i,xX hX B g i⟩ : (⟨Spec (.of (B i)),g i⟩:SpaceOver X) ⟶
   ⟨Spec (.of (∀ j:Fin r,B j)),yv hX B g⟩)
  (vt hX L B g e)=e i :=
 Subtype.ext (uN hX L B g e i)
end PiSpace
end A7
open A7
open AlgebraicGeometry CategoryTheory Limits Opposite BigOperators
namespace A8
section Converse
open CategoryTheory AlgebraicGeometry
lemma zt (Ω:Type) [CommRing Ω] (p q:Fin 4) (n : ℕ) (x:xH Ω 0) (hx:x∈xa Ω 0 (n • 2)) :
 let gp:=xf Ω 0 p (xd Ω 0 q);let Ag:=Away gp
 have uz:IsUnit (((algebraMap (MvPolynomial (Fin 2) Ω) Ag).comp
  (xf Ω 0 p)) (xd Ω 0 p*xd Ω 0 q)):=by
  show IsUnit (algebraMap (MvPolynomial (Fin 2) Ω) Ag (xf Ω 0 p (xd Ω 0 p*xd Ω 0 q)))
  rw[map_mul,xW,one_mul];exact algebraMap_isUnit gp
 (IsLocalization.Away.lift
  (S:=Away (xd Ω 0 p*xd Ω 0 q))
  (xd Ω 0 p*xd Ω 0 q) uz)
  (HomogeneousLocalization.Away.mk (xa Ω 0) (xx Ω 0 p q) n x hx).val =
 algebraMap (MvPolynomial (Fin 2) Ω) Ag (xf Ω 0 p x) *
  (invSelf gp)^n:=by
 intro gp Ag uz
 set v:=(HomogeneousLocalization.Away.mk (xa Ω 0) (xx Ω 0 p q) n x hx).val
 have hv:v*algebraMap _ _ ((xd Ω 0 p*xd Ω 0 q)^n) =
  algebraMap _ _ x:=by
  dsimp only[v];rw[HomogeneousLocalization.Away.val_mk,mk_eq_mk',mk'_spec]
 have hL:=congrArg (IsLocalization.Away.lift (xd Ω 0 p*xd Ω 0 q) uz) hv
 rw[map_mul,lift_eq,lift_eq] at hL
 have h1:((algebraMap (MvPolynomial (Fin 2) Ω) Ag).comp (xf Ω 0 p)) ((xd Ω 0 p*xd Ω 0 q)^n) *
  (invSelf gp)^n=1:=by
  show algebraMap (MvPolynomial (Fin 2) Ω) Ag (xf Ω 0 p _) * _ = 1
  rw[map_pow,map_mul,xW,one_mul,map_pow,← mul_pow,mul_invSelf,one_pow]
 have hL2:=congrArg (· * (invSelf gp)^n) hL;rw[mul_assoc,h1,mul_one] at hL2;exact hL2
lemma vQ (Ω:Type) [Field Ω] (m : ℕ) (f₀ f₂ gp:MvPolynomial (Fin 2) Ω)
 (h:eval₂Hom (algebraMap Ω (Away gp)) ![invSelf gp,
   -(algebraMap (MvPolynomial (Fin 2) Ω) (Away gp) (MvPolynomial.X 0)^2 *
    algebraMap (MvPolynomial (Fin 2) Ω) (Away gp) (MvPolynomial.X 1))] f₂ =
  algebraMap (MvPolynomial (Fin 2) Ω) (Away gp) gp^(3*m) *
   algebraMap (MvPolynomial (Fin 2) Ω) (Away gp) f₀) :
 eval₂Hom (algebraMap Ω (Away gp))
  (fun k:Fin 2=>match k with
   | 0=>algebraMap (MvPolynomial (Fin 2) Ω) (Away gp) 1 *
      invSelf gp
   | 1=>algebraMap (MvPolynomial (Fin 2) Ω) (Away gp)
      (gp*(-(MvPolynomial.X 0^2*MvPolynomial.X 1))) *
      invSelf gp) f₂ =
  (algebraMap (MvPolynomial (Fin 2) Ω) (Away gp) (gp^6) * (invSelf gp)^3)^m *
   algebraMap (MvPolynomial (Fin 2) Ω) (Away gp) f₀:=by
 refine Eq.trans ?_ (h.trans ?_)
 · congr 2;funext k;fin_cases k
   · simp
   · simp only[Fin.mk_one,Fin.isValue,Matrix.cons_val_one,map_mul,map_neg,map_pow]
     have qdE:∀ u v w:Away gp,u*w=1→u*v*w=v:=fun u v w h=>by
      calc u*v*w=(u*w)*v:=by ring
        _ = v:=by rw[h,one_mul]
     exact qdE _ _ _ (mul_invSelf gp)
 · rw[pow_mul];refine congrArg (· * _) (congrArg (· ^ m) ?_);rw[map_pow]
   calc algebraMap (MvPolynomial (Fin 2) Ω) (Away gp) gp^3
       = algebraMap (MvPolynomial (Fin 2) Ω) (Away gp) gp^3 *
           (algebraMap (MvPolynomial (Fin 2) Ω) (Away gp) gp *
             invSelf gp)^3:=by
         rw[mul_invSelf,one_pow,mul_one]
     _ = _:=by ring
lemma vO (Ω:Type) [Field Ω] (m : ℕ) (gp fa fb:MvPolynomial (Fin 2) Ω)
 (h:eval₂Hom (algebraMap Ω (Away gp))
  ![algebraMap (MvPolynomial (Fin 2) Ω) (Away gp) (MvPolynomial.X 0),invSelf gp] fb =
  (invSelf gp)^(2*m) * algebraMap (MvPolynomial (Fin 2) Ω) (Away gp) fa) :
 eval₂Hom (algebraMap Ω (Away gp))
  (fun k:Fin 2=>match k with
   | 0=>algebraMap (MvPolynomial (Fin 2) Ω) (Away gp)
      (MvPolynomial.X 0*gp)*invSelf gp
   | 1=>algebraMap (MvPolynomial (Fin 2) Ω) (Away gp) 1 *
      invSelf gp) fb =
  (algebraMap (MvPolynomial (Fin 2) Ω) (Away gp) gp * (invSelf gp)^3)^m *
   algebraMap (MvPolynomial (Fin 2) Ω) (Away gp) fa:=by
 refine Eq.trans ?_ (h.trans ?_)
 · congr 2;funext k;fin_cases k
   · simp only[Fin.zero_eta,Fin.isValue,Matrix.cons_val_zero,map_mul,mul_assoc,mul_invSelf,mul_one]
   · simp
 · rw[pow_mul];refine congrArg (· * _) (congrArg (· ^ m) ?_)
   calc invSelf gp^2
       = (algebraMap (MvPolynomial (Fin 2) Ω) (Away gp) gp *
           invSelf gp)*invSelf gp^2:=by
         rw[mul_invSelf,one_mul]
     _ = _:=by ring
lemma vf (Ω:Type) [Field Ω] (p q:Fin 4) : IsUnit (((algebraMap (MvPolynomial (Fin 2) Ω)
  (Away (xf Ω 0 p (xd Ω 0 q)))).comp
  (xf Ω 0 p)) (xd Ω 0 p*xd Ω 0 q)):=by
 dsimp only[RingHom.comp_apply];rw[map_mul,xW,one_mul];exact algebraMap_isUnit _
noncomputable def kI (Ω:Type) [Field Ω] (p q:Fin 4) : HomogeneousLocalization (xa Ω 0)
  (powers (xd Ω 0 p*xd Ω 0 q)) →+*
  Away (xf Ω 0 p (xd Ω 0 q)) :=
 (IsLocalization.Away.lift (S:=Away (xd Ω 0 p*xd Ω 0 q)) (xd Ω 0 p*xd Ω 0 q) (vf Ω p q)).comp
  (yj Ω 0 (powers (xd Ω 0 p*xd Ω 0 q)))
def ws (q:Fin 4) (k:Fin 2):xO :=
 match q,k with
 | 0,0=>(1,1) | 0,1=>(0,2)
 | 1,0=>(1,2) | 1,1=>(0,1)
 | 2,0=>(0,1) | 2,1=>(1,0)
 | 3,0=>(0,0) | 3,1=>(1,1)
lemma qp (Ω:Type) [Field Ω] (x:xH Ω 0) (dx : ℕ) (hx:x∈xa Ω 0 dx) (hdx:0 < dx) :
 IsIso (awayToSection (xa Ω 0) x):=by
 let gr:=xa Ω 0
 have h1:IsIso (basicOpenToSpec gr x):=by
  rw[← basicOpenIsoSpec_hom gr x hx hdx];infer_instance
 have _:IsAffine (basicOpen gr x):=Proj.isAffineOpen_basicOpen gr x hx hdx
 have _:IsIso (basicOpen gr x).toSpecΓ:=by unfold Scheme.Opens.toSpecΓ;infer_instance
 have wG:IsIso (Spec.map (awayToSection gr x)) :=
  @IsIso.of_isIso_comp_left _ _ _ _ _ (basicOpen gr x).toSpecΓ _ _ h1
 have _:IsIso (Scheme.Spec.map (awayToSection gr x).op):=wG
 have _:IsIso (awayToSection gr x).op :=isIso_of_fully_faithful Scheme.Spec (awayToSection gr x).op
 exact isIso_of_op _
lemma wH (Ω:Type) [Field Ω] (p q:Fin 4) :
 Injective (kI Ω p q):=by
 let gr:=xa Ω 0;let z:=xd Ω 0;let gp:=xf Ω 0 p (z q);let Ag:=Away gp;rw[injective_iff_map_eq_zero]
 intro w hw;obtain ⟨⟨deg,num,den,⟨n,hn⟩⟩,rfl⟩:=Quotient.exists_rep w
 have wz:(algebraMap (xH Ω 0) (Away (z p*z q)) den.1) *
  (HomogeneousLocalization.mk ⟨deg,num,den,⟨n,hn⟩⟩ :
   HomogeneousLocalization.Away gr (z p*z q)).val =
  algebraMap (xH Ω 0) (Away (z p*z q)) num.1:=by
  let qdW:powers (z p*z q):=⟨den.1,⟨n,hn⟩⟩
  have hv:(HomogeneousLocalization.mk ⟨deg,num,den,⟨n,hn⟩⟩ :
   HomogeneousLocalization.Away gr (z p*z q)).val =
   IsLocalization.mk' (Away (z p*z q)) num.1 qdW:=by
   change Localization.mk num.1 qdW = _;rw[mk_eq_mk']
  rw[hv];exact mk'_spec' (Away (z p*z q)) num.1 qdW
 have h0:=congrArg (IsLocalization.Away.lift (S:=Away (z p*z q)) (z p*z q) (vf Ω p q)) wz
 have hw':IsLocalization.Away.lift (S:=Away (z p*z q)) (z p*z q) (vf Ω p q)
  (HomogeneousLocalization.mk ⟨deg,num,den,⟨n,hn⟩⟩ :
   HomogeneousLocalization.Away gr (z p*z q)).val=0:=hw
 rw[map_mul,hw',mul_zero,lift_eq] at h0
 obtain ⟨⟨_,k,rfl⟩,hk⟩:=(map_eq_zero_iff (powers gp) Ag _).mp h0.symm
 have hdk:xf Ω 0 p (z q^k*num.1)=0:=by rw[map_mul,map_pow];exact hk
 let u:HomogeneousLocalization.Away gr (z p) :=
  HomogeneousLocalization.mk ⟨k+deg,⟨z q^k*num.1,SetLike.GradedMul.mul_mem
    (by simpa using pow_mem_graded k (xF Ω 0 q)) num.2⟩,
    ⟨z p^(k+deg),
     by simpa using pow_mem_graded (k+deg) (xF Ω 0 p)⟩,
    ⟨k+deg,rfl⟩⟩
 have hcu:yk Ω 0 p u=0 :=(yx Ω 0 p (k+deg) (z q^k*num.1) rfl).trans hdk
 have hu0:u=0:=by
  have:=DFunLike.congr_fun (zy Ω 0 p) u
  change xm Ω 0 p (yk Ω 0 p u)=u at this;rw[hcu,map_zero] at this;exact this.symm
 have qeW:(Localization.mk (z q^k*num.1) ⟨z p^(k+deg),pow_mem (Submonoid.mem_powers _) _⟩ :
  Away (z p))=Localization.mk 0 1 :=
  (congrArg HomogeneousLocalization.val hu0).trans (val_zero.trans (Localization.mk_zero 1).symm)
 rw[mk_eq_mk_iff,r_iff_exists] at qeW;obtain ⟨⟨_,l,rfl⟩,hl⟩:=qeW
 have hann:(z p*z q)^(l+k)*num.1=0:=by
  have h1:z p^l*(z q^k*num.1)=0:=by
   simpa only[mul_zero,mul_one,OneMemClass.coe_one,one_mul] using hl
  calc (z p*z q)^(l+k)*num.1
      = z p^k*z q^l*(z p^l*(z q^k*num.1)):=by ring
    _ = 0:=by rw[h1,mul_zero]
 apply (ext_iff_val _ _).mpr;rw[val_zero,val_mk]
 rw[← Localization.mk_zero 1,mk_eq_mk_iff,r_iff_exists]
 exact ⟨⟨(z p*z q)^(l+k),l+k,rfl⟩,
  by simp only[OneMemClass.coe_one,mul_zero,one_mul];exact hann⟩
lemma vV (Ω:Type) [Field Ω] (m : ℕ) (f:Fin 4→MvPolynomial (Fin 2) Ω) (p q:Fin 4) :
 eval₂Hom (algebraMap Ω (Away (xf Ω 0 p (xd Ω 0 q)))) (fun k:Fin 2 =>
   kI Ω p q (HomogeneousLocalization.Away.mk (xa Ω 0) (xx Ω 0 p q) 1
    (xo Ω 0 (ws q k).1 (ws q k).2*xd Ω 0 p)
    (SetLike.GradedMul.mul_mem (xN Ω 0 _ _) (xF Ω 0 p)))) (f q) =
  (kI Ω p q (qM Ω 0 p q))^m*algebraMap (MvPolynomial (Fin 2) Ω) _ (f p) →
 (xg Ω 0).presheaf.map (homOfLE inf_le_right).op ((awayToSection (xa Ω 0) (xd Ω 0 q)).hom
   (xm Ω 0 q (f q))) =
 (yo Ω 0 p q)^m * (xg Ω 0).presheaf.map (homOfLE inf_le_left).op
   ((awayToSection (xa Ω 0) (xd Ω 0 p)).hom
    (xm Ω 0 p (f p))):=by
 let X:=xg Ω 0;let gr:=xa Ω 0;let z:Fin 4→xH Ω 0:=xd Ω 0;let U:Fin 4→X.Opens:=xe Ω 0
 let s:∀ k:Fin 4, Γ(X,U k):=fun k =>
  (awayToSection gr (z k)).hom (xm Ω 0 k (f k))
 let qL:=qp Ω
 have kU:∀ (p q:Fin 4),
  let gp:=xf Ω 0 p (z q);let Ag:=Away gp
  let qA:xH Ω 0 →+* Ag :=
   (algebraMap (MvPolynomial (Fin 2) Ω) Ag).comp (xf Ω 0 p)
  have uz:IsUnit (qA (z p*z q)):=by
   show IsUnit (algebraMap (MvPolynomial (Fin 2) Ω) Ag (xf Ω 0 p (z p*z q)))
   rw[map_mul,xW,one_mul];exact algebraMap_isUnit gp
  let lft:=(IsLocalization.Away.lift (S:=Away (z p*z q))
   (z p*z q) uz).comp (yj Ω 0 _)
  eval₂Hom (algebraMap Ω Ag) (fun k=>lft (HomogeneousLocalization.Away.mk gr (xx Ω 0 p q) 1
    (xo Ω 0 (match q,k with
     | 0,0=>((1,1):xO) | 0,1=>(0,2)
     | 1,0=>(1,2) | 1,1=>(0,1)
     | 2,0=>(0,1) | 2,1=>(1,0)
     | 3,0=>(0,0) | 3,1=>(1,1)).1
     (match q,k with
      | 0,0=>((1,1):xO) | 0,1=>(0,2)
      | 1,0=>(1,2) | 1,1=>(0,1)
      | 2,0=>(0,1) | 2,1=>(1,0)
      | 3,0=>(0,0) | 3,1=>(1,1)).2*z p)
    (SetLike.GradedMul.mul_mem (xN Ω 0 _ _) (xF Ω 0 p)))) (f q) =
  (lft (qM Ω 0 p q))^m*algebraMap (MvPolynomial (Fin 2) Ω) Ag (f p) →
  X.presheaf.map (homOfLE inf_le_right).op (s q) =
   (yo Ω 0 p q)^m*X.presheaf.map (homOfLE inf_le_left).op (s p):=by
  intro p q gp Ag qA uz lft heq_poly
  have _:IsIso (awayToSection gr (z p*z q)) :=qL (z p*z q) 2 (xx Ω 0 p q) (by omega)
  let emb:CommRingCat.of (HomogeneousLocalization.Away gr (z p*z q)) ⟶
   Γ(X,U p⊓U q) :=
   awayToSection gr (z p*z q)≫X.presheaf.map (eqToHom (ye Ω 0 p q)).op
  have _:IsIso emb:=inferInstance
  let y8 : Γ(X,U p⊓U q) →+* HomogeneousLocalization.Away gr (z p*z q):=(inv emb).hom
  have qaW:Injective y8:=fun u v huv=>by
   have:=congrArg emb.hom huv
   change (inv emb≫emb).hom u=(inv emb≫emb).hom v at this;rwa[IsIso.inv_hom_id] at this
  have u3:∀ w,y8 (X.presheaf.map (eqToHom (ye Ω 0 p q)).op
   ((awayToSection gr (z p*z q)).hom w))=w:=fun w=>by
   change (emb≫inv emb).hom w=w;rw[IsIso.hom_inv_id];rfl
  apply qaW;apply wH Ω p q
  have hleft:∀ u:HomogeneousLocalization.Away gr (z p),
   lft (y8 (X.presheaf.map (homOfLE inf_le_left).op ((awayToSection gr (z p)).hom u))) =
   algebraMap (MvPolynomial (Fin 2) Ω) Ag (yk Ω 0 p u):=fun u=>by
   obtain ⟨⟨deg,num,den,⟨n,hn⟩⟩,rfl⟩:=HomogeneousLocalization.mk_surjective u;change _ at hn
   let u':HomogeneousLocalization.Away gr (z p*z q) :=
    HomogeneousLocalization.mk ⟨deg+n,⟨num.1*z q^n,SetLike.GradedMul.mul_mem num.2
      (by simpa using pow_mem_graded n (xF Ω 0 q))⟩,
      ⟨den.1*z q^n,SetLike.GradedMul.mul_mem den.2 (by simpa using pow_mem_graded n (xF Ω 0 q))⟩,
      ⟨n,by dsimp only at hn ⊢;rw[mul_pow,hn]⟩⟩
   have qej:X.presheaf.map (homOfLE inf_le_left).op ((awayToSection gr (z p)).hom
     (HomogeneousLocalization.mk ⟨deg,num,den,⟨n,hn⟩⟩)) =
    X.presheaf.map (eqToHom (ye Ω 0 p q)).op
     ((awayToSection gr (z p*z q)).hom u'):=by
    apply Subtype.ext;funext x;rw[ext_iff_val]
    change Localization.mk num.1 ⟨den.1,_⟩ = Localization.mk (num.1*z q^n) ⟨den.1*z q^n,_⟩
    rw[mk_eq_mk_iff,r_iff_exists];exact ⟨1,by simp only[OneMemClass.coe_one];ring⟩
   refine (congrArg (fun w=>lft (y8 w)) qej).trans ?_
   rw[u3]
   have hvu:(HomogeneousLocalization.mk ⟨deg,num,den,⟨n,hn⟩⟩ :
    HomogeneousLocalization.Away gr (z p)).val =
    Localization.mk num.1 ⟨z p^n,pow_mem (Submonoid.mem_powers _) n⟩:=by
    change Localization.mk _ ⟨den.1,_⟩ = _;congr 1;exact Subtype.ext hn.symm
   rw[yx Ω 0 p n num.1 hvu];have hden:den.1*z q^n=(z p*z q)^n:=by dsimp only at hn;rw[mul_pow,hn]
   have hmu:u'.val*algebraMap _ _ ((z p*z q)^n) =
    algebraMap _ _ (num.1*z q^n):=by
    change Localization.mk _ _ * _ = _;rw[mk_eq_mk']
    convert mk'_spec (Away (z p*z q)) (num.1*z q^n)
     (⟨den.1*z q^n,n,hden.symm⟩:powers (z p*z q)) using 2
    exact congrArg (algebraMap _ _) hden.symm
   have hL:=congrArg (IsLocalization.Away.lift (z p*z q) uz) hmu;rw[map_mul,lift_eq,lift_eq] at hL
   have hzp:qA (z p)=1:=by
    show algebraMap (MvPolynomial (Fin 2) Ω) Ag (xf Ω 0 p (z p))=1
    rw[xW,map_one]
   have qcG:qA (z q)^n*(invSelf gp)^n=1:=by
    rw[← mul_pow];exact (congrArg (· ^ n) (mul_invSelf gp)).trans (one_pow n)
   rw[map_pow,map_mul,hzp,one_mul,map_mul,map_pow] at hL;have hL2:=congrArg (· * (invSelf gp)^n) hL
   rw[mul_assoc,qcG,mul_one,mul_assoc,qcG,mul_one] at hL2;exact hL2
  have qd3:∀ P:MvPolynomial (Fin 2) Ω,lft (y8 (X.presheaf.map (homOfLE inf_le_right).op
    ((awayToSection gr (z q)).hom (xm Ω 0 q P)))) =
   eval₂Hom (algebraMap Ω Ag) (fun k=>lft (HomogeneousLocalization.Away.mk gr (xx Ω 0 p q) 1
     (xo Ω 0 (match q,k with
      | 0,0=>((1,1):xO) | 0,1=>(0,2)
      | 1,0=>(1,2) | 1,1=>(0,1)
      | 2,0=>(0,1) | 2,1=>(1,0)
      | 3,0=>(0,0) | 3,1=>(1,1)).1
      (match q,k with
       | 0,0=>((1,1):xO) | 0,1=>(0,2)
       | 1,0=>(1,2) | 1,1=>(0,1)
       | 2,0=>(0,1) | 2,1=>(1,0)
       | 3,0=>(0,0) | 3,1=>(1,1)).2*z p)
     (SetLike.GradedMul.mul_mem (xN Ω 0 _ _)
      (xF Ω 0 p)))) P:=by
   let qfo:MvPolynomial (Fin 2) Ω →+* Ag :=
    lft.comp (y8.comp (((X.presheaf.map (homOfLE inf_le_right).op).hom.comp
     (awayToSection gr (z q)).hom).comp (xm Ω 0 q)))
   intro P;refine DFunLike.congr_fun (show qfo=eval₂Hom (algebraMap Ω Ag) _ from
    MvPolynomial.ringHom_ext' (RingHom.ext fun r => ?_) (fun k => ?_)) P
   · change qfo (MvPolynomial.C r) = _
     have hC:xm Ω 0 q (MvPolynomial.C r)=yi Ω 0 q r :=eval₂Hom_C _ _ r
     let r':=HomogeneousLocalization.Away.mk gr (xx Ω 0 p q) 0
      (algebraMap Ω _ r)
      (yQ Ω 0 _ (isHomogeneous_C xO r))
     have heq:X.presheaf.map (homOfLE inf_le_right).op ((awayToSection gr (z q)).hom (yi Ω 0 q r)) =
      X.presheaf.map (eqToHom (ye Ω 0 p q)).op
       ((awayToSection gr (z p*z q)).hom r') :=
      Subtype.ext (funext fun _=>(ext_iff_val _ _).mpr rfl)
     refine (congrArg (fun x=>lft (y8 ((X.presheaf.map (homOfLE inf_le_right).op).hom
       ((awayToSection gr (z q)).hom x)))) hC).trans ((congrArg (fun x=>lft (y8 x)) heq).trans
       ?_);rw[u3]
     change IsLocalization.Away.lift _ uz r'.val = _
     have hr':r'.val=algebraMap (xH Ω 0) _ (algebraMap Ω _ r):=by
      rw[HomogeneousLocalization.Away.val_mk];rfl
     rw[hr',lift_eq]
     show algebraMap (MvPolynomial (Fin 2) Ω) Ag (xf Ω 0 p (algebraMap Ω _ r)) = _
     rw[yI];exact (IsScalarTower.algebraMap_apply Ω (MvPolynomial (Fin 2) Ω) Ag r).symm.trans
       (eval₂Hom_C (algebraMap Ω Ag) _ r).symm
   · change lft (y8 ((X.presheaf.map (homOfLE inf_le_right).op) ((awayToSection gr (z q)).hom (xm Ω
      0 q (MvPolynomial.X k))))) = _;rw[xm,eval₂Hom_X']
     let v:xO:=match q,k with
      | 0,0=>(1,1) | 0,1=>(0,2)
      | 1,0=>(1,2) | 1,1=>(0,1)
      | 2,0=>(0,1) | 2,1=>(1,0)
      | 3,0=>(0,0) | 3,1=>(1,1)
     have k6:yW Ω 0 q k=xq Ω 0 q v.1 v.2:=by
      fin_cases q <;> fin_cases k <;> rfl
     let x':=HomogeneousLocalization.Away.mk gr (xx Ω 0 p q) 1
      (xo Ω 0 v.1 v.2*z p)
      (SetLike.GradedMul.mul_mem (xN Ω 0 _ _) (xF Ω 0 p))
     have heq:X.presheaf.map (homOfLE inf_le_right).op
      ((awayToSection gr (z q)).hom (xq Ω 0 q v.1 v.2)) =
      X.presheaf.map (eqToHom (ye Ω 0 p q)).op
       ((awayToSection gr (z p*z q)).hom x'):=by
      apply Subtype.ext;funext x;rw[ext_iff_val]
      have _:x.1.asHomogeneousIdeal.toIdeal.IsPrime:=x.1.isPrime
      change Localization.mk (xo Ω 0 v.1 v.2)
       ⟨_,x.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem x.2.2 1⟩ =
       Localization.mk (xo Ω 0 v.1 v.2*z p) ⟨_,x.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem
         (x.1.asHomogeneousIdeal.toIdeal.primeCompl.mul_mem x.2.1 x.2.2) 1⟩
      rw[mk_eq_mk_iff,r_iff_exists];exact ⟨1,by simp only[OneMemClass.coe_one];ring⟩
     refine (congrArg (fun x=>lft (y8 ((X.presheaf.map (homOfLE inf_le_right).op).hom
       ((awayToSection gr (z q)).hom x)))) k6).trans ((congrArg (fun x=>lft (y8 x)) heq).trans
       ?_);rw[u3];have hv:v=ws q k:=by fin_cases q <;> fin_cases k <;> rfl
     let F:Fin 2→Ag:=fun j=>lft (HomogeneousLocalization.Away.mk gr (xx Ω 0 p q) 1 (xo Ω 0 (ws q
       j).1 (ws q j).2*z p) (SetLike.GradedMul.mul_mem (xN Ω 0 _ _) (xF Ω 0 p)))
     exact (congrArg (fun w:xO=>lft (HomogeneousLocalization.Away.mk gr (xx Ω 0 p q) 1 (xo Ω 0 w.1
       w.2*z p) (SetLike.GradedMul.mul_mem (xN Ω 0 w.1 w.2) (xF Ω 0 p)))) hv).trans (eval₂Hom_X'
       (algebraMap Ω Ag) F k).symm
  change lft (y8 _)=lft (y8 _)
  have hfp:yk Ω 0 p (xm Ω 0 p (f p))=f p :=DFunLike.congr_fun (yL Ω 0 p) (f p)
  rw[map_mul,map_mul,map_pow,map_pow,qd3,hleft,yo,u3,hfp];exact heq_poly
 exact kU p q
lemma un (Ω:Type) [Field Ω] (m : ℕ) (a:yy m → Ω) (c d:Fin 4) :
 let X:=xg Ω 0;let gr:=xa Ω 0;let z:Fin 4→xH Ω 0:=xd Ω 0;let U:Fin 4→X.Opens:=xe Ω 0;let f:=xL m a
 let s:∀ k:Fin 4, Γ(X,U k):=fun k =>
  (awayToSection gr (z k)).hom (xm Ω 0 k (f k))
 X.presheaf.map (homOfLE (inf_le_right:U c⊓U d≤U d)).op (s d) = (yo Ω 0 c d)^m *
   X.presheaf.map (homOfLE (inf_le_left:U c⊓U d≤U c)).op (s c):=by
 intro X gr z U f s;let kU:=vV Ω m f;obtain ⟨ht01,ht23,ht02⟩:=z7 m a;let qbm:=vO Ω m;let qL:=qp Ω
 let qaI:=wH Ω
 have hs01:X.presheaf.map (homOfLE inf_le_right).op (s 1) =
  (yo Ω 0 0 1)^m*X.presheaf.map (homOfLE inf_le_left).op (s 0):=by
  refine kU 0 1 ?_
  have hg:xf Ω 0 0 (z 1)=MvPolynomial.X 1:=by
   simp[z,xf,xd,xt,xo,xE]
  have h':eval₂Hom (algebraMap Ω (Away (xf Ω 0 0 (z 1))))
   ![algebraMap (MvPolynomial (Fin 2) Ω) _ (MvPolynomial.X 0),invSelf (xf Ω 0 0 (z 1))] (f 1) =
   invSelf (xf Ω 0 0 (z 1))^(2*m) *
    algebraMap _ _ (f 0):=by rw[hg];exact ht01
  refine Eq.trans ?_ ((qbm _ (f 0) (f 1) h').trans ?_)
  · refine congrArg (fun u=>eval₂Hom _ u _) (funext fun k => ?_)
    fin_cases k <;> refine (zt Ω 0 1 1 _ _).trans (by
     dsimp only[ws];rw[pow_one];simp[z,xf,xd,xt,xo,xE])
  · refine congrArg (· * _) (congrArg (· ^ m) ((zt Ω 0 1 3 _ _).trans ?_).symm)
    simp[z,xf,xd,xt,xo,xE]
 have hs23:X.presheaf.map (homOfLE inf_le_right).op (s 3) =
  (yo Ω 0 2 3)^m*X.presheaf.map (homOfLE inf_le_left).op (s 2):=by
  refine kU 2 3 ?_
  have hg:xf Ω 0 2 (z 3)=MvPolynomial.X 1:=by
   simp[z,xf,xd,xt,xo,xE]
  have h':eval₂Hom (algebraMap Ω (Away (xf Ω 0 2 (z 3))))
   ![algebraMap (MvPolynomial (Fin 2) Ω) _ (MvPolynomial.X 0),invSelf (xf Ω 0 2 (z 3))] (f 3) =
   invSelf (xf Ω 0 2 (z 3))^(2*m) *
    algebraMap _ _ (f 2):=by rw[hg];exact ht23
  refine Eq.trans ?_ ((qbm _ (f 2) (f 3) h').trans ?_)
  · refine congrArg (fun u=>eval₂Hom _ u _) (funext fun k => ?_)
    fin_cases k <;> refine (zt Ω 2 3 1 _ _).trans (by
     dsimp only[ws];rw[pow_one];simp[z,xf,xd,xt,xo,xE])
  · refine congrArg (· * _) (congrArg (· ^ m) ((zt Ω 2 3 3 _ _).trans ?_).symm)
    simp[z,xf,xd,xt,xo,xE]
 have qez:X.presheaf.map (homOfLE inf_le_right).op (s 2) =
  (yo Ω 0 0 2)^m*X.presheaf.map (homOfLE inf_le_left).op (s 0):=by
  refine kU 0 2 ?_
  have hg:xf Ω 0 0 (z 2)=MvPolynomial.X 0:=by
   simp[z,xf,xd,xt,xo,xE]
  have h':eval₂Hom (algebraMap Ω (Away (xf Ω 0 0 (z 2)))) ![invSelf (xf Ω 0 0 (z 2)),
    -(algebraMap (MvPolynomial (Fin 2) Ω) _ (MvPolynomial.X 0)^2 *
     algebraMap (MvPolynomial (Fin 2) Ω) _ (MvPolynomial.X 1))] (f 2) =
   algebraMap _ _ (xf Ω 0 0 (z 2))^(3*m)*algebraMap _ _ (f 0):=by
   rw[hg];simpa only[map_zero,neg_zero,zero_mul,zero_sub] using ht02
  refine Eq.trans ?_ ((vQ Ω m (f 0) (f 2) _ h').trans ?_)
  · refine congrArg (fun u=>eval₂Hom _ u _) (funext fun k => ?_)
    fin_cases k <;> refine (zt Ω 0 2 1 _ _).trans (by
     dsimp only[ws];rw[pow_one];simp[z,xf,xd,xt,xo,xE])
  · refine congrArg (· * _) (congrArg (· ^ m) ((zt Ω 0 2 3 _ _).trans ?_).symm)
    dsimp[xt];congr 2;simp[z,xf,xd,xt,xo,xE];ring
 let wP:xH Ω 0:=(z 0*z 1)*(z 2*z 3)
 have qbL:wP∈gr 4 :=SetLike.GradedMul.mul_mem (xx Ω 0 0 1) (xx Ω 0 2 3)
 let Wall:X.Opens:=(U 0⊓U 1)⊓(U 2⊓U 3)
 have kL:Wall=basicOpen gr wP:=by
  dsimp only[Wall,wP];rw[ye,ye,← Proj.basicOpen_mul]
 have qaA:∀ k:Fin 4,Wall≤U k:=fun k=>by
  fin_cases k
  · exact inf_le_left.trans inf_le_left
  · exact inf_le_left.trans inf_le_right
  · exact inf_le_right.trans inf_le_left
  · exact inf_le_right.trans inf_le_right
 have u7:∀ p q:Fin 4,Wall≤U p⊓U q:=fun p q=>le_inf (qaA p) (qaA q)
 have vb:∀ p:Fin 4,xf Ω 0 p wP≠0:=fun p hp=>by
  have hev:=congrArg (MvPolynomial.eval (fun _:Fin 2=>(1 : Ω))) hp;rw[map_zero] at hev
  have h1:∀ q:Fin 4,
   MvPolynomial.eval (fun _:Fin 2=>(1 : Ω)) (xf Ω 0 p (z q))≠0:=by
   intro q;fin_cases p <;> fin_cases q <;>
    simp[z,xf,xd,xt,xo,xE]
  simp only[wP,map_mul] at hev
  exact mul_ne_zero (mul_ne_zero (h1 0) (h1 1)) (mul_ne_zero (h1 2) (h1 3)) hev
 have kZ:Injective (X.presheaf.map (homOfLE (u7 c d)).op).hom:=by
  refine (injective_iff_map_eq_zero _).mpr fun y hy => ?_
  have _:IsIso (awayToSection gr (z c*z d)) :=qL (z c*z d) 2 (xx Ω 0 c d) (by omega)
  let emb:CommRingCat.of (HomogeneousLocalization.Away gr (z c*z d)) ⟶ Γ(X,U c⊓U d) :=
   awayToSection gr (z c*z d)≫X.presheaf.map (eqToHom (ye Ω 0 c d)).op
  have _:IsIso emb:=inferInstance
  obtain ⟨w,rfl⟩:∃ w,emb.hom w=y:=⟨(inv emb).hom y,by
   change (inv emb≫emb).hom y=y;rw[IsIso.inv_hom_id];rfl⟩
  suffices hw0:w=0 by rw[hw0,map_zero]
  obtain ⟨⟨deg,num,den,⟨n,hn⟩⟩,rfl⟩:=HomogeneousLocalization.mk_surjective w;change _ at hn
  let z6:xH Ω 0:=(z c*z d)*wP;have hz6:z6∈gr 6 :=SetLike.GradedMul.mul_mem (xx Ω 0 c d) qbL
  have qdg:Wall=basicOpen gr z6:=by
   apply le_antisymm
   · rw[Proj.basicOpen_mul,← ye,← kL];exact le_inf (u7 c d) le_rfl
   · rw[Proj.basicOpen_mul,← kL];exact inf_le_right
  have _:IsIso (awayToSection gr z6):=qL z6 6 hz6 (by omega)
  let qaY:CommRingCat.of (HomogeneousLocalization.Away gr z6) ⟶ Γ(X,Wall) :=
   awayToSection gr z6≫X.presheaf.map (eqToHom qdg).op
  have _:IsIso qaY:=inferInstance
  let w6:HomogeneousLocalization.Away gr z6 :=
   HomogeneousLocalization.mk ⟨deg+4*n,⟨num.1*wP^n,SetLike.GradedMul.mul_mem num.2
      (by simpa[mul_comm 4 n] using pow_mem_graded n qbL)⟩,
     ⟨den.1*wP^n,SetLike.GradedMul.mul_mem den.2
      (by simpa[mul_comm 4 n] using pow_mem_graded n qbL)⟩,
     ⟨n,by dsimp only[z6] at hn ⊢;rw[mul_pow,hn]⟩⟩
  have qaq:qaY.hom w6=(X.presheaf.map (homOfLE (u7 c d)).op).hom
   (emb.hom (HomogeneousLocalization.mk ⟨deg,num,den,⟨n,hn⟩⟩)):=by
   apply Subtype.ext;funext x;rw[ext_iff_val]
   change Localization.mk (num.1*wP^n) ⟨den.1*wP^n,_⟩ = Localization.mk num.1 ⟨den.1,_⟩
   rw[mk_eq_mk_iff,r_iff_exists];exact ⟨1,by simp only[OneMemClass.coe_one];ring⟩
  rw[hy] at qaq
  have qfk:w6=0:=by
   have:=congrArg (inv qaY).hom qaq
   rw[map_zero] at this;change (qaY≫inv qaY).hom w6=0 at this;rwa[IsIso.hom_inv_id] at this
  have hv6:(Localization.mk (num.1*wP^n) ⟨den.1*wP^n,_⟩ :
   Away z6)=Localization.mk 0 1 :=
   (congrArg HomogeneousLocalization.val qfk).trans (val_zero.trans (Localization.mk_zero 1).symm)
  rw[mk_eq_mk_iff,r_iff_exists] at hv6;obtain ⟨⟨_,k,rfl⟩,hk⟩:=hv6
  have qei:z6^k*(num.1*wP^n)=0:=by simpa only[mul_zero,mul_one,OneMemClass.coe_one,one_mul] using hk
  have hd6:xf Ω 0 c (z6^k*(num.1*wP^n))=0:=by
   rw[qei,map_zero]
  rw[map_mul,map_mul,map_pow,map_pow] at hd6
  have qdz:xf Ω 0 c (z d)≠0:=fun hzd =>vb c (by
    dsimp only[wP];simp only[map_mul];fin_cases d
    · change xf Ω 0 c (z 0)=0 at hzd;rw[hzd,zero_mul,zero_mul]
    · change xf Ω 0 c (z 1)=0 at hzd;rw[hzd,mul_zero,zero_mul]
    · change xf Ω 0 c (z 2)=0 at hzd;rw[hzd,zero_mul,mul_zero]
    · change xf Ω 0 c (z 3)=0 at hzd;rw[hzd,mul_zero,mul_zero])
  have qdm:xf Ω 0 c z6≠0:=by
   dsimp only[z6];rw[map_mul,map_mul,xW,one_mul];exact mul_ne_zero qdz (vb c)
  have qcZ:xf Ω 0 c num.1=0:=by
   rcases mul_eq_zero.mp hd6 with h1 | h2
   · exact False.elim (pow_ne_zero k qdm h1)
   · exact (mul_eq_zero.mp h2).resolve_right (pow_ne_zero n (vb c))
  apply qaI c d;rw[map_zero];let gp:=xf Ω 0 c (z d);let Ag:=Away gp
  have uz:IsUnit (((algebraMap (MvPolynomial (Fin 2) Ω) Ag).comp
   (xf Ω 0 c)) (z c*z d)):=by
   show IsUnit (algebraMap (MvPolynomial (Fin 2) Ω) Ag (xf Ω 0 c (z c*z d)))
   rw[map_mul,xW,one_mul];exact algebraMap_isUnit gp
  have hmw:(HomogeneousLocalization.mk ⟨deg,num,den,⟨n,hn⟩⟩ :
   HomogeneousLocalization.Away gr (z c*z d)).val *
   algebraMap _ _ ((z c*z d)^n)=algebraMap _ _ num.1:=by
   change Localization.mk num.1 ⟨den.1,_⟩ * _ = _;rw[mk_eq_mk']
   convert mk'_spec (Away (z c*z d)) num.1 (⟨den.1,n,hn⟩:powers (z c*z d)) using 2
   exact congrArg (algebraMap _ _) hn
  have hL:=congrArg (IsLocalization.Away.lift (z c*z d) uz) hmw;rw[map_mul,lift_eq,lift_eq] at hL
  have qdA:((algebraMap (MvPolynomial (Fin 2) Ω) Ag).comp (xf Ω 0 c))
   ((z c*z d)^n)*(invSelf gp)^n=1:=by
   show algebraMap _ Ag (xf Ω 0 c _) * _ = 1
   rw[map_pow,map_mul,xW,one_mul,map_pow,← mul_pow,mul_invSelf,one_pow]
  have hL2:=congrArg (· * (invSelf gp)^n) hL;rw[mul_assoc,qdA,mul_one] at hL2;refine hL2.trans ?_
  show algebraMap _ Ag (xf Ω 0 c num.1) * _ = 0
  rw[qcZ,map_zero,zero_mul]
 let _:=kZ;apply kZ;let sW:Fin 4 → Γ(X,Wall):=fun k=>(X.presheaf.map (homOfLE (qaA k)).op).hom (s k)
 let gW:Fin 4→Fin 4 → Γ(X,Wall):=fun p q =>
  (X.presheaf.map (homOfLE (u7 p q)).op).hom (yo Ω 0 p q)
 have qS:∀ (p q:Fin 4) (h:U p⊓U q≤U q),
  (X.presheaf.map (homOfLE (u7 p q)).op).hom ((X.presheaf.map (homOfLE h).op).hom (s q)) =
   sW q:=fun p q _=>by
  rw[← CommRingCat.comp_apply,← X.presheaf.map_comp];rfl
 have wZ:∀ (p q:Fin 4) (h:U p⊓U q≤U p),
  (X.presheaf.map (homOfLE (u7 p q)).op).hom ((X.presheaf.map (homOfLE h).op).hom (s p)) =
   sW p:=fun p q _=>by
  rw[← CommRingCat.comp_apply,← X.presheaf.map_comp];rfl
 have qcV:∀ p q e:Fin 4,gW q e*gW p q=gW p e:=fun p q e=>by
  have hc:=congrArg (X.presheaf.map (homOfLE (le_inf (u7 p q) (qaA e):Wall≤U p⊓U q⊓U e)).op).hom
   (zL Ω 0 p q e)
  rw[map_mul] at hc
  have qaa:∀ {O₁ O₂:X.Opens} (h1:O₁ ≤ O₂) (h2:Wall≤O₁) (u : Γ(X,O₂)),
   (X.presheaf.map (homOfLE h2).op).hom ((X.presheaf.map (homOfLE h1).op).hom u) =
    (X.presheaf.map (homOfLE (h2.trans h1)).op).hom u:=fun h1 h2 u=>by
   rw[← CommRingCat.comp_apply,← X.presheaf.map_comp];rfl
  rwa[qaa,qaa,qaa] at hc
 have qfi:∀ k:Fin 4,sW k=(gW 0 k)^m*sW 0:=fun k=>by
  fin_cases k
  · show sW 0=(gW 0 0)^m*sW 0
    simp[gW,uI]
  · have h:=congrArg (X.presheaf.map (homOfLE (u7 0 1)).op).hom hs01
    rwa[map_mul,map_pow,qS 0 1 inf_le_right,wZ 0 1 inf_le_left] at h
  · have h:=congrArg (X.presheaf.map (homOfLE (u7 0 2)).op).hom qez
    rwa[map_mul,map_pow,qS 0 2 inf_le_right,wZ 0 2 inf_le_left] at h
  · have h:=congrArg (X.presheaf.map (homOfLE (u7 2 3)).op).hom hs23
    rw[map_mul,map_pow,qS 2 3 inf_le_right,wZ 2 3 inf_le_left] at h
    have h2:=congrArg (X.presheaf.map (homOfLE (u7 0 2)).op).hom qez
    rw[map_mul,map_pow,qS 0 2 inf_le_right,wZ 0 2 inf_le_left] at h2
    change sW 3=(gW 0 3)^m*sW 0;rw[h,h2,← mul_assoc,← mul_pow,qcV 0 2 3]
 rw[map_mul,map_pow,qS c d inf_le_right,wZ c d inf_le_left,
  qfi d,qfi c,← mul_assoc,← mul_pow,qcV 0 c d]
end Converse
section Endgame
open OMA.S_mo_212651
lemma xK {U V:Scheme.{0}} (f:yoneda.obj U⟶yoneda.obj V) :
 yoneda.map (yonedaEquiv f)=f:=by
 refine NatTrans.ext (funext fun S=>ConcreteCategory.hom_ext _ _ fun g => ?_)
 have hn:=congr_hom (f.naturality g.op) (𝟙 U);change f.app S (g ≫ 𝟙 U)=g≫f.app (op U) (𝟙 U) at hn
 rw[comp_id] at hn;exact hn.symm
lemma z1 {R₁ R₂:Type} [CommRing R₁] [CommRing R₂] (f:Spec (.of R₁)⟶Spec (.of R₂)) :
 Spec.map ((ΓSpecIso (.of R₂)).inv≫f.appTop≫(ΓSpecIso (.of R₁)).hom)=f:=by
 obtain ⟨α,rfl⟩:=Scheme.Spec.map_surjective f
 change Spec.map ((ΓSpecIso (.of R₂)).inv≫(Spec.map α.unop).appTop ≫
  (ΓSpecIso (.of R₁)).hom)=Spec.map α.unop
 rw[← Scheme.ΓSpecIso_inv_naturality_assoc,Iso.inv_hom_id,comp_id]
lemma qC {R₁ R₂:Type} [CommRing R₁] [CommRing R₂] (f:Spec (.of R₁)⟶Spec (.of R₂)) [hf:Flat f] :
 RingHom.Flat
  ((ΓSpecIso (.of R₂)).inv≫f.appTop≫(ΓSpecIso (.of R₁)).hom).hom:=by
 rw[← assoc]
 exact (respectsIso.cancel_right_isIso _ _).mpr
  ((respectsIso.cancel_left_isIso _ _).mpr (appTop @Flat f hf))
lemma wj {R₁ R₂:Type} [CommRing R₁] [CommRing R₂]
 (f:Spec (.of R₁)⟶Spec (.of R₂)) [hf:LocallyOfFiniteType f] :
 RingHom.FiniteType
  ((ΓSpecIso (.of R₂)).inv≫f.appTop≫(ΓSpecIso (.of R₁)).hom).hom :=
 (RingHom.FiniteType.of_surjective _ (ΓSpecIso (.of R₁)).commRingCatIsoToRingEquiv.surjective).comp
  ((appTop @LocallyOfFiniteType f hf).comp (RingHom.FiniteType.of_surjective _
    (ΓSpecIso (.of R₂)).symm.commRingCatIsoToRingEquiv.surjective))
lemma uL {X:Scheme.{0}} {O₁ O₂:X.Opens} (hle:O₁ ≤ O₂) : O₂.topIso.inv≫(X.homOfLE hle).appTop =
  X.presheaf.map (homOfLE hle).op≫O₁.topIso.inv:=by
 dsimp only[Scheme.Hom.appTop];rw[topIso_inv,topIso_inv,Scheme.homOfLE_app]
 refine (X.presheaf.map_comp (eqToHom _).op (homOfLE _).op).symm.trans
  (Eq.trans (congrArg X.presheaf.map (elim _ _))
   (X.presheaf.map_comp (homOfLE hle).op (eqToHom _).op))
lemma kV {R₁ R₂ R₃:Type} [CommRing R₁] [CommRing R₂] [CommRing R₃] {t₁:R₁} {t₂:R₂} {t₃:R₃}
 (σ₁:R₂ →+* R₁) (h₁ : σ₁ t₂ = t₁) (σ₂:R₃ →+* R₂) (h₂ : σ₂ t₃ = t₂)
 (σ₁₂:R₃ →+* R₁) (h₁₂ : σ₁₂ t₃ = t₁) (hc : σ₁.comp σ₂ = σ₁₂) :
 yh σ₁ h₁ ≫ yh σ₂ h₂ = yh σ₁₂ h₁₂:=by
 dsimp only[yh];rw[← Proj.map_comp];congr 1;ext x;obtain ⟨P,rfl⟩:=mk_surjective x
 change Ideal.Quotient.mk _ (MvPolynomial.map σ₁ (MvPolynomial.map σ₂ P)) =
  Ideal.Quotient.mk _ (MvPolynomial.map σ₁₂ P)
 rw[MvPolynomial.map_map,hc]
lemma qaN (R:Type) [CommRing R] (t:R) (σ:R →+* R) (ht : σ t=t)
 (hσ : σ = RingHom.id R):yh σ ht = 𝟙 (xg R t):=by
 dsimp only[yh];rw[← Proj.map_id];congr 1;ext x;obtain ⟨P,rfl⟩:=mk_surjective x
 change Ideal.Quotient.mk _ (MvPolynomial.map σ P)=Ideal.Quotient.mk _ P;rw[hσ,MvPolynomial.map_id]
noncomputable def xY (R:Type) [CommRing R] (t:R) :
 SpaceModule (yoneda.obj (xg R t)) :=
 yE (xe R t) (yo R t) 1
lemma wM (R:Type) [CommRing R] (t:R) :
 IsLineBundle (xY R t) :=
 v1 (xe R t) (yo R t) (yp R t) (uI R t) (zL R t) 1
noncomputable def x2 (R:Type) [CommRing R] (t:R) (c:Fin 4) : xv (xY R t)
  ⟨(xe R t c:Scheme.{0}),yoneda.map (xe R t c).ι⟩ :=
 ⟨zm (xe R t) (yo R t) (zL R t) 1 c,zN (xe R t) (yo R t) (uI R t) (zL R t) 1 c⟩
noncomputable def xp (R:Type) [CommRing R] (t:R) (c:Fin 4) :
 Spec (.of (MvPolynomial (Fin 2) R))⟶xg R t :=
 (xu R t c).inv≫(xe R t c).ι
instance qf (R:Type) [CommRing R] (t:R) (c:Fin 4) :
 IsOpenImmersion (xp R t c):=by
 dsimp only[xp];infer_instance
noncomputable def xM (R:Type) [CommRing R] (t:R) (c:Fin 4) : xv (xY R t)
  ⟨Spec (.of (MvPolynomial (Fin 2) R)),yoneda.map (xp R t c)⟩ :=
 xk (⟨(xu R t c).inv,by
  dsimp only[xp];rw[yoneda.map_comp]⟩ :
  (⟨Spec (.of (MvPolynomial (Fin 2) R)),yoneda.map (xp R t c)⟩ : SpaceOver (yoneda.obj (xg R t))) ⟶
   ⟨(xe R t c:Scheme.{0}),yoneda.map (xe R t c).ι⟩)
  (x2 R t c)
lemma uA (R:Type) [CommRing R] (t:R) (c:Fin 4) (p:MvPolynomial (Fin 2) R) :
 (xu R t c).hom.appTop.hom ((ΓSpecIso (.of (MvPolynomial (Fin 2) R))).inv.hom p) =
 (xe R t c).topIso.inv.hom ((awayToSection (xa R t) (xd R t c)).hom
   (xm R t c p)):=by
 have kW:(xu R t c).hom = basicOpenToSpec (xa R t) (xd R t c) ≫
   Spec.map (ofHom (xm R t c)) :=
  congrArg (· ≫ Scheme.Spec.map (zj R t c).symm.toCommRingCatIso.op.hom)
   (basicOpenIsoSpec_hom (xa R t) (xd R t c) (xF R t c) Nat.one_pos)
 have h1:(ΓSpecIso (.of (MvPolynomial (Fin 2) R))).inv ≫(xu R t c).hom.appTop = ofHom (xm R t c) ≫
   awayToSection (xa R t) (xd R t c) ≫
    (basicOpen (xa R t) (xd R t c)).topIso.inv:=by
  have qe3:=(ΓSpecIso_inv_naturality (ofHom (xm R t c))).symm;rw[kW]
  change (ΓSpecIso _).inv ≫((Spec.map (ofHom (xm R t c))).appTop ≫
    (basicOpenToSpec (xa R t) (xd R t c)).appTop) = _
  rw[← assoc,qe3,assoc];refine congrArg (ofHom (xm R t c) ≫ ·) ?_
  change _ ≫ (basicOpenToSpec _ _).app ⊤ = _;rw[Proj.basicOpenToSpec_app_top]
  exact inv_hom_id_assoc (ΓSpecIso (.of (HomogeneousLocalization.Away (xa R t) (xd R t c)))) _
 exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h1) p
lemma vr (R:Type) [CommRing R] (t:R) (c d:Fin 4) :
 let Ucd:(xg R t).Opens:=xe R t c⊓xe R t d
 let Tcd:SpaceOver (yoneda.obj (xg R t)):=⟨(Ucd:Scheme.{0}),yoneda.map Ucd.ι⟩
 let ic:Tcd⟶⟨(xe R t c:Scheme.{0}),yoneda.map (xe R t c).ι⟩ :=
  ⟨(xg R t).homOfLE inf_le_left,by
   dsimp only[Tcd];rw[← yoneda.map_comp,homOfLE_ι]⟩
 let id':Tcd⟶⟨(xe R t d:Scheme.{0}),yoneda.map (xe R t d).ι⟩ :=
  ⟨(xg R t).homOfLE inf_le_right,by
   dsimp only[Tcd];rw[← yoneda.map_comp,homOfLE_ι]⟩
 xn (xY R t) (xk id' (x2 R t d)) (xk ic (x2 R t c)).1 =
 Ucd.topIso.inv.hom (yo R t c d):=by
 intro Ucd Tcd ic id';refine zx (xY R t) (xk id' (x2 R t d)) ?_
 apply Subtype.ext;funext k
 have hpull:∀ (p:Fin 4) (ip:Tcd⟶⟨(xe R t p:Scheme.{0}),yoneda.map (xe R t p).ι⟩),
  ((xk ip (x2 R t p)).1).1 k = Ucd.ι.appLE (xe R t p⊓xe R t k) (Ucd.ι ⁻¹ᵁ xe R t k) (fun z hz=>⟨(by
     have h1:ip.1≫(xe R t p).ι = Ucd.ι :=yoneda.map_injective (by rw[yoneda.map_comp];exact ip.2)
     rw[← h1];exact (ip.1.base z).2),hz⟩)
    (yo R t p k):=fun p ip=>by
  change (ip.1.appLE _ _ _ ((xe R t p).ι.appLE _ _ _ (yo R t p k)^1)) = _;rw[pow_one]
  have hip:ip.1≫(xe R t p).ι = Ucd.ι :=yoneda.map_injective (by rw[yoneda.map_comp];exact ip.2)
  exact ya ip.1 (xe R t p).ι Ucd.ι hip _ _ _ _ _ _ _
 change ((Ucd:Scheme.{0}).presheaf.map (homOfLE le_top).op).hom (Ucd.topIso.inv.hom (yo R t c d)) *
  ((xk id' (x2 R t d)).1).1 k =
  ((xk ic (x2 R t c)).1).1 k
 rw[hpull d id',hpull c ic]
 have hfst:((Ucd:Scheme.{0}).presheaf.map (homOfLE (le_top:Ucd.ι ⁻¹ᵁ xe R t k≤⊤)).op).hom
  (Ucd.topIso.inv.hom (yo R t c d)) =
  Ucd.ι.appLE Ucd (Ucd.ι ⁻¹ᵁ xe R t k) (fun z _=>z.2)
   (yo R t c d):=by
  have hm:Ucd.topIso.inv≫(Ucd:Scheme.{0}).presheaf.map (homOfLE (le_top:Ucd.ι ⁻¹ᵁ xe R t k≤⊤)).op =
   Ucd.ι.appLE Ucd (Ucd.ι ⁻¹ᵁ xe R t k) (fun z _=>z.2):=by
   dsimp only[appLE];rw[topIso_inv,Scheme.Opens.toScheme_presheaf_map,Scheme.Opens.ι_app]
   have vo:Ucd.ι ''ᵁ (Ucd.ι ⁻¹ᵁ xe R t k)≤Ucd :=fun _ ⟨z,_,hz⟩=>hz▸z.2
   exact ((xg R t).presheaf.map_comp _ _).symm.trans
    (congrArg (xg R t).presheaf.map (elim _ (homOfLE vo).op))
  exact congrArg (fun φ=>CommRingCat.Hom.hom φ (yo R t c d)) hm
 refine (congrArg (· * _) hfst).trans ?_
 let W3:(xg R t).Opens:=Ucd⊓xe R t k
 have qaa:∀ (O:(xg R t).Opens) (hW:W3≤O) (hle:Ucd.ι ⁻¹ᵁ xe R t k≤Ucd.ι ⁻¹ᵁ O) (x : Γ(xg R t,O)),
  Ucd.ι.appLE O (Ucd.ι ⁻¹ᵁ xe R t k) hle x =
  Ucd.ι.appLE W3 (Ucd.ι ⁻¹ᵁ xe R t k) (fun z hz=>⟨z.2,hz⟩)
   (((xg R t).presheaf.map (homOfLE hW).op).hom x):=fun O hW _ x=>by
  have hm:=Scheme.Hom.map_appLE Ucd.ι (U:=W3) (V:=Ucd.ι ⁻¹ᵁ xe R t k)
   (fun z hz=>⟨z.2,hz⟩) (homOfLE hW).op
  exact (congrArg (fun φ=>CommRingCat.Hom.hom φ x) hm).symm
 have hr1:=qaa (xe R t d⊓xe R t k) (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (fun z
   hz=>⟨z.2.2,hz⟩) (yo R t d k)
 have hr2:=qaa Ucd inf_le_left (fun z _=>z.2) (yo R t c d)
 have hr3:=qaa (xe R t c⊓xe R t k) (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (fun z
   hz=>⟨z.2.1,hz⟩) (yo R t c k)
 refine (congrArg₂ (· * ·) hr2 hr1).trans (Eq.trans ?_ hr3.symm)
 refine (mul_comm _ _).trans ((map_mul (Ucd.ι.appLE W3 (Ucd.ι ⁻¹ᵁ xe R t k) (fun z
   hz=>⟨z.2,hz⟩)).hom _ _).symm.trans ?_)
 exact congrArg (Ucd.ι.appLE W3 (Ucd.ι ⁻¹ᵁ xe R t k) (fun z hz=>⟨z.2,hz⟩)).hom (zL R t c d k)
lemma uK {R:Type} [CommRing R] {t:R} {X₂:Scheme.{0}ᵒᵖ ⥤ Type} {L₂:SpaceModule X₂}
 (h:yoneda.obj (xg R t)⟶X₂) (eL:PullbackModIso h (xY R t) L₂)
 {W₂:Scheme.{0}} (eW₂:yoneda.obj W₂ ⟶ X₂) (heW₂:IsSpaceEtaleCover eW₂)
 (e₀₂:xv L₂ ⟨W₂,eW₂⟩) (m : ℕ)
 (σ:uY (yB L₂ eW₂ heW₂ e₀₂ m)) :
 let fc:Fin 4→MvPolynomial (Fin 2) R:=fun c =>
  (ΓSpecIso (.of (MvPolynomial (Fin 2) R))).hom.hom (xD L₂ eW₂ heW₂ e₀₂
    (σ.1 ⟨Spec (.of (MvPolynomial (Fin 2) R)),yoneda.map (xp R t c)≫h⟩)
    (xz eL _ (xM R t c)))
 ∀ c d:Fin 4,((xg R t).presheaf.map (homOfLE inf_le_right).op).hom
   ((awayToSection (xa R t) (xd R t d)).hom (xm R t d (fc d))) =
  (yo R t c d)^m * ((xg R t).presheaf.map (homOfLE inf_le_left).op).hom
    ((awayToSection (xa R t) (xd R t c)).hom
     (xm R t c (fc c))):=by
 intro fc c d
 have wS:∀ {T₁ T₂:SpaceOver (yoneda.obj (xg R t))} (k:T₁ ⟶ T₂) (e:xv (xY R t) T₂),
  xk (⟨k.1,by rw[← assoc,k.2]⟩ : (⟨T₁.dom,T₁.map≫h⟩:SpaceOver X₂)⟶⟨T₂.dom,T₂.map≫h⟩) (xz eL T₂ e) =
  xz eL T₁ (xk k e):=fun k e =>
  Subtype.ext (eL.2.1 k e.1).symm
 have wu:∀ p:Fin 4,xD L₂ eW₂ heW₂ e₀₂ (σ.1 ⟨(xe R t p:Scheme.{0}),yoneda.map (xe R t p).ι ≫ h⟩)
   (xz eL _ (x2 R t p)) =
  (xe R t p).topIso.inv.hom ((awayToSection (xa R t) (xd R t p)).hom
    (xm R t p (fc p))):=fun p=>by
  rw[← uA R t p (fc p)]
  have hfc:(ΓSpecIso (.of (MvPolynomial (Fin 2) R))).inv.hom (fc p)=xD L₂ eW₂ heW₂ e₀₂ (σ.1 ⟨Spec
    (.of (MvPolynomial (Fin 2) R)),yoneda.map (xp R t p)≫h⟩) (xz eL _ (xM R t
    p)):=by dsimp only[fc];rw[← CommRingCat.comp_apply,Iso.hom_inv_id];rfl
  rw[hfc]
  let k:(⟨(xe R t p:Scheme.{0}),yoneda.map (xe R t p).ι⟩ :
   SpaceOver (yoneda.obj (xg R t))) ⟶
   ⟨Spec (.of (MvPolynomial (Fin 2) R)),yoneda.map (xp R t p)⟩ :=
   ⟨(xu R t p).hom,by
    dsimp only[xp];rw[← yoneda.map_comp,hom_inv_id_assoc]⟩
  have hnat:=x3 L₂ eW₂ heW₂ e₀₂ σ
   (⟨k.1,by rw[← assoc,k.2]⟩:(⟨(xe R t p:Scheme.{0}),yoneda.map (xe R t p).ι ≫ h⟩:SpaceOver
     X₂)⟶⟨Spec (.of (MvPolynomial (Fin 2) R)),yoneda.map (xp R t p)≫h⟩)
   (xz eL _ (xM R t p))
  refine (hnat.trans ?_).symm
  rw[wS k (xM R t p)];dsimp only[xM];rw[xT]
  have hid:k≫(⟨(xu R t p).inv,by dsimp only[xp];rw[yoneda.map_comp]⟩:(⟨Spec (.of (MvPolynomial (Fin
                                  2) R)),yoneda.map (xp R t p)⟩:SpaceOver (yoneda.obj (xg R
                                  t)))⟶⟨(xe R t p:Scheme.{0}),yoneda.map (xe R t p).ι⟩) = 𝟙 _ :=
   Subtype.ext (Iso.hom_inv_id (xu R t p))
  rw[hid];congr 2
 let Ucd:(xg R t).Opens:=xe R t c⊓xe R t d
 let Tcd:SpaceOver (yoneda.obj (xg R t)):=⟨(Ucd:Scheme.{0}),yoneda.map Ucd.ι⟩
 let ic:Tcd⟶⟨(xe R t c:Scheme.{0}),yoneda.map (xe R t c).ι⟩ :=
  ⟨(xg R t).homOfLE inf_le_left,by
   dsimp only[Tcd];rw[← yoneda.map_comp,homOfLE_ι]⟩
 let id':Tcd⟶⟨(xe R t d:Scheme.{0}),yoneda.map (xe R t d).ι⟩ :=
  ⟨(xg R t).homOfLE inf_le_right,by
   dsimp only[Tcd];rw[← yoneda.map_comp,homOfLE_ι]⟩
 have wr:∀ {O:(xg R t).Opens} (hle:Ucd≤O) (s : Γ(xg R t,O)),
  ((xg R t).homOfLE hle).appTop.hom (O.topIso.inv.hom s) =
  Ucd.topIso.inv.hom (((xg R t).presheaf.map (homOfLE hle).op).hom s) :=
  fun {O} hle s=>by
   have hm:O.topIso.inv≫((xg R t).homOfLE hle).appTop =
    (xg R t).presheaf.map (homOfLE hle).op≫Ucd.topIso.inv:=by
    exact uL hle
   exact congrArg (fun φ=>CommRingCat.Hom.hom φ s) hm
 suffices hgoal:Ucd.topIso.inv.hom (((xg R t).presheaf.map (homOfLE inf_le_right).op).hom
   ((awayToSection (xa R t) (xd R t d)).hom (xm R t d (fc d)))) =
  Ucd.topIso.inv.hom ((yo R t c d)^m * (((xg R t).presheaf.map (homOfLE inf_le_left).op).hom
    ((awayToSection (xa R t) (xd R t c)).hom
     (xm R t c (fc c))))) by
  have:=congrArg Ucd.topIso.hom.hom hgoal
  rwa[← CommRingCat.comp_apply,← CommRingCat.comp_apply,Iso.inv_hom_id] at this
 have hL:Ucd.topIso.inv.hom (((xg R t).presheaf.map (homOfLE (inf_le_left:Ucd≤xe R t c)).op).hom
   ((awayToSection (xa R t) (xd R t c)).hom (xm R t c (fc c))))=((xg R t).homOfLE
   (inf_le_left:Ucd≤xe R t c)).appTop.hom (xD L₂ eW₂ heW₂ e₀₂ (σ.1 ⟨(xe R t c:Scheme.{0}),yoneda.map
   (xe R t c).ι ≫ h⟩) (xz eL _ (x2 R t c))):=(wr (inf_le_left:Ucd≤xe R t c) _).symm.trans (congrArg
   _ (wu c).symm)
 have hR:Ucd.topIso.inv.hom (((xg R t).presheaf.map (homOfLE (inf_le_right:Ucd≤xe R t d)).op).hom
   ((awayToSection (xa R t) (xd R t d)).hom (xm R t d (fc d))))=((xg R t).homOfLE
   (inf_le_right:Ucd≤xe R t d)).appTop.hom (xD L₂ eW₂ heW₂ e₀₂ (σ.1 ⟨(xe R t
   d:Scheme.{0}),yoneda.map (xe R t d).ι ≫ h⟩) (xz eL _ (x2 R t d))):=(wr (inf_le_right:Ucd≤xe R t
   d) _).symm.trans (congrArg _ (wu d).symm)
 refine hR.trans (Eq.trans ?_ ((congrArg (_ * ·) hL.symm).trans ((congrArg (· * _) (map_pow
   Ucd.topIso.inv.hom _ _).symm).trans (map_mul Ucd.topIso.inv.hom _ _).symm)))
 have hnd:=x3 L₂ eW₂ heW₂ e₀₂ σ
  (⟨id'.1,by rw[← assoc,id'.2]⟩:(⟨(Ucd:Scheme.{0}),yoneda.map Ucd.ι ≫ h⟩:SpaceOver X₂) ⟶ _)
  (xz eL _ (x2 R t d))
 have hnc:=x3 L₂ eW₂ heW₂ e₀₂ σ
  (⟨ic.1,by rw[← assoc,ic.2]⟩:(⟨(Ucd:Scheme.{0}),yoneda.map Ucd.ι ≫ h⟩:SpaceOver X₂) ⟶ _)
  (xz eL _ (x2 R t c))
 rw[wS id'] at hnd;rw[wS ic] at hnc
 refine hnd.trans ((zq L₂ eW₂ heW₂ e₀₂ _ (xz eL Tcd (xk ic (x2 R t c)))
  (xz eL Tcd (xk id' (x2 R t d)))).trans ?_)
 have hpc:xn L₂ (xz eL Tcd (xk id' (x2 R t d))) (xz eL Tcd (xk ic (x2 R t c))).1=xn (xY R t) (xk id'
   (x2 R t d)) (xk ic (x2 R t c)).1:=uh eL Tcd _ _
 refine (congrArg (fun u=>u^m * _) (hpc.trans (vr R t c d))).trans ?_;rw[hnc]
lemma uV (Ω:Type) [Field Ω] :
 ringKrullDim (MvPolynomial (Fin 2) Ω)=((2 : ℕ∞):WithBot ℕ∞):=by
 rw[MvPolynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field,zero_add,
  Nat.card_eq_fintype_card,Fintype.card_fin];rfl
lemma vn {A B:Type*} [TopologicalSpace A] [TopologicalSpace B]
 (e:A ≃ₜ B):topologicalKrullDim A=topologicalKrullDim B:=by
 unfold topologicalKrullDim
 let o:IrreducibleCloseds A ≃o IrreducibleCloseds B :=
  { toFun:=fun Z=>⟨e '' Z.carrier,Z.isIrreducible.image e e.continuous.continuousOn,
     e.isClosedMap _ Z.isClosed⟩
    invFun:=fun W=>⟨e.symm '' W.carrier,W.isIrreducible.image e.symm e.symm.continuous.continuousOn,
     e.symm.isClosedMap _ W.isClosed⟩
    left_inv:=fun Z=>SetLike.ext (fun x=>show x∈e.symm '' (e '' Z.carrier)↔x∈Z.carrier by simp)
    right_inv:=fun W=>SetLike.ext (fun y=>show y∈e '' (e.symm '' W.carrier)↔y∈W.carrier by simp)
    map_rel_iff':=fun {Z₁ Z₂} =>
     ⟨fun h x hx=>by
      obtain ⟨x',hx',hxx⟩:=h ⟨x,hx,rfl⟩;rwa[e.injective hxx] at hx',
      fun h=>Set.image_mono h⟩ }
 exact Order.krullDim_eq_of_orderIso o
lemma zV {X Y:Scheme.{0}} (e:X≅Y) :
 topologicalKrullDim X=topologicalKrullDim Y :=
 vn (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e))
lemma z8 {U X:Scheme.{0}} (f:U⟶X) [Etale f] :
 HasSchematicProp @Etale (yoneda.map f):=fun T t =>
 ⟨pullback (yonedaEquiv t) f,pullback.fst _ _,yoneda.map (pullback.snd _ _),
  by
   have ht:yoneda.map (yonedaEquiv t)=t:=xK t
   rw[← ht];exact yt (of_hasPullback _ _),
  inferInstance⟩
lemma qd (Ω:Type) [Field Ω] :
 spaceKrullDim (yoneda.obj (xg Ω 0))=((2 : ℕ∞):WithBot ℕ∞):=by
 apply le_antisymm
 · refine iSup_le fun ⟨V,hVet⟩ => ?_
   obtain ⟨U,p,qy,hpb,hpet⟩:=hVet (xg Ω 0) (𝟙 _);have _:Etale p:=hpet
   have qdU:IsIso qy:=by
    let qe4:yoneda.obj V.dom⟶yoneda.obj U :=
     hpb.lift V.map (𝟙 _) (by rw[comp_id,id_comp])
    refine ⟨qe4, ?_,lift_snd _ _ _ _⟩
    exact hpb.hom_ext (by rw[assoc,lift_fst,id_comp,← hpb.w,comp_id])
     (by rw[assoc,lift_snd,id_comp,comp_id])
   let q:U⟶V.dom:=yonedaEquiv qy;have hqy:yoneda.map q=qy:=xK qy
   have _:IsIso (yoneda.map q):=hqy.symm▸qdU;have _:IsIso q:=isIso_of_fully_faithful yoneda q
   have _:Etale (inv q≫p):=inferInstance;let f:V.dom⟶xg Ω 0:=inv q≫p;have _:Etale f:=inferInstance
   have w1:∀ x:V.dom, ∃ W:V.dom.Opens,x∈W ∧
    topologicalKrullDim W≤((2 : ℕ∞):WithBot ℕ∞):=fun x=>by
    obtain ⟨c,hc⟩:=(mem_iSup (s:=xe Ω 0)
     (x:=f.base x)).mp ((yp Ω 0).symm▸trivial)
    obtain ⟨W,ks,hxW,hWle⟩ :=
     exists_isAffineOpen_mem_and_subset (x:=x) (U:=f ⁻¹ᵁ xe Ω 0 c) hc
    have _:IsAffine (W:Scheme.{0}):=ks
    let g:Spec Γ(V.dom,W)⟶Spec (.of (MvPolynomial (Fin 2) Ω)) :=
     ks.isoSpec.inv≫f.resLE (xe Ω 0 c) W hWle ≫(xu Ω 0 c).hom
    have qeq:Etale g:=by
     have hcomp:g≫xp Ω 0 c=ks.isoSpec.inv≫W.ι ≫ f:=by
      dsimp only[g,xp]
      show (ks.isoSpec.inv≫f.resLE (xe Ω 0 c) W hWle≫(xu Ω 0 c).hom)≫(xu Ω 0 c).inv≫(xe Ω 0 c).ι = _
      simp only[assoc,hom_inv_id_assoc];exact congrArg (ks.isoSpec.inv ≫ ·) (resLE_comp_ι f hWle)
     have _:Etale (g≫xp Ω 0 c):=by rw[hcomp];infer_instance
     exact MorphismProperty.of_postcomp @Etale (W':=@Etale) g (xp Ω 0 c) inferInstance inferInstance
    let φ:MvPolynomial (Fin 2) Ω →+* Γ(V.dom,W) :=
     ((ΓSpecIso (.of (MvPolynomial (Fin 2) Ω))).inv≫g.appTop ≫(ΓSpecIso Γ(V.dom,W)).hom).hom
    have hφ_et:RingHom.Etale φ:=by
     have h1:RingHom.Etale g.appTop.hom:=appTop @Etale g qeq
     have h2:RingHom.Etale ((ΓSpecIso (.of (MvPolynomial (Fin 2) Ω))).inv ≫
      g.appTop).hom :=
      (RingHom.Etale.respectsIso.cancel_left_isIso _ _).mpr h1
     show RingHom.Etale (((ΓSpecIso _).inv≫g.appTop)≫(ΓSpecIso _).hom).hom
     exact (RingHom.Etale.respectsIso.cancel_right_isIso _ _).mpr h2
    refine ⟨W,hxW, ?_⟩
    have hd:topologicalKrullDim (W:Scheme.{0})=ringKrullDim Γ(V.dom,W) :=(zV ks.isoSpec).trans
      (topologicalKrullDim_eq_ringKrullDim _)
    exact hd.trans_le ((z5 φ hφ_et).trans_eq (uV Ω))
   exact yC (fun x:V.dom=>(w1 x).choose) (fun x=>⟨x,(w1 x).choose_spec.1⟩) _
    (fun x=>(w1 x).choose_spec.2)
 · let A:Scheme.{0}:=Spec (.of (MvPolynomial (Fin 2) Ω))
   let u:{V:SpaceOver (yoneda.obj (xg Ω 0)) // IsSpaceEtale V.map} :=
    ⟨⟨A,yoneda.map (xp Ω 0 0)⟩,z8 (xp Ω 0 0)⟩
   refine le_trans ?_ (le_iSup (fun w:{V:SpaceOver (yoneda.obj (xg Ω 0)) //
    IsSpaceEtale V.map}=>topologicalKrullDim w.1.dom) u)
   exact ((topologicalKrullDim_eq_ringKrullDim (MvPolynomial (Fin 2) Ω)).trans (uV Ω)).ge
lemma qD (Ω:Type) [Field Ω] (m : ℕ) (a:yy m → Ω) (Q:Scheme.{0})
 (q₁ q₂:Q⟶Spec (.of (∀ _:Fin 4,MvPolynomial (Fin 2) Ω)))
 (hq:yoneda.map q₁ ≫yv (yP (xg Ω 0))
   (fun _:Fin 4=>MvPolynomial (Fin 2) Ω) (fun c=>yoneda.map (xp Ω 0 c)) =
  yoneda.map q₂ ≫yv (yP (xg Ω 0))
    (fun _:Fin 4=>MvPolynomial (Fin 2) Ω) (fun c=>yoneda.map (xp Ω 0 c))) :
 let hX:=yP (xg Ω 0);let B:Fin 4→Type:=fun _=>MvPolynomial (Fin 2) Ω
 let g:∀ c:Fin 4,yoneda.obj (Spec (.of (B c)))⟶yoneda.obj (xg Ω 0) :=
  fun c=>yoneda.map (xp Ω 0 c)
 let e₀:=vt hX (xY Ω 0) B g (xM Ω 0);let toB:=(ΓSpecIso (.of (∀ c:Fin 4,B c))).inv.hom
 q₂.appTop.hom (toB (xL m a)) = (x4 (xY Ω 0) e₀ q₁ q₂ hq)^m *
   q₁.appTop.hom (toB (xL m a)):=by
 intro hX B g e₀ toB;let eW:=yv hX B g;let W:=Spec (.of (∀ c:Fin 4,B c))
 have w9:∀ (c:Fin 4) (v:∀ j:Fin 4,B j),(yf B c).appTop.hom (toB v) =
   (ΓSpecIso (.of (B c))).inv.hom (v c):=fun c v=>by
  dsimp only[toB,yf];rw[← CommRingCat.comp_apply,← ΓSpecIso_inv_naturality];rfl
 let O:Fin 4×Fin 4→Q.Opens:=fun p =>
  q₁ ⁻¹ᵁ x5 B p.1⊓q₂ ⁻¹ᵁ x5 B p.2
 let R0:Presieve Q:=ofArrows (fun p=>(O p:Scheme.{0})) (fun p=>(O p).ι)
 obtain ⟨_,_,yz⟩:=vP R0 (by rintro _ _ ⟨p⟩;infer_instance)
  (fun z=>by
   obtain ⟨c,hc⟩:=(mem_iSup (s:=x5 B)
    (x:=q₁.base z)).mp ((zb B).symm▸trivial)
   obtain ⟨d,hd⟩:=(mem_iSup (s:=x5 B)
    (x:=q₂.base z)).mp ((zb B).symm▸trivial)
   exact ⟨(O (c,d):Scheme.{0}),(O (c,d)).ι,ofArrows.mk (c,d),⟨z,hc,hd⟩,rfl⟩)
  (fun _ l _=>l.appTop.hom (q₂.appTop.hom (toB (xL m a))))
  (fun _ _ _ _ _ _ _ _ _ h12=>by
   rw[← CommRingCat.comp_apply,← comp_appTop,h12,comp_appTop,CommRingCat.comp_apply])
 refine (yz _ fun _ _ _=>rfl).trans (yz _ fun _ _ hl => ?_).symm
 obtain ⟨⟨c,d⟩⟩:=hl;let Ocd:=O (c,d)
 let j₁:(Ocd:Scheme.{0})⟶Spec (.of (B c)) :=
  Q.homOfLE inf_le_left≫vL B q₁ c
 let j₂:(Ocd:Scheme.{0})⟶Spec (.of (B d)) :=
  Q.homOfLE inf_le_right≫vL B q₂ d
 have hj1:j₁ ≫ yf B c=Ocd.ι ≫ q₁:=by
  dsimp only[j₁];rw[assoc,yN,← assoc,homOfLE_ι]
 have hj2:j₂ ≫ yf B d=Ocd.ι ≫ q₂:=by
  dsimp only[j₂];rw[assoc,yN,← assoc,homOfLE_ι]
 have ky:j₁ ≫ xp Ω 0 c=j₂ ≫ xp Ω 0 d:=yoneda.map_injective (by
  rw[yoneda.map_comp,yoneda.map_comp];change yoneda.map j₁ ≫ g c=yoneda.map j₂ ≫ g d
  rw[← xX hX B g c,← xX hX B g d, ← assoc,← assoc,← yoneda.map_comp,← yoneda.map_comp,hj1,hj2,
   yoneda.map_comp,yoneda.map_comp,assoc,assoc,hq])
 let Ucd:(xg Ω 0).Opens:=xe Ω 0 c⊓xe Ω 0 d
 have wU:Set.range (j₁ ≫ xp Ω 0 c).base⊆Set.range Ucd.ι.base:=by
  rintro _ ⟨z,rfl⟩
  refine ⟨⟨(j₁ ≫ xp Ω 0 c).base z, ?_, ?_⟩,rfl⟩
  · exact ((j₁ ≫ (xu Ω 0 c).inv).base z).2
  · rw[ky];exact ((j₂ ≫ (xu Ω 0 d).inv).base z).2
 let u:(Ocd:Scheme.{0})⟶(Ucd:Scheme.{0}) :=
  IsOpenImmersion.lift Ucd.ι (j₁ ≫ xp Ω 0 c) wU
 have qaj:u≫Ucd.ι = j₁ ≫ xp Ω 0 c :=IsOpenImmersion.lift_fac Ucd.ι _ wU
 have hu1:u≫(xg Ω 0).homOfLE inf_le_left =
  j₁ ≫ (xu Ω 0 c).inv :=
  (cancel_mono (xe Ω 0 c).ι).mp (by
   rw[assoc,homOfLE_ι,qaj];rfl)
 have hu2:u≫(xg Ω 0).homOfLE inf_le_right =
  j₂ ≫ (xu Ω 0 d).inv :=
  (cancel_mono (xe Ω 0 d).ι).mp (by
   rw[assoc,homOfLE_ι,qaj,ky];rfl)
 have uM:∀ (p:Fin 4) (jp:(Ocd:Scheme.{0})⟶Spec (.of (B p))) (q':Q⟶W) (hjp:jp≫yf B p=Ocd.ι ≫ q')
  (hle:Ucd≤xe Ω 0 p)
  (hup:u≫(xg Ω 0).homOfLE hle=jp≫(xu Ω 0 p).inv),
  Ocd.ι.appTop.hom (q'.appTop.hom (toB (xL m a))) =
  u.appTop.hom (Ucd.topIso.inv.hom (((xg Ω 0).presheaf.map (homOfLE hle).op).hom
    ((awayToSection (xa Ω 0) (xd Ω 0 p)).hom
     (xm Ω 0 p (xL m a p))))) :=
  fun p jp q' hjp hle hup=>by
   have h1:Ocd.ι.appTop.hom (q'.appTop.hom (toB (xL m a))) =
    jp.appTop.hom ((ΓSpecIso (.of (B p))).inv.hom
     (xL m a p)):=by
    rw[← w9 p,← CommRingCat.comp_apply,← comp_appTop,← hjp,comp_appTop,CommRingCat.comp_apply]
   rw[h1]
   have h2:jp=u≫(xg Ω 0).homOfLE hle≫(xu Ω 0 p).hom :=
    by rw[← assoc,hup,assoc,Iso.inv_hom_id,comp_id]
   rw[h2,comp_appTop,comp_appTop,CommRingCat.comp_apply,CommRingCat.comp_apply,uA];congr 1
   have hm:(xe Ω 0 p).topIso.inv ≫((xg Ω 0).homOfLE hle).appTop =
    (xg Ω 0).presheaf.map (homOfLE hle).op≫Ucd.topIso.inv:=by
    exact uL hle
   exact congrArg (fun φ=>CommRingCat.Hom.hom φ _) hm
 rw[map_mul,map_pow,uM d j₂ q₂ hj2 inf_le_right hu2,uM c j₁ q₁ hj1 inf_le_left hu1]
 have qfj:(((xg Ω 0).presheaf.map (homOfLE (inf_le_right:Ucd ≤ _)).op).hom
  ((awayToSection (xa Ω 0) (xd Ω 0 d)).hom (xm Ω 0 d (xL m a d)))) =
  (yo Ω 0 c d)^m * (((xg Ω 0).presheaf.map (homOfLE (inf_le_left:Ucd ≤ _)).op).hom
    ((awayToSection (xa Ω 0) (xd Ω 0 c)).hom
     (xm Ω 0 c (xL m a c)))) :=
  un Ω m a c d
 rw[qfj,map_mul,map_pow,map_mul,map_pow];congr 2;rw[z9]
 have hqj:yoneda.map (j₁ ≫ yf B c)≫eW =
  yoneda.map (j₂ ≫ yf B d)≫eW:=by
  rw[hj1,hj2,yoneda.map_comp,yoneda.map_comp,assoc,assoc,hq]
 refine (yS (xY Ω 0) e₀ hj1.symm hj2.symm _ hqj).trans ?_
 let Tcd:SpaceOver (yoneda.obj (xg Ω 0)):=⟨(Ucd:Scheme.{0}),yoneda.map Ucd.ι⟩
 let Oov:SpaceOver (yoneda.obj (xg Ω 0)) :=
  ⟨(Ocd:Scheme.{0}),yoneda.map (j₂ ≫ yf B d)≫eW⟩
 let uov:Oov⟶Tcd:=⟨u,by
  dsimp only[Tcd,Oov,eW]
  rw[← yoneda.map_comp,qaj,ky,yoneda.map_comp j₂ (yf B d),yoneda.map_comp j₂ (xp Ω 0 d),assoc,xX]⟩
 let ic:Tcd⟶⟨(xe Ω 0 c:Scheme.{0}),yoneda.map (xe Ω 0 c).ι⟩ :=
  ⟨(xg Ω 0).homOfLE inf_le_left,by
   dsimp only[Tcd];rw[← yoneda.map_comp,homOfLE_ι]⟩
 let id':Tcd⟶⟨(xe Ω 0 d:Scheme.{0}),yoneda.map (xe Ω 0 d).ι⟩ :=
  ⟨(xg Ω 0).homOfLE inf_le_right,by
   dsimp only[Tcd];rw[← yoneda.map_comp,homOfLE_ι]⟩
 rw[← vr Ω 0 c d]
 have htp:xn (xY Ω 0) (xk uov (xk id' (x2 Ω 0 d))) (xk uov (xk ic (x2 Ω 0 c))).1=uov.1.appTop.hom
   (xn (xY Ω 0) (xk id' (x2 Ω 0 d)) (xk ic (x2 Ω 0 c)).1):=y4 (xY Ω 0) uov _ _
 refine Eq.trans ?_ htp
 rw[xT,xT];dsimp only[x4]
 have qcb:xk (⟨j₂ ≫ yf B d,rfl⟩:Oov⟶⟨W,eW⟩) e₀ =
  xk (uov≫id') (x2 Ω 0 d):=by
  have qd7:yoneda.map j₂ ≫ g d=Oov.map:=by
   dsimp only[Oov,eW];rw[yoneda.map_comp j₂ (yf B d),assoc,xX]
  let k2a:Oov⟶⟨Spec (.of (B d)),g d⟩:=⟨j₂,qd7⟩
  let k2b:(⟨Spec (.of (B d)),g d⟩:SpaceOver (yoneda.obj (xg Ω 0)))⟶⟨W,eW⟩ :=
   ⟨yf B d,xX hX B g d⟩
  have h1:(⟨j₂ ≫ yf B d,rfl⟩:Oov⟶⟨W,eW⟩)=k2a≫k2b:=Subtype.ext rfl;rw[h1,← xT,zS];dsimp only[xM]
  rw[xT];congr 1;exact Subtype.ext hu2.symm
 have qbz:yoneda.map (j₁ ≫ yf B c)≫eW=Oov.map:=by
  dsimp only[Oov];rw[hj1,hj2,yoneda.map_comp,yoneda.map_comp,assoc,assoc,hq]
 have qcy:(xk (⟨j₁ ≫ yf B c,qbz⟩:Oov⟶⟨W,eW⟩) e₀).1 =
  (xk (uov≫ic) (x2 Ω 0 c)).1:=by
  have qdl:yoneda.map j₁ ≫ g c=Oov.map:=by
   rw[← xX hX B g c,← assoc, ← yoneda.map_comp j₁ (yf B c)];exact qbz
  let k1a:Oov⟶⟨Spec (.of (B c)),g c⟩:=⟨j₁,qdl⟩
  let k1b:(⟨Spec (.of (B c)),g c⟩:SpaceOver (yoneda.obj (xg Ω 0)))⟶⟨W,eW⟩ :=
   ⟨yf B c,xX hX B g c⟩
  have h1:(⟨j₁ ≫ yf B c,qbz⟩:Oov⟶⟨W,eW⟩)=k1a≫k1b:=Subtype.ext rfl;rw[h1,← xT,zS];dsimp only[xM]
  rw[xT];congr 2;exact Subtype.ext hu1.symm
 rw[qcb,qcy]
lemma kb (Ω:Type) [Field Ω] :
 IsBigOverField Ω (yoneda.map (x6 Ω 0)) (xY Ω 0):=by
 intro d hd
 have hd2:d=2:=by
  rw[qd Ω] at hd;exact Nat.cast_injective (WithBot.coe_injective hd.symm)
 subst hd2;refine ⟨1 / 4,by norm_num,1,fun m _ hm => ?_⟩
 let hX:=yP (xg Ω 0);let B:Fin 4→Type:=fun _=>MvPolynomial (Fin 2) Ω
 let g:∀ c:Fin 4,yoneda.obj (Spec (.of (B c)))⟶yoneda.obj (xg Ω 0) :=
  fun c=>yoneda.map (xp Ω 0 c)
 let eW:=yv hX B g
 have heW:IsSpaceEtaleCover eW:=ui hX B g (fun c=>z8 (xp Ω 0 c))
  (fun T t x=>by
   let ft:T⟶xg Ω 0:=yonedaEquiv t;have hft:yoneda.map ft=t:=xK t
   obtain ⟨c,hc⟩:=(mem_iSup (s:=xe Ω 0)
    (x:=ft.base x)).mp ((yp Ω 0).symm▸trivial)
   let V:=pullback ft (xp Ω 0 c)
   obtain ⟨z,hz1,_⟩:=Scheme.Pullback.exists_preimage_pullback (f:=ft) (g:=xp Ω 0 c) x
    ((xu Ω 0 c).hom.base ⟨ft.base x,hc⟩)
    (by
     have hch:(xu Ω 0 c).hom≫xp Ω 0 c =
      (xe Ω 0 c).ι:=hom_inv_id_assoc _ _
     exact (congrArg (fun k:(xe Ω 0 c:Scheme.{0})⟶xg Ω 0=>k.base ⟨ft.base x,hc⟩) hch).symm.trans
       (Scheme.Hom.comp_apply (xu Ω 0 c).hom (xp Ω 0 c) ⟨ft.base x,hc⟩))
   exact ⟨c,V,pullback.fst _ _,pullback.snd _ _,hft▸yt (of_hasPullback _ _),z,hz1⟩)
 let e₀:=vt hX (xY Ω 0) B g (xM Ω 0);let W:=Spec (.of (∀ c:Fin 4,B c))
 let M:=yB (xY Ω 0) eW heW e₀ m;refine ⟨M,z3 (xY Ω 0) eW heW e₀ m, ?_⟩
 let f₀:=yoneda.map (x6 Ω 0)
 let toB:(∀ c:Fin 4,B c) →+* Γ(W, ⊤) :=
  (ΓSpecIso (.of (∀ c:Fin 4,B c))).inv.hom
 have w9:∀ (c:Fin 4) (v:∀ j:Fin 4,B j),(yf B c).appTop.hom (toB v) =
   (ΓSpecIso (.of (B c))).inv.hom (v c):=fun c v=>by
  dsimp only[toB,yf];rw[← CommRingCat.comp_apply,← ΓSpecIso_inv_naturality];rfl
 have qaB:=fun a Q q₁ q₂ hq=>qD Ω m a Q q₁ q₂ hq
 let wv:(yy m → Ω)→GlobalSections Ω f₀ M:=fun a =>
  ud (xY Ω 0) eW heW e₀ m (toB (xL m a)) (qaB a)
 let ub:GlobalSections Ω f₀ M→Fin 4→MvPolynomial (Fin 2) Ω:=fun σ c =>
  (ΓSpecIso (.of (B c))).hom.hom (xD (xY Ω 0) eW heW e₀ (σ.1 ⟨Spec (.of (B c)),g c⟩) (xM Ω 0 c))
 let vu:GlobalSections Ω f₀ M →ₗ[Ω] (yy m → Ω) :=
  { toFun:=fun σ idx=>(ub σ 2).coeff (A4b.m2 idx.2.1 idx.1.1.1)
    map_add':=fun σ₁ σ₂=>funext fun idx=>by
     have hev:xD (xY Ω 0) eW heW e₀ ((σ₁ + σ₂).1 ⟨Spec (.of (B 2)),g 2⟩) (xM Ω 0 2) =
      xD (xY Ω 0) eW heW e₀ (σ₁.1 ⟨Spec (.of (B 2)),g 2⟩) (xM Ω 0 2) +
      xD (xY Ω 0) eW heW e₀ (σ₂.1 ⟨Spec (.of (B 2)),g 2⟩)
       (xM Ω 0 2):=by
      apply yr eW heW ⟨Spec (.of (B 2)),g 2⟩
      rw[map_add,xZ (xY Ω 0) eW heW e₀ (σ₁.1 _),xZ (xY Ω 0) eW heW e₀ (σ₂.1 _)]
      refine (xZ (xY Ω 0) eW heW e₀ ((σ₁ + σ₂).1 _) _).trans ?_
      exact mul_add _ (σ₁.1 _).1 (σ₂.1 _).1
     dsimp only[ub];rw[hev,map_add,MvPolynomial.coeff_add];rfl
    map_smul':=fun r σ=>funext fun idx=>by
     let T2:SpaceOver (yoneda.obj (xg Ω 0)):=⟨Spec (.of (B 2)),g 2⟩
     have hev:xD (xY Ω 0) eW heW e₀ ((r • σ).1 T2) (xM Ω 0 2) = fieldToSections Ω f₀ T2 r *
       xD (xY Ω 0) eW heW e₀ (σ.1 T2) (xM Ω 0 2):=by
      apply yr eW heW T2;rw[map_mul,xZ (xY Ω 0) eW heW e₀ (σ.1 T2)]
      refine (xZ (xY Ω 0) eW heW e₀ ((r • σ).1 T2) _).trans ?_
      have qaK:(xi eW heW T2).appTop.hom (fieldToSections Ω f₀ T2 r) =
       fieldToSections Ω f₀ ⟨xR eW heW T2,
        yoneda.map (xi eW heW T2)≫T2.map⟩ r:=by
       dsimp only[fieldToSections,RingHom.comp_apply];rw[← CommRingCat.comp_apply,← comp_appTop]
       have hmf:(xi eW heW T2)≫((T2.map≫f₀).app (op T2.dom) (𝟙 T2.dom)) =
        ((yoneda.map (xi eW heW T2)≫T2.map)≫f₀).app (op (xR eW heW T2)) (𝟙 (xR eW heW T2)):=by
        have hn:=congr_hom ((T2.map≫f₀).naturality (xi eW heW T2).op) (𝟙 T2.dom)
        exact hn.symm.trans (congrArg (f₀.app _) (congrArg (T2.map.app _) ((comp_id _).trans
          (id_comp _).symm)))
       rw[hmf]
      rw[qaK];exact mul_left_comm _ _ _
     have hstr:(ΓSpecIso (.of (B 2))).hom.hom (fieldToSections Ω f₀ T2 r) =
      MvPolynomial.C r:=by
      have hm:(T2.map≫f₀).app (op T2.dom) (𝟙 T2.dom) =
       Spec.map (ofHom (MvPolynomial.C : Ω →+* B 2)):=by
       apply yoneda.map_injective;refine (xK (T2.map≫f₀)).trans ?_;dsimp only[T2,g,f₀,xp]
       rw[← yoneda.map_comp,assoc,yn,inv_hom_id_assoc]
      dsimp only[fieldToSections,RingHom.comp_apply]
      rw[hm,← CommRingCat.comp_apply,← CommRingCat.comp_apply,
       ← Scheme.ΓSpecIso_inv_naturality_assoc,Iso.inv_hom_id];rfl
     dsimp only[ub,RingHom.id_apply,Pi.smul_apply,smul_eq_mul]
     rw[hev,map_mul,hstr,MvPolynomial.coeff_C_mul] }
 have qeN:LeftInverse vu wv:=fun a=>funext fun idx=>by
  change (ub (wv a) 2).coeff (A4b.m2 idx.2.1 idx.1.1.1)=a idx
  have hev:ub (wv a) 2=xL m a 2:=by
   dsimp only[ub,wv]
   let k2:(⟨Spec (.of (B 2)),g 2⟩:SpaceOver (yoneda.obj (xg Ω 0))) ⟶
    ⟨W,eW⟩:=⟨yf B 2,xX hX B g 2⟩
   have hn:=x3 (xY Ω 0) eW heW e₀ (ud (xY Ω 0) eW heW e₀ m (toB (xL m a)) (qaB a)) k2 e₀
   rw[zS,zP] at hn;rw[← hn,w9,← CommRingCat.comp_apply,Iso.inv_hom_id];rfl
  rw[hev,up]
 have qep:RightInverse vu wv:=fun σ=>by
  have htr:=uK (𝟙 (yoneda.obj (xg Ω 0))) (pullbackModIsoId (xY Ω 0)) eW heW e₀ m σ
  have qcX:ub σ = fun c =>(ΓSpecIso (.of (B c))).hom.hom (xD (xY Ω 0) eW heW e₀
     (σ.1 ⟨Spec (.of (B c)),g c ≫ 𝟙 _⟩)
     (xz (pullbackModIsoId (xY Ω 0)) _ (xM Ω 0 c))):=by
   funext c;dsimp only[ub];refine congrArg (ΓSpecIso (.of (B c))).hom.hom ?_
   let k:(⟨Spec (.of (B c)),g c ≫ 𝟙 _⟩:SpaceOver _)⟶⟨Spec (.of (B c)),g c⟩ :=
    ⟨𝟙 _,by rw[yoneda.map_id,id_comp,comp_id]⟩
   have hn:=x3 (xY Ω 0) eW heW e₀ σ k (xM Ω 0 c);rw[id_appTop] at hn;refine hn.trans ?_;congr 1
  obtain ⟨h01,h23,h02⟩:=ux Ω 0 m (ub σ) (fun c d=>by
   change (if _:d=c then _ else _) = _ * (if _:c=c then _ else _);rw[dif_pos rfl];split_ifs with hcd
   · subst hcd;rw[uI,one_pow,one_mul]
   · rw[qcX];exact htr c d)
  have qaG:ub σ = xL m (vu σ) :=uE m (ub σ) h01 h23
    (by simpa only[map_zero,neg_zero,zero_mul,zero_sub] using h02)
  have qfb:xD (xY Ω 0) eW heW e₀ (σ.1 ⟨W,eW⟩) e₀ =
   toB (xL m (vu σ)):=by
   apply (ΓSpecIso (.of (∀ c:Fin 4,B c))).commRingCatIsoToRingEquiv.injective;funext c
   have qcO:∀ x : Γ(W, ⊤),((ΓSpecIso (.of (∀ j:Fin 4,B j))).hom.hom x) c =
     (ΓSpecIso (.of (B c))).hom.hom ((yf B c).appTop.hom x) :=
    fun x=>by
     obtain ⟨v,rfl⟩:∃ v,toB v=x :=⟨(ΓSpecIso (.of (∀ j:Fin 4,B j))).hom.hom x,by
       dsimp only[toB];rw[← CommRingCat.comp_apply,Iso.hom_inv_id];rfl⟩
     rw[w9];dsimp only[toB]
     rw[← CommRingCat.comp_apply,← CommRingCat.comp_apply,Iso.inv_hom_id,Iso.inv_hom_id];rfl
   change (ΓSpecIso (.of (∀ j:Fin 4,B j))).hom.hom _ c=(ΓSpecIso (.of (∀ j:Fin 4,B j))).hom.hom _ c
   rw[qcO,qcO,w9]
   let kc:(⟨Spec (.of (B c)),g c⟩:SpaceOver _)⟶⟨W,eW⟩ :=
    ⟨yf B c,xX hX B g c⟩
   have hn:=x3 (xY Ω 0) eW heW e₀ σ kc e₀;rw[zS] at hn;rw[hn];change ub σ c = _
   rw[qaG,← CommRingCat.comp_apply,Iso.inv_hom_id];rfl
  have qdJ:(wv (vu σ)).1 ⟨W,eW⟩ = σ.1 ⟨W,eW⟩:=by
   apply Subtype.ext;have h1:=xZ (xY Ω 0) eW heW e₀ ((wv (vu σ)).1 ⟨W,eW⟩) e₀
   have h2:=xZ (xY Ω 0) eW heW e₀ (σ.1 ⟨W,eW⟩) e₀;rw[zP,← qfb,h2] at h1
   let OW:SpaceOver (yoneda.obj (xg Ω 0)) :=
    ⟨xR eW heW ⟨W,eW⟩,yoneda.map (xi eW heW ⟨W,eW⟩)≫eW⟩
   have hu:IsUnit ((xn (xY Ω 0) (xk (⟨xi eW heW ⟨W,eW⟩,rfl⟩:OW⟶⟨W,eW⟩) e₀) (xk (⟨xr eW heW ⟨W,eW⟩,
     (xj eW heW ⟨W,eW⟩).w.symm⟩:OW⟶⟨W,eW⟩) e₀).1)^m) :=
    (q2 (xY Ω 0) _ _).isUnit.pow m
   exact hu.mul_left_cancel h1.symm
  apply Subtype.ext;funext T;apply Subtype.ext
  have qaK:∀ τ:GlobalSections Ω f₀ M,(τ.1 T).1=(xr eW heW T).appTop.hom
    (xD (xY Ω 0) eW heW e₀ (τ.1 ⟨W,eW⟩) e₀):=fun τ=>by
   let PT:SpaceOver _:=⟨xR eW heW T,yoneda.map (xi eW heW T)≫T.map⟩;let pT:PT⟶T:=⟨xi eW heW T,rfl⟩
   let qT:PT⟶⟨W,eW⟩:=⟨xr eW heW T,(xj eW heW T).w.symm⟩;have hn:=x3 (xY Ω 0) eW heW e₀ τ qT e₀
   rw[hn];apply yr eW heW PT;have hs:=xZ (xY Ω 0) eW heW e₀ (τ.1 PT) (xk qT e₀);rw[hs,xT]
   have hτp:(τ.1 PT).1=(xy eW heW pT).appTop.hom (τ.1 T).1 :=(congrArg Subtype.val (τ.2 pT)).symm
   rw[hτp]
   have hhh:xy eW heW pT≫xi eW heW T =
    (xi eW heW PT)≫xi eW heW T:=by
    rw[xJ]
   have qfw:=(τ.1 T).2 _ (xy eW heW pT) (xi eW heW PT) hhh;refine qfw.trans ?_;congr 2
   have ku:yoneda.map (xi eW heW PT≫qT.1)≫eW = (⟨xR eW heW PT,
     yoneda.map (xi eW heW PT)≫PT.map⟩:SpaceOver _).map:=by
    rw[yoneda.map_comp,assoc,qT.2]
   dsimp only[x4];rw[← yU (xY Ω 0) ku,xT]
   have ha:reindexMor ku≫(⟨xi eW heW PT,rfl⟩≫qT) =
    ⟨xi eW heW PT≫xr eW heW T,rfl⟩ :=
    Subtype.ext (id_comp _)
   have qaH:yoneda.map (xy eW heW pT≫xr eW heW T)≫eW =
    yoneda.map (xi eW heW PT≫qT.1)≫eW:=by
    rw[yoneda.map_comp,assoc,← (xj eW heW T).w, ← assoc,← yoneda.map_comp,hhh,yoneda.map_comp,assoc,
     yoneda.map_comp,assoc,qT.2]
   have hb:(xY Ω 0).presheaf.map (reindexMor ku).op ((xY Ω 0).presheaf.map
     (op (⟨xr eW heW PT,(xj eW heW PT).w.symm⟩:(⟨xR eW heW PT,yoneda.map (xi eW heW
       PT)≫PT.map⟩:SpaceOver _)⟶⟨W,eW⟩)) e₀.1) =
    (xY Ω 0).presheaf.map
     (op (⟨xy eW heW pT≫xr eW heW T,qaH⟩:(⟨xR eW heW PT,yoneda.map (xi eW heW PT≫qT.1)≫eW⟩:SpaceOver
       _)⟶⟨W,eW⟩)) e₀.1:=by
    rw[← map_comp_apply]
    exact congrArg (fun u=>(xY Ω 0).presheaf.map u e₀.1) (congrArg Quiver.Hom.op (Subtype.ext
      ((id_comp _).trans (yd eW heW pT).symm)))
   rw[ha];exact congrArg (xn (xY Ω 0) _) hb.symm
  rw[qaK (wv (vu σ)),qaK σ,qdJ]
 let eqv:GlobalSections Ω f₀ M ≃ₗ[Ω] (yy m → Ω) :=
  LinearEquiv.ofBijective vu ⟨RightInverse.injective qep,LeftInverse.surjective qeN⟩
 have hfin:finrank Ω (GlobalSections Ω f₀ M)=Fintype.card (yy m):=by
  rw[eqv.finrank_eq,Module.finrank_pi]
 rw[hfin,qv];exact vY m
def xP {X₁ X₂:Scheme.{0}ᵒᵖ ⥤ Type} (e:X₁ ≅ X₂) :
 SpaceOver X₂ ⥤ SpaceOver X₁ where
 obj U:=⟨U.dom,U.map≫e.inv⟩
 map g:=⟨g.1,by rw[← assoc,g.2]⟩
noncomputable def zn {X₁ X₂:Scheme.{0}ᵒᵖ ⥤ Type} (e:X₁ ≅ X₂)
 (M:SpaceModule X₁):SpaceModule X₂ where
 presheaf:=(xP e).op ⋙ M.presheaf
 isSheaf:=yO _ fun T R ⟨hRet,hRsurj⟩ x hx=>by
  let pb:=xP e
  let R₁:Presieve (pb.obj T):=fun V g =>
   ∃ (Y:SpaceOver X₂) (k:Y⟶T),R k∧∃ hdom:Y.dom=V.dom,
    V.map=yoneda.map (eqToHom hdom.symm)≫Y.map≫e.inv ∧
    eqToHom hdom.symm≫k.1=g.1
  have hR₁:Sieve.generate R₁ ∈ spaceBigEtaleTopology X₁ (pb.obj T) :=
   Precoverage.generate_mem_toGrothendieck
    ⟨fun _ _ ⟨_,k,hk,hdom,_,hg⟩=>by
     have qc9:∀ {A B C:Scheme.{0}} (h:A=B) (f:B⟶C),Etale f→Etale (eqToHom h≫f):=by
      rintro A _ C rfl f hf;rwa[eqToHom_refl,id_comp]
     rw[← hg];exact qc9 hdom.symm k.1 (hRet k hk),
     fun z=>by
      obtain ⟨Y,k,hk,y,hy⟩:=hRsurj z
      exact ⟨pb.obj Y,pb.map k,⟨Y,k,hk,rfl,by exact ((congrArg (· ≫ _) (yoneda.map_id _)).trans
        (id_comp _)).symm,
       id_comp _⟩,y,hy⟩⟩
  have hsh:=(Presieve.isSheafFor_iff_generate R₁).mpr (((yT _ M.presheaf).mp M.isSheaf) _ hR₁)
  let fam:Presieve.FamilyOfElements (M.presheaf ⋙ forget AddCommGrpCat.{0}) R₁ :=
   fun V _ hg=>M.presheaf.map (Quiver.Hom.op (⟨eqToHom hg.choose_spec.choose_spec.2.choose.symm,
     hg.choose_spec.choose_spec.2.choose_spec.1.symm⟩:V⟶pb.obj hg.choose))
    (x hg.choose_spec.choose hg.choose_spec.choose_spec.1)
  have qaG:∀ {V:SpaceOver X₁} {g:V⟶pb.obj T} (hg:R₁ g)
   (Y:SpaceOver X₂) (k:Y⟶T) (hk:R k) (hdom:Y.dom=V.dom)
   (hmap:V.map=yoneda.map (eqToHom hdom.symm)≫Y.map≫e.inv)
   (hgk:eqToHom hdom.symm≫k.1=g.1),
   fam g hg=M.presheaf.map (Quiver.Hom.op (⟨eqToHom hdom.symm,hmap.symm⟩:V⟶pb.obj Y)) (x k hk):=by
   intro V g hg Y k hk hdom hmap hgk;let Y':=hg.choose;let k':=hg.choose_spec.choose
   let hk':=hg.choose_spec.choose_spec.1;let qcE:=hg.choose_spec.choose_spec.2.choose
   let qcJ:=hg.choose_spec.choose_spec.2.choose_spec.1
   let hgk':=hg.choose_spec.choose_spec.2.choose_spec.2;let V₂:SpaceOver X₂:=⟨V.dom,V.map≫e.hom⟩
   let j':V₂ ⟶ Y':=⟨eqToHom qcE.symm,by
    have h:=congrArg (· ≫ e.hom) qcJ;simpa only[assoc,Iso.inv_hom_id,comp_id] using h.symm⟩
   let j:V₂ ⟶ Y:=⟨eqToHom hdom.symm,by
    have h:=congrArg (· ≫ e.hom) hmap;simpa only[assoc,Iso.inv_hom_id,comp_id] using h.symm⟩
   have hxc:M.presheaf.map (pb.map j').op (x k' hk') =
    M.presheaf.map (pb.map j).op (x k hk) :=
    hx j' j hk' hk (Subtype.ext (hgk'.trans hgk.symm))
   have hrV:(pb.obj V₂).map=V.map:=by
    dsimp only[pb,xP,V₂];rw[assoc,Iso.hom_inv_id,comp_id]
   have h1:M.presheaf.map (reindexMor hrV).op
    (M.presheaf.map (Quiver.Hom.op (⟨eqToHom qcE.symm,qcJ.symm⟩:V⟶pb.obj Y')) (x k' hk')) =
    M.presheaf.map (pb.map j').op (x k' hk') :=
    (map_comp_apply M.presheaf _ _ _).symm.trans
     (congrArg (fun u:pb.obj V₂ ⟶ pb.obj Y'=>M.presheaf.map u.op (x k' hk'))
      (Subtype.ext (id_comp _)))
   have h2:M.presheaf.map (reindexMor hrV).op
    (M.presheaf.map (Quiver.Hom.op (⟨eqToHom hdom.symm,hmap.symm⟩:V⟶pb.obj Y)) (x k hk)) =
    M.presheaf.map (pb.map j).op (x k hk) :=
    (map_comp_apply M.presheaf _ _ _).symm.trans
     (congrArg (fun u:pb.obj V₂ ⟶ pb.obj Y=>M.presheaf.map u.op (x k hk)) (Subtype.ext (id_comp _)))
   exact (reindexEquiv M hrV).injective (h1.trans (hxc.trans h2.symm))
  obtain ⟨s,hs,yz⟩:=hsh fam (fun _ _ Z l₁ l₂ _ _ hg₁ hg₂ heq=>by
   obtain ⟨Y₁,k₁,hk₁,hd₁,hm₁,hgk₁⟩:=hg₁;obtain ⟨Y₂,k₂,hk₂,hd₂,hm₂,hgk₂⟩:=hg₂
   rw[qaG _ Y₁ k₁ hk₁ hd₁ hm₁ hgk₁,qaG _ Y₂ k₂ hk₂ hd₂ hm₂ hgk₂]
   let m₁:Z⟶pb.obj Y₁:=l₁ ≫ ⟨eqToHom hd₁.symm,hm₁.symm⟩
   let m₂:Z⟶pb.obj Y₂:=l₂ ≫ ⟨eqToHom hd₂.symm,hm₂.symm⟩
   refine (map_comp_apply M.presheaf _ l₁.op (x k₁ hk₁)).symm.trans
    (Eq.trans ?_ (map_comp_apply M.presheaf _ l₂.op (x k₂ hk₂)))
   let Z₂:SpaceOver X₂:=⟨Z.dom,Z.map≫e.hom⟩
   let j₁:Z₂ ⟶ Y₁:=⟨m₁.1,by
    have h:=congrArg (· ≫ e.hom) m₁.2;simpa only[pb,xP,assoc,Iso.inv_hom_id,comp_id] using h⟩
   let j₂:Z₂ ⟶ Y₂:=⟨m₂.1,by
    have h:=congrArg (· ≫ e.hom) m₂.2;simpa only[pb,xP,assoc,Iso.inv_hom_id,comp_id] using h⟩
   have hxc:M.presheaf.map (pb.map j₁).op (x k₁ hk₁) =
    M.presheaf.map (pb.map j₂).op (x k₂ hk₂) :=
    hx j₁ j₂ hk₁ hk₂ (Subtype.ext (by
     change (l₁.1≫eqToHom hd₁.symm)≫k₁.1=(l₂.1≫eqToHom hd₂.symm)≫k₂.1;rw[assoc,hgk₁,assoc,hgk₂]
     exact congrArg Subtype.val heq))
   have hrZ:(pb.obj Z₂).map=Z.map:=by
    dsimp only[pb,xP,Z₂];rw[assoc,Iso.hom_inv_id,comp_id]
   have h1:M.presheaf.map (reindexMor hrZ).op (M.presheaf.map m₁.op (x k₁ hk₁)) =
    M.presheaf.map (pb.map j₁).op (x k₁ hk₁) :=
    (map_comp_apply M.presheaf _ _ _).symm.trans
     (congrArg (fun u:pb.obj Z₂ ⟶ pb.obj Y₁=>M.presheaf.map u.op (x k₁ hk₁))
      (Subtype.ext (id_comp _)))
   have h2:M.presheaf.map (reindexMor hrZ).op (M.presheaf.map m₂.op (x k₂ hk₂)) =
    M.presheaf.map (pb.map j₂).op (x k₂ hk₂) :=
    (map_comp_apply M.presheaf _ _ _).symm.trans
     (congrArg (fun u:pb.obj Z₂ ⟶ pb.obj Y₂=>M.presheaf.map u.op (x k₂ hk₂))
      (Subtype.ext (id_comp _)))
   exact (reindexEquiv M hrZ).injective (h1.trans (hxc.trans h2.symm)))
  refine ⟨s,fun Y k hk => ?_,fun s' hs'=>yz s' fun V g hg => ?_⟩
  · have hg:R₁ (pb.map k):=⟨Y,k,hk,rfl,by exact ((congrArg (· ≫ _) (yoneda.map_id _)).trans (id_comp
     _)).symm,id_comp _⟩
    refine (hs (pb.map k) hg).trans ((qaG hg Y k hk rfl (by exact ((congrArg (· ≫ _) (yoneda.map_id
      _)).trans (id_comp _)).symm) (id_comp _)).trans ?_)
    have hid:(⟨eqToHom (rfl:Y.dom=Y.dom),by
     change yoneda.map (𝟙 Y.dom) ≫ _ = _;rw[yoneda.map_id];exact id_comp _⟩:pb.obj Y⟶pb.obj Y) = 𝟙
       (pb.obj Y):=Subtype.ext rfl
    rw[hid,op_id,M.presheaf.map_id];rfl
  · obtain ⟨Y,k,hk,hdom,hmap,hgk⟩:=hg
    rw[qaG _ Y k hk hdom hmap hgk,← hs' k hk];let u0:V⟶pb.obj Y:=⟨eqToHom hdom.symm,hmap.symm⟩
    exact ((map_comp_apply M.presheaf (pb.map k).op u0.op s').symm.trans
     (congrArg (fun u:V⟶pb.obj T=>M.presheaf.map u.op s') (Subtype.ext hgk))).symm
 smul U:=M.smul ((xP e).obj U)
 map_smul g r s:=M.map_smul ((xP e).map g) r s
lemma wk (Ω:Type) [Field Ω] {X₁ X₂:Scheme.{0}ᵒᵖ ⥤ Type}
 (e:X₁ ≅ X₂) (f₁:X₁ ⟶ yoneda.obj (Spec (.of Ω))) (f₂:X₂ ⟶ yoneda.obj (Spec (.of Ω)))
 (hf:e.hom≫f₂ = f₁) (L₁:SpaceModule X₁) (L₂:SpaceModule X₂)
 (eL:PullbackModIso e.hom L₁ L₂) (hbig:IsBigOverField Ω f₁ L₁) :
 IsBigOverField Ω f₂ L₂:=by
 intro d hd
 have hdim:spaceKrullDim X₁ = spaceKrullDim X₂:=by
  have hle:∀ {A B:Scheme.{0}ᵒᵖ ⥤ Type} (α:A≅B),
   spaceKrullDim A≤spaceKrullDim B:=fun {A B} α =>
   iSup_le fun ⟨V,hV⟩=>by
    let V':{W:SpaceOver B // IsSpaceEtale W.map} :=
     ⟨⟨V.dom,V.map ≫ α.hom⟩,fun T t=>by
      obtain ⟨U,p,q,hpb,het⟩:=hV T (t ≫ α.inv)
      refine ⟨U,p,q,⟨⟨by rw[← assoc,← hpb.w,assoc,assoc,
       Iso.inv_hom_id,comp_id]⟩,⟨PullbackCone.IsLimit.mk _
       (fun s=>hpb.lift s.fst s.snd (by
        have:=congrArg (· ≫ α.inv) s.condition
        simpa only[assoc,Iso.hom_inv_id,comp_id] using this))
       (fun _=>lift_fst _ _ _ _)
       (fun _=>lift_snd _ _ _ _)
       (fun _ m h1 h2=>hpb.hom_ext (h1.trans (lift_fst _ _ _ _).symm)
        (h2.trans (lift_snd _ _ _ _).symm))⟩⟩,het⟩⟩
    exact le_iSup (fun w:{W:SpaceOver B // IsSpaceEtale W.map} =>topologicalKrullDim w.1.dom) V'
  exact le_antisymm (hle e) (hle e.symm)
 obtain ⟨c,hc,N,hN⟩:=hbig d (hdim.trans hd);refine ⟨c,hc,N,fun m hmN hm1 => ?_⟩
 obtain ⟨M₁,⟨μ₁,hμ₁,huniv₁⟩,hfin⟩:=hN m hmN hm1;let pb:SpaceOver X₂ ⥤ SpaceOver X₁:=xP e
 let M₂:SpaceModule X₂:=zn e M₁
 let eqL:∀ U:SpaceOver X₂,L₂.presheaf.obj (op U) ≃+ L₁.presheaf.obj (op (pb.obj U)) :=
  fun U =>
   (reindexEquiv L₂ (show (pb.obj U).map≫e.hom=U.map by
    dsimp only[pb,xP];rw[assoc,Iso.inv_hom_id,comp_id])).trans
    (eL.1 (pb.obj U)).symm
 have qa2:∀ {U V:SpaceOver X₂} (g:U⟶V) (a:L₂.presheaf.obj (op V)),
  L₁.presheaf.map (pb.map g).op (eqL V a)=eqL U (L₂.presheaf.map g.op a):=fun {U V} g a=>by
  apply (eL.1 (pb.obj U)).injective;rw[eL.2.1 (pb.map g)]
  let rU:(⟨(pb.obj U).dom,(pb.obj U).map≫e.hom⟩:SpaceOver X₂)⟶U :=
   reindexMor (show (pb.obj U).map≫e.hom=U.map by dsimp only[pb,xP];rw[assoc,Iso.inv_hom_id,
                                                   comp_id])
  let rV0:(⟨(pb.obj V).dom,(pb.obj V).map≫e.hom⟩:SpaceOver X₂)⟶V :=
   reindexMor (show (pb.obj V).map≫e.hom=V.map by dsimp only[pb,xP];rw[assoc,Iso.inv_hom_id,
                                                   comp_id])
  let g':(⟨(pb.obj U).dom,(pb.obj U).map≫e.hom⟩:SpaceOver X₂) ⟶
   ⟨(pb.obj V).dom,(pb.obj V).map≫e.hom⟩ :=
   ⟨g.1,by dsimp only[pb,xP];rw[← assoc,← assoc,g.2]⟩
  have h1:eL.1 (pb.obj V) (eqL V a)=L₂.presheaf.map rV0.op a:=AddEquiv.apply_symm_apply _ _
  have h2:eL.1 (pb.obj U) (eqL U (L₂.presheaf.map g.op a))=L₂.presheaf.map rU.op (L₂.presheaf.map
    g.op a):=AddEquiv.apply_symm_apply _ _
  rw[h1,h2]
  exact (map_comp_apply L₂.presheaf rV0.op g'.op a).symm.trans
   (Eq.trans (congrArg (fun u=>L₂.presheaf.map u a)
    (congrArg Quiver.Hom.op (Subtype.ext ((comp_id g.1).trans (id_comp g.1).symm))))
    (map_comp_apply L₂.presheaf g.op rU.op a))
 have qaE:∀ (U:SpaceOver X₂) (r : Γ(U.dom, ⊤)) (a:L₂.presheaf.obj (op U)),
  eqL U (L₂.smul U r a)=L₁.smul (pb.obj U) r (eqL U a):=fun U r a=>by
  apply (eL.1 (pb.obj U)).injective;dsimp only[eqL,AddEquiv.trans_apply]
  refine (AddEquiv.apply_symm_apply _ _).trans (Eq.trans ?_ (eL.2.2 (pb.obj U) r _).symm)
  have haa:(eL.1 (pb.obj U)) (eqL U a)=(reindexEquiv L₂ (show (pb.obj U).map≫e.hom=U.map by
    dsimp only[pb,xP];rw[assoc,Iso.inv_hom_id,comp_id])) a :=
   AddEquiv.apply_symm_apply (eL.1 (pb.obj U)) _
  rw[haa];exact (L₂.map_smul (reindexMor _) r a).trans (by congr 1)
 let μ₂:∀ U:SpaceOver X₂,(Fin m→L₂.presheaf.obj (op U))→M₂.presheaf.obj (op U) :=
  fun U v => μ₁ (pb.obj U) (fun i=>eqL U (v i))
 have hM₂:IsTensorPower L₂ m M₂:=by
  refine ⟨μ₂,⟨fun g v=>(hμ₁.1 (pb.map g) _).trans (congrArg (μ₁ _) (funext fun i=>qa2 g (v i))),
   fun U v i a b=>by
    have hup:∀ c,(fun j=>eqL U (Function.update v i c j)) =
     Function.update (fun j=>eqL U (v j)) i (eqL U c):=fun c =>
     funext fun j=>by by_cases h:j=i <;> [subst h;skip] <;> simp[*]
    dsimp only[μ₂];rw[hup,hup,hup,map_add];exact hμ₁.2.1 (pb.obj U) _ i _ _,
   fun U v i r a=>by
    have hup:∀ c,(fun j=>eqL U (Function.update v i c j)) =
     Function.update (fun j=>eqL U (v j)) i (eqL U c):=fun c =>
     funext fun j=>by by_cases h:j=i <;> [subst h;skip] <;> simp[*]
    dsimp only[μ₂];rw[hup,qaE];exact (hμ₁.2.2 (pb.obj U) _ i r _).trans (congrArg (fun w=>M₁.smul _
      r (μ₁ _ w)) (hup _).symm)⟩,
   fun N ν hν => ?_⟩
  let pf:SpaceOver X₁ ⥤ SpaceOver X₂:=xP e.symm;let N₁:SpaceModule X₁:=zn e.symm N
  let ν₁:∀ V:SpaceOver X₁,(Fin m→L₁.presheaf.obj (op V))→N₁.presheaf.obj (op V) :=
   fun V v => ν (pf.obj V) (fun i=>eL.1 V (v i))
  have hν₁:IsMultilinearModMap L₁ m N₁ ν₁ :=⟨fun g v=>(hν.1 (pf.map g) _).trans
    (congrArg (ν _) (funext fun i=>eL.2.1 g (v i))).symm,
    fun V v i a b=>by
     have hup:∀ c,(fun j=>eL.1 V (Function.update v i c j)) =
      Function.update (fun j=>eL.1 V (v j)) i (eL.1 V c):=fun c =>
      funext fun j=>by by_cases h:j=i <;> [subst h;skip] <;> simp[*]
     dsimp only[ν₁];rw[hup,hup,hup,map_add];exact hν.2.1 (pf.obj V) _ i _ _,
    fun V v i r a=>by
     have hup:∀ c,(fun j=>eL.1 V (Function.update v i c j)) =
      Function.update (fun j=>eL.1 V (v j)) i (eL.1 V c):=fun c =>
      funext fun j=>by by_cases h:j=i <;> [subst h;skip] <;> simp[*]
     dsimp only[ν₁];rw[hup,eL.2.2];exact (hν.2.2 (pf.obj V) _ i r _).trans (congrArg (fun w=>N.smul
       _ r (ν _ w)) (hup _).symm)⟩
  obtain ⟨φ₁,hφ₁,yz₁⟩:=huniv₁ N₁ ν₁ hν₁
  let rN:∀ U:SpaceOver X₂,U⟶pf.obj (pb.obj U):=fun U =>
   reindexMor (show (U.map≫e.inv)≫e.hom=U.map by
    rw[assoc,Iso.inv_hom_id,comp_id]).symm
  let φ₂:M₂ ⟶ N :=
   ⟨{ app:=fun U => φ₁.1.app (op (pb.obj U.unop))≫N.presheaf.map (rN U.unop).op
      naturality:=fun {U₁ U₂} k=>by
       ext s;dsimp only[CategoryStruct.comp,AddCommGrpCat.hom_comp,Function.comp_apply]
       have hn:=congr_hom (φ₁.1.naturality (pb.map k.unop).op) s;dsimp only at hn
       refine (congrArg (N.presheaf.map (rN U₂.unop).op) hn).trans ?_
       refine (map_comp_apply N.presheaf (pf.map (pb.map k.unop)).op (rN U₂.unop).op _).symm.trans
        (Eq.trans ?_ (map_comp_apply N.presheaf (rN U₁.unop).op k _))
       exact congrArg (fun u=>N.presheaf.map u _) (congrArg Quiver.Hom.op (Subtype.ext
         ((id_comp k.unop.1).trans (comp_id k.unop.1).symm))) },
    fun U r s=>by
     dsimp only[AddCommGrpCat.hom_comp,Function.comp_apply]
     refine (congrArg (N.presheaf.map (rN U).op) (φ₁.2 (pb.obj U) r s)).trans ((N.map_smul (rN U) r
       _).trans (by
      change N.smul U (CommRingCat.Hom.hom (Scheme.Hom.appTop (𝟙 U.dom)) r) _ =
        _;rw[id_appTop];rfl))⟩
  refine ⟨φ₂,fun U v => ?_,fun ψ hψ=>Subtype.ext (NatTrans.ext (funext fun U => ?_))⟩
  · dsimp only[φ₂,AddCommGrpCat.hom_comp,Function.comp_apply, μ₂]
    refine (congrArg (N.presheaf.map (rN U).op) (hφ₁ (pb.obj U) _)).trans ?_;dsimp only[ν₁]
    refine (hν.1 (rN U) _).trans ?_;congr 1;funext i
    let rm:(⟨(pb.obj U).dom,(pb.obj U).map≫e.hom⟩:SpaceOver X₂)⟶U :=
     reindexMor (show (pb.obj U).map≫e.hom=U.map by
      dsimp only[pb,xP];rw[assoc,Iso.inv_hom_id,comp_id])
    have haa:eL.1 (pb.obj U) (eqL U (v i))=L₂.presheaf.map rm.op (v i):=AddEquiv.apply_symm_apply _
      _
    rw[haa];refine (map_comp_apply L₂.presheaf rm.op (rN U).op (v i)).symm.trans ?_
    have hid:rN U≫rm = 𝟙 U:=Subtype.ext (id_comp _);have hop:rm.op≫(rN U).op=(rN U≫rm).op:=rfl
    rw[hop,hid,op_id,L₂.presheaf.map_id];rfl
  · let rV:∀ V:SpaceOver X₁,pb.obj (pf.obj V)⟶V:=fun V =>
     reindexMor (show (pf.obj V).map≫e.inv=V.map by
      dsimp only[pf,xP,Iso.symm_inv];rw[assoc,Iso.hom_inv_id,comp_id])
    let ψ₁:M₁ ⟶ N₁ :=
     ⟨{ app:=fun V=>M₁.presheaf.map (rV V.unop).op ≫ ψ.1.app (op (pf.obj V.unop))
        naturality:=fun {V₁ V₂} k=>by
         ext s
         have hn:=congr_hom (ψ.1.naturality (pf.map k.unop).op) (M₁.presheaf.map (rV V₁.unop).op s)
         refine Eq.trans ?_ hn
         change (ψ.1.app (op (pf.obj V₂.unop))) ((M₁.presheaf.map (rV V₂.unop).op) ((M₁.presheaf.map
           k) s)) =
          (ψ.1.app (op (pf.obj V₂.unop))) ((M₁.presheaf.map (pb.map (pf.map k.unop)).op)
            ((M₁.presheaf.map (rV V₁.unop).op) s))
         congr 1;rw[← map_comp_apply,← map_comp_apply]
         exact congrArg (fun u=>M₁.presheaf.map u s) (congrArg Quiver.Hom.op (Subtype.ext
           ((id_comp k.unop.1).trans (comp_id k.unop.1).symm))) },
      fun V r s=>by
       change (ψ.1.app (op (pf.obj V))) ((M₁.presheaf.map (rV V).op) (M₁.smul V r s)) = _
       refine (congrArg (ψ.1.app (op (pf.obj V))) ((M₁.map_smul (rV V) r s).trans (by congr
         1))).trans (ψ.2 (pf.obj V) r _)⟩
    have hψ₁ : ψ₁ = φ₁:=yz₁ ψ₁ fun V v=>by
     change (ψ.1.app (op (pf.obj V))) ((M₁.presheaf.map (rV V).op) (μ₁ V v)) = ν₁ V v
     rw[hμ₁.1 (rV V)]
     have qe6:(fun i=>L₁.presheaf.map (rV V).op (v i)) =
      (fun i=>eqL (pf.obj V) (eL.1 V (v i))):=funext fun i=>by
      apply (eL.1 (pb.obj (pf.obj V))).injective;rw[eL.2.1 (rV V)]
      have haa:(eL.1 (pb.obj (pf.obj V))) (eqL (pf.obj V) (eL.1 V (v i))) =
       (reindexEquiv L₂ (show (pb.obj (pf.obj V)).map≫e.hom=(pf.obj V).map by
        dsimp only[pb,xP];rw[assoc,Iso.inv_hom_id,comp_id]))
        (eL.1 V (v i)):=AddEquiv.apply_symm_apply _ _
      rw[haa]
      exact congrArg (fun u:(⟨(pb.obj (pf.obj V)).dom,(pb.obj (pf.obj V)).map≫e.hom⟩:SpaceOver
        X₂)⟶pf.obj V=>L₂.presheaf.map u.op (eL.1 V (v i))) (Subtype.ext rfl)
     rw[qe6];exact hψ (pf.obj V) (fun i=>eL.1 V (v i))
    ext s;symm;rw[show φ₂.1.app U = φ₁.1.app (op (pb.obj U.unop))≫N.presheaf.map (rN U.unop).op from
      rfl,← hψ₁]
    change (N.presheaf.map (rN U.unop).op) ((ψ.1.app (op (pf.obj (pb.obj U.unop))))
      ((M₁.presheaf.map (rV (pb.obj U.unop)).op) s))=(ψ.1.app U) s
    have hn:=(congr_hom (ψ.1.naturality (rN U.unop).op)
     (M₁.presheaf.map (rV (pb.obj U.unop)).op s)).symm
    refine hn.trans ?_
    change (ψ.1.app U) ((M₁.presheaf.map (pb.map (rN U.unop)).op) ((M₁.presheaf.map (rV (pb.obj
      U.unop)).op) s))=(ψ.1.app U) s
    congr 1;refine (map_comp_apply _ _ _ _).symm.trans ?_
    have hid:(rV (pb.obj U.unop)).op≫(pb.map (rN U.unop)).op = 𝟙 (op (pb.obj U.unop)) :=
     op_comp.symm.trans (congrArg Quiver.Hom.op (Subtype.ext (id_comp _)))
    rw[hid,M₁.presheaf.map_id];rfl
 refine ⟨M₂,hM₂,hfin.trans_eq ?_⟩
 let geqv:GlobalSections Ω f₁ M₁ ≃ₗ[Ω] GlobalSections Ω f₂ M₂ :=
  { toFun:=fun σ=>⟨fun U => σ.1 (pb.obj U),fun g => σ.2 (pb.map g)⟩
    invFun:=fun τ =>⟨fun V=>M₁.presheaf.map (Quiver.Hom.op (reindexMor
      (show (V.map≫e.hom)≫e.inv=V.map by
       rw[assoc,Iso.hom_inv_id,comp_id]).symm))
      (τ.1 ⟨V.dom,V.map≫e.hom⟩),
      fun {V₁ V₂} g=>by
       have hτ := τ.2 (⟨g.1,by rw[← assoc,g.2]⟩ :
        (⟨V₁.dom,V₁.map≫e.hom⟩:SpaceOver X₂)⟶⟨V₂.dom,V₂.map≫e.hom⟩)
       dsimp only;rw[← hτ];refine (map_comp_apply M₁.presheaf _ _ _).symm.trans (Eq.trans ?_
         (map_comp_apply M₁.presheaf _ _ _))
       exact congrArg (fun u=>M₁.presheaf.map u _) (congrArg Quiver.Hom.op (Subtype.ext
         ((id_comp g.1).trans (comp_id g.1).symm)))⟩
    left_inv:=fun σ=>Subtype.ext (funext fun V => σ.2 _)
    right_inv:=fun τ=>Subtype.ext (funext fun U=>by
     have hue:(pb.obj U).map≫e.hom=U.map:=by
      dsimp only[pb,xP];rw[assoc,Iso.inv_hom_id,comp_id]
     have hτ : τ.1 ⟨(pb.obj U).dom,(pb.obj U).map≫e.hom⟩ =
      M₁.presheaf.map (pb.map (reindexMor hue)).op (τ.1 U):=(τ.2 (reindexMor hue)).symm
     change (M₁.presheaf.map (reindexMor _).op) (τ.1 ⟨(pb.obj U).dom,(pb.obj U).map≫e.hom⟩) = τ.1 U
     rw[hτ]
     let rm':pb.obj U⟶pb.obj ⟨(pb.obj U).dom,(pb.obj U).map≫e.hom⟩ :=
      reindexMor (show (((pb.obj U).map≫e.hom)≫e.inv)=(pb.obj U).map by
       rw[assoc,Iso.hom_inv_id,comp_id]).symm
     refine (map_comp_apply M₁.presheaf (pb.map (reindexMor hue)).op rm'.op (τ.1 U)).symm.trans ?_
     have hop:(pb.map (reindexMor hue)).op≫rm'.op=(rm'≫pb.map (reindexMor hue)).op:=rfl
     have hid:rm'≫pb.map (reindexMor hue) = 𝟙 (pb.obj U):=Subtype.ext (id_comp _)
     rw[hop,hid];exact congr_hom (M₁.presheaf.map_id (op (pb.obj U))) (τ.1 U))
    map_add':=fun _ _=>rfl
    map_smul':=fun r σ=>Subtype.ext (funext fun U=>by
     show M₁.smul (pb.obj U) (fieldToSections Ω f₁ (pb.obj U) r) (σ.1 (pb.obj U)) =
      M₂.smul U (fieldToSections Ω f₂ U r) (σ.1 (pb.obj U))
     dsimp only[M₂,zn]
     have hsf:(pb.obj U).map≫f₁ = U.map≫f₂:=by
      dsimp only[pb,xP];rw[assoc,← hf,← assoc e.inv,Iso.inv_hom_id,id_comp]
     have qaK:fieldToSections Ω f₁ (pb.obj U) r=fieldToSections Ω f₂ U r:=by
      dsimp only[fieldToSections,RingHom.comp_apply];rw[hsf];rfl
     rw[qaK];rfl) }
 rw[geqv.finrank_eq]
lemma wD (R:Type) [CommRing R] (t:R) (ht:IsNilpotent t) :
 IsRelativelyBig (yoneda.map (x6 R t)) (xY R t):=by
 intro Ω _ x XΩ fΩ pX hpb
 let σ:R →+* Ω:=((ΓSpecIso (.of R)).inv≫x.appTop≫(ΓSpecIso (.of Ω)).hom).hom
 have qed:x=Spec.map (ofHom σ):=(z1 x).symm
 have hσt : σ t=0:=by
  obtain ⟨n,hn⟩:=ht;exact eq_zero_of_pow_eq_zero (by rw[← map_pow,hn,map_zero])
 have qb2:=yt (vv σ hσt);rw[← qed] at qb2
 let eHom:yoneda.obj (xg Ω 0)⟶XΩ :=
  hpb.lift (yoneda.map (x6 Ω 0)) (yoneda.map (yh σ hσt)) qb2.w
 let eInv:XΩ ⟶ yoneda.obj (xg Ω 0):=qb2.lift fΩ pX hpb.w
 let e:yoneda.obj (xg Ω 0)≅XΩ :=
  { hom:=eHom,inv:=eInv
    hom_inv_id:=qb2.hom_ext (by rw[assoc,lift_fst,lift_fst,id_comp])
     (by rw[assoc,lift_snd,lift_snd,id_comp])
    inv_hom_id:=hpb.hom_ext (by rw[assoc,lift_fst,lift_fst,id_comp])
     (by rw[assoc,lift_snd,lift_snd,id_comp]) }
 have qev:e.hom≫pX=yoneda.map (yh σ hσt):=lift_snd _ _ _ _
 have he_f:e.hom≫fΩ = yoneda.map (x6 Ω 0):=lift_fst _ _ _ _
 let eL0:PullbackModIso (yoneda.map (yh σ hσt)) (xY Ω 0) (xY R t) :=
  yA (xe R t) (yo R t) (xe Ω 0) (yo Ω 0) (yh σ hσt) (xI σ hσt) (zD σ hσt) 1
 let pb:=xP e;let LΩ:SpaceModule XΩ:=zn e (xY Ω 0)
 have qbO:∀ U:SpaceOver XΩ,
  (pb.obj U).map≫yoneda.map (yh σ hσt)=U.map≫pX:=fun U=>by
  dsimp only[pb,xP];rw[← qev,← assoc,assoc U.map,Iso.inv_hom_id,comp_id]
 let eLpX:PullbackModIso pX LΩ (xY R t) :=
  ⟨fun U=>(eL0.1 (pb.obj U)).trans (reindexEquiv (xY R t) (qbO U).symm),
   ⟨fun {U V} g s=>by
    change ((xY R t).presheaf.map _) (eL0.1 (pb.obj U) _) = _
    refine (congrArg ((xY R t).presheaf.map _) (eL0.2.1 (pb.map g) s)).trans ?_
    refine (map_comp_apply (xY R t).presheaf _ _ _).symm.trans
     (Eq.trans ?_ (map_comp_apply (xY R t).presheaf _ _ _))
    exact congrArg (fun u=>(xY R t).presheaf.map u _) (congrArg Quiver.Hom.op (Subtype.ext
      ((id_comp g.1).trans (comp_id g.1).symm))),
    fun U r s=>by
     change ((xY R t).presheaf.map _) (eL0.1 (pb.obj U) _) = _
     refine (congrArg ((xY R t).presheaf.map _) (eL0.2.2 (pb.obj U) r s)).trans ?_
     refine ((xY R t).map_smul (reindexMor (qbO U).symm) r (eL0.1 (pb.obj U) s)).trans ?_;congr 1⟩⟩
 let eLe:PullbackModIso e.hom (xY Ω 0) LΩ :=
  ⟨fun V=>reindexEquiv (xY Ω 0) (show (V.map≫e.hom)≫e.inv=V.map by
   rw[assoc,Iso.hom_inv_id,comp_id]),
   ⟨fun g s=>by
    dsimp only[reindexEquiv]
    change (xY Ω 0).presheaf.map _ ((xY Ω 0).presheaf.map _ s) =
     (xY Ω 0).presheaf.map _ ((xY Ω 0).presheaf.map _ s)
    refine (map_comp_apply _ _ _ _).symm.trans (Eq.trans ?_ (map_comp_apply _ _ _ _))
    exact congrArg (fun u=>(xY Ω 0).presheaf.map u s) (congrArg Quiver.Hom.op (Subtype.ext
      ((id_comp g.1).trans (comp_id g.1).symm))),
    fun V r s=>by
     refine ((xY Ω 0).map_smul (reindexMor _) r _).trans ?_;congr 1⟩⟩
 exact ⟨LΩ,⟨eLpX⟩,wk Ω e (yoneda.map (x6 Ω 0)) fΩ he_f (xY Ω 0) LΩ eLe (kb Ω)⟩
noncomputable def zu (K:Type) [Field K] (n : ℕ):xA K (n+1) :=Ideal.Quotient.mk _ Polynomial.X
lemma qm (K:Type) [Field K] (n : ℕ):IsNilpotent (zu K n) :=⟨n+1,by
  dsimp only[zu];rw[← map_pow,eq_zero_iff_mem];exact subset_span rfl⟩
noncomputable def kC (R:Type) [CommRing R] (t:R) (ht:IsNilpotent t):RelBigPair where
 base:=Spec (.of R)
 space:=yoneda.obj (xg R t)
 hom:=yoneda.map (x6 R t)
 isSpace:=yP _
 isFlat:=wR (x6 R t)
 isProper:=wp (x6 R t)
 isFinPres:=uv (x6 R t)
 lineBundle:=xY R t
 isLineBundle:=wM R t
 isRelBig:=wD _ _ ht
noncomputable def wg {R₁ R₂:Type} [CommRing R₁] [CommRing R₂]
 {t₁:R₁} {t₂:R₂} {ht₁:IsNilpotent t₁} {ht₂:IsNilpotent t₂}
 (σ:R₂ →+* R₁) (hσ : σ t₂ = t₁) :
 kC R₁ t₁ ht₁ ⟶ kC R₂ t₂ ht₂ where
 baseHom:=Spec.map (ofHom σ)
 spaceHom:=yoneda.map (yh σ hσ)
 isCart:=yt (vv σ hσ)
 lineIso:=yA _ _ _ _ (yh σ hσ) (xI σ hσ) (zD σ hσ) 1
noncomputable def xG (K:Type) [Field K] (n : ℕ):RelBigPair :=kC (xA K (n+1)) (zu K n) (qm K n)
noncomputable def uX {K₁ K₂:Type} [Field K₁] [Field K₂] {n₁ n₂ : ℕ}
 (σ:xA K₂ (n₂ + 1) →+* xA K₁ (n₁ + 1))
 (hσ : σ (zu K₂ n₂)=zu K₁ n₁) :
 xG K₁ n₁ ⟶ xG K₂ n₂ :=
 wg σ hσ
noncomputable def x8 (K:Type) [Field K] {k n : ℕ} (h:k≤n) :
 xG K k⟶xG K n :=
 uX (yg K (Nat.succ_le_succ h)) rfl
lemma wB {R:Type} [CommRing R] (t:R) (m : ℕ) (fc:Fin 4→MvPolynomial (Fin 2) R)
 (qb:∀ e j,2*m < j→(fc 0).coeff (A4b.m2 e j)=0)
 (qe:∀ e j,2*m < j→(fc 1).coeff (A4b.m2 e j)=0)
 (qW:∀ e j,j≤2*m→(fc 1).coeff (A4b.m2 e j)=(fc 0).coeff (A4b.m2 e (2*m - j)))
 (v7:∀ e j,2*m < j→(fc 2).coeff (A4b.m2 e j)=0)
 (w3:∀ e j,2*m < j→(fc 3).coeff (A4b.m2 e j)=0)
 (q4:∀ e j,j≤2*m→(fc 3).coeff (A4b.m2 e j)=(fc 2).coeff (A4b.m2 e (2*m - j)))
 (qac:∀ j,j≤2*m→∀ e,(-1:R)^j*(fc 0).coeff (A4b.m2 e j) = ∑ i∈Icc j (2*m),
   if i+j≥3*m+e then (i.choose j:R)*(-t)^(i - j)*(fc 2).coeff (A4b.m2 (i+j - (3*m+e)) i)
   else 0)
 (kK:∀ i≤2*m, ∀ d : ℕ,t^(2*m)*(fc 2).coeff (A4b.m2 d i)=0)
 (c:Fin 4) (e j : ℕ):t^(2*m)*(fc c).coeff (A4b.m2 e j)=0:=by
 have h0:∀ e' j',j'≤2*m→t^(2*m)*(fc 0).coeff (A4b.m2 e' j')=0 :=
  fun e' j' hj'=>by
   have h1:=congrArg (fun u=>(-1:R)^j'*(t^(2*m)*u)) (qac j' hj' e')
   have hleft:(-1:R)^j'*(t^(2*m)*((-1:R)^j'*(fc 0).coeff (A4b.m2 e' j'))) =
    t^(2*m)*(fc 0).coeff (A4b.m2 e' j'):=by
    have h11:((-1:R)*(-1:R))^j'=1:=by norm_num
    rw[mul_pow] at h11;linear_combination (t^(2*m)*(fc 0).coeff (A4b.m2 e' j'))*h11
   rw[hleft,mul_sum,mul_sum] at h1;refine h1.trans (sum_eq_zero fun i hi => ?_)
   split_ifs
   · calc (-1:R)^j'*(t^(2*m)*((i.choose j':R)*(-t)^(i - j')*(fc 2).coeff _))
      = (-1:R)^j'*(i.choose j':R)*(-t)^(i - j')*(t^(2*m)*(fc 2).coeff _):=by ring
      _ = 0:=by rw[kK i (mem_Icc.mp hi).2 _,mul_zero]
   · simp
 fin_cases c
 · by_cases hj:j≤2*m
   · exact h0 e j hj
   · change t^(2*m)*(fc 0).coeff _ = 0;rw[qb e j (by omega),mul_zero]
 · by_cases hj:j≤2*m
   · change t^(2*m)*(fc 1).coeff _ = 0;rw[qW e j hj];exact h0 e (2*m - j) (by omega)
   · change t^(2*m)*(fc 1).coeff _ = 0;rw[qe e j (by omega),mul_zero]
 · by_cases hj:j≤2*m
   · exact kK j hj e
   · change t^(2*m)*(fc 2).coeff _ = 0;rw[v7 e j (by omega),mul_zero]
 · by_cases hj:j≤2*m
   · change t^(2*m)*(fc 3).coeff _ = 0;rw[q4 e j hj];exact kK (2*m - j) (by omega) e
   · change t^(2*m)*(fc 3).coeff _ = 0;rw[w3 e j (by omega),mul_zero]
lemma vA (K:Type) [Field K] (k m : ℕ) (hm:1≤m) {P₂:RelBigPair} (α:xG K (k+2*m)⟶P₂)
 {W₂:Scheme.{0}} (eW₂:yoneda.obj W₂ ⟶ P₂.space) (heW₂:IsSpaceEtaleCover eW₂)
 (e₀₂:xv P₂.lineBundle ⟨W₂,eW₂⟩)
 (σ:uY (yB P₂.lineBundle eW₂ heW₂ e₀₂ m))
 (T:SpaceOver (xG K k).space) (eT:xv (xG K k).lineBundle T) :
 let β:xG K k⟶P₂:=x8 K (Nat.le_add_right k (2*m)) ≫ α
 xD P₂.lineBundle eW₂ heW₂ e₀₂
  (σ.1 ⟨T.dom,T.map ≫ β.spaceHom⟩) (xz β.lineIso T eT)=0:=by
 intro β;let Rbig:=xA K (k+2*m+1);let vX:=zu K (k+2*m);let Rsm:=xA K (k+1);let tsm:=zu K k
 let π:Rbig →+* Rsm:=yg K (Nat.succ_le_succ (Nat.le_add_right k (2*m)))
 let fc:Fin 4→MvPolynomial (Fin 2) Rbig:=fun c =>
  (ΓSpecIso (.of (MvPolynomial (Fin 2) Rbig))).hom.hom (xD P₂.lineBundle eW₂ heW₂ e₀₂
    (σ.1 ⟨Spec (.of (MvPolynomial (Fin 2) Rbig)),yoneda.map (xp Rbig vX c) ≫ α.spaceHom⟩)
    (xz α.lineIso _ (xM Rbig vX c)))
 have htr:=uK α.spaceHom α.lineIso eW₂ heW₂ e₀₂ m σ
 have wJ:∀ (R₀:Type) [CommRing R₀] (t₀:R₀) (f₀:Fin 4→MvPolynomial (Fin 2) R₀),(∀ c d:Fin 4,
   ((xg R₀ t₀).presheaf.map (homOfLE inf_le_right).op).hom
    ((awayToSection (xa R₀ t₀) (xd R₀ t₀ d)).hom (xm R₀ t₀ d (f₀ d))) =
   (yo R₀ t₀ c d)^m * ((xg R₀ t₀).presheaf.map (homOfLE inf_le_left).op).hom
     ((awayToSection (xa R₀ t₀) (xd R₀ t₀ c)).hom (xm R₀ t₀ c (f₀ c)))) →
  ∀ c d:Fin 4,
   let s:Fin 4 → Γ(xg R₀ t₀,xe R₀ t₀ c⊓xe R₀ t₀ d) :=
    fun j=>if _:j=c then ((xg R₀ t₀).presheaf.map (homOfLE inf_le_left).op).hom
      ((awayToSection (xa R₀ t₀) (xd R₀ t₀ c)).hom (xm R₀ t₀ c (f₀ c)))
    else ((xg R₀ t₀).presheaf.map (homOfLE inf_le_right).op).hom
      ((awayToSection (xa R₀ t₀) (xd R₀ t₀ d)).hom (xm R₀ t₀ d (f₀ d)))
   s d=(yo R₀ t₀ c d)^m*s c:=fun R₀ _ t₀ f₀ h c d=>by
  change (if _:d=c then _ else _) = _ * (if _:c=c then _ else _);rw[dif_pos rfl];split_ifs with hcd
  · subst hcd;rw[uI,one_pow,one_mul]
  · exact h c d
 obtain ⟨h01,h23,h02⟩:=ux Rbig vX m fc (wJ Rbig vX fc htr)
 obtain ⟨qb,qe,qW⟩:=y7 (2*m) (fc 0) (fc 1) h01;obtain ⟨v7,w3,q4⟩:=y7 (2*m) (fc 2) (fc 3) h23
 obtain ⟨_,qac,_,qbw⟩ :=zQ vX m (fc 0) (fc 2) v7 h02
 have kK:∀ i≤2*m, ∀ d : ℕ,vX^(2*m)*(fc 2).coeff (A4b.m2 d i)=0 :=
  u2 vX hm (fun i d=>(fc 2).coeff (A4b.m2 d i)) qbw
 have qcw:∀ r:Rbig,vX^(2*m)*r=0 → π r=0:=fun r hr=>by
  obtain ⟨P,rfl⟩:=mk_surjective r
  have zh:Polynomial.X^(2*m)*P ∈
   Ideal.span ({(Polynomial.X:Polynomial K)^(k+2*m+1)}:Set (Polynomial K)):=by
   rw[← eq_zero_iff_mem,map_mul,map_pow];exact hr
  rw[mem_span_singleton] at zh;obtain ⟨Q,hQ⟩:=zh
  have qdw:(Polynomial.X:Polynomial K)^(k+1)∣P:=⟨Q,
   mul_left_cancel₀ (pow_ne_zero (2*m) (Polynomial.X_ne_zero:(Polynomial.X:Polynomial K)≠0))
    (by rw[hQ,← mul_assoc,← pow_add,show 2*m+(k+1)=k+2*m+1 by omega])⟩
  change Ideal.Quotient.mk (Ideal.span {(Polynomial.X:Polynomial K)^(k+1)}) P=0
  rw[eq_zero_iff_mem,mem_span_singleton];exact qdw
 have qa8:∀ c:Fin 4,MvPolynomial.map π (fc c)=0:=by
  have kP:=wB vX m fc qb qe qW v7 w3 q4 qac kK;intro c;ext s
  have hs:s=A4b.m2 (s 0) (s 1):=by ext i;fin_cases i <;> rfl
  rw[hs,MvPolynomial.coeff_map,MvPolynomial.coeff_zero];exact qcw _ (kP c (s 0) (s 1))
 have kR:∀ c:Fin 4,xD P₂.lineBundle eW₂ heW₂ e₀₂ (σ.1 ⟨Spec (.of (MvPolynomial (Fin 2) Rsm)),
    yoneda.map (xp Rsm tsm c) ≫ β.spaceHom⟩)
   (xz β.lineIso _ (xM Rsm tsm c))=0:=fun c=>by
  let ψ:Spec (.of (MvPolynomial (Fin 2) Rsm))⟶Spec (.of (MvPolynomial (Fin 2) Rbig)) :=
   Spec.map (ofHom (MvPolynomial.map π))
  have hψ_comm : ψ ≫ xp Rbig vX c=xp Rsm tsm c≫yh π rfl:=by
   dsimp only[xp, ψ];have hcm:=zF π (show π vX=tsm from rfl) c;rw[assoc,hcm,inv_hom_id_assoc]
  let kψ:(⟨Spec (.of (MvPolynomial (Fin 2) Rsm)),
   yoneda.map (xp Rsm tsm c) ≫ β.spaceHom⟩:SpaceOver P₂.space) ⟶
   ⟨Spec (.of (MvPolynomial (Fin 2) Rbig)),
    yoneda.map (xp Rbig vX c) ≫ α.spaceHom⟩ :=
   ⟨ψ,by
    change yoneda.map ψ ≫ yoneda.map (xp Rbig vX c) ≫ α.spaceHom = yoneda.map (xp Rsm tsm c) ≫
      (yoneda.map (yh π rfl) ≫ α.spaceHom)
    refine (assoc (yoneda.map ψ) (yoneda.map (xp Rbig vX c)) α.spaceHom).symm.trans ?_
    rw[← yoneda.map_comp,hψ_comm,yoneda.map_comp]
    exact assoc (yoneda.map (xp Rsm tsm c)) (yoneda.map (yh π rfl)) α.spaceHom⟩
  have qcs : ψ.appTop.hom (xD P₂.lineBundle eW₂ heW₂ e₀₂
    (σ.1 ⟨Spec (.of (MvPolynomial (Fin 2) Rbig)),yoneda.map (xp Rbig vX c) ≫ α.spaceHom⟩)
    (xz α.lineIso _ (xM Rbig vX c)))=0:=by
   have h1:xD P₂.lineBundle eW₂ heW₂ e₀₂ (σ.1 ⟨Spec (.of (MvPolynomial (Fin 2) Rbig)),
     yoneda.map (xp Rbig vX c) ≫ α.spaceHom⟩)
    (xz α.lineIso _ (xM Rbig vX c)) =
    (ΓSpecIso (.of (MvPolynomial (Fin 2) Rbig))).inv.hom (fc c):=by
    dsimp only[fc];rw[← CommRingCat.comp_apply,Iso.hom_inv_id];exact rfl
   rw[h1];dsimp only[ψ]
   rw[← CommRingCat.comp_apply,← ΓSpecIso_inv_naturality,CommRingCat.comp_apply]
   change (ΓSpecIso (.of (MvPolynomial (Fin 2) Rsm))).inv.hom (MvPolynomial.map π (fc c))=0
   rw[qa8 c,map_zero]
  have qeg:=(x3 P₂.lineBundle eW₂ heW₂ e₀₂ σ kψ (xz α.lineIso _ (xM Rbig vX c))).symm.trans qcs
  refine (zq P₂.lineBundle eW₂ heW₂ e₀₂ _ (xk kψ (xz α.lineIso _ (xM Rbig vX c)))
   (xz β.lineIso _ (xM Rsm tsm c))).trans ?_
  rw[qeg,mul_zero]
 let fT:T.dom⟶xg Rsm tsm:=yonedaEquiv T.map;have hfT:yoneda.map fT=T.map:=xK T.map
 let Oc:Fin 4→T.dom.Opens:=fun c=>fT ⁻¹ᵁ xe Rsm tsm c
 let R0:Presieve T.dom:=ofArrows (fun c=>(Oc c:Scheme.{0})) (fun c=>(Oc c).ι)
 obtain ⟨_,_,yz⟩:=vP R0 (by rintro _ _ ⟨c⟩;infer_instance)
  (fun z=>by
   obtain ⟨c,hc⟩:=(mem_iSup (s:=xe Rsm tsm)
    (x:=fT.base z)).mp ((yp Rsm tsm).symm▸trivial)
   exact ⟨(Oc c:Scheme.{0}),(Oc c).ι,ofArrows.mk c,⟨z,hc⟩,rfl⟩)
  (fun _ _ _=>0) (fun _ _ _ _ _ _ _ _ _ _=>by rw[map_zero,map_zero])
 refine (yz _ fun _ _ hl => ?_).trans (yz 0 fun _ _ _=>map_zero _).symm
 obtain ⟨c⟩:=hl
 let uc:(Oc c:Scheme.{0})⟶Spec (.of (MvPolynomial (Fin 2) Rsm)) :=
  fT.resLE (xe Rsm tsm c) (Oc c) le_rfl≫(xu Rsm tsm c).hom
 have huc:uc≫xp Rsm tsm c=(Oc c).ι ≫ fT:=by
  dsimp only[uc,xp];rw[assoc,hom_inv_id_assoc,resLE_comp_ι]
 let iO:(⟨(Oc c:Scheme.{0}),yoneda.map (Oc c).ι ≫ T.map ≫ β.spaceHom⟩ :
  SpaceOver P₂.space)⟶⟨T.dom,T.map ≫ β.spaceHom⟩:=⟨(Oc c).ι,rfl⟩
 let jO:(⟨(Oc c:Scheme.{0}),yoneda.map (Oc c).ι ≫ T.map ≫ β.spaceHom⟩ :
  SpaceOver P₂.space) ⟶
  ⟨Spec (.of (MvPolynomial (Fin 2) Rsm)),
   yoneda.map (xp Rsm tsm c) ≫ β.spaceHom⟩ :=
  ⟨uc,by
   refine (assoc (yoneda.map uc) (yoneda.map (xp Rsm tsm c)) β.spaceHom).symm.trans
     ?_;rw[← yoneda.map_comp,huc,yoneda.map_comp];exact (assoc (yoneda.map (Oc c).ι) (yoneda.map fT)
     β.spaceHom).trans (by rw[hfT];rfl)⟩
 refine (x3 P₂.lineBundle eW₂ heW₂ e₀₂ σ iO _).trans ?_
 refine (zq P₂.lineBundle eW₂ heW₂ e₀₂ _ (xk jO (xz β.lineIso _ (xM Rsm tsm c)))
  (xk iO (xz β.lineIso T eT))).trans ?_
 have hj0:=(x3 P₂.lineBundle eW₂ heW₂ e₀₂ σ jO (xz β.lineIso _ (xM Rsm tsm c))).symm
 rw[hj0,kR c,map_zero,mul_zero]
lemma vx {P Q:RelBigPair} {x y:P⟶Q} (hb:x.baseHom=y.baseHom) (hs:x.spaceHom=y.spaceHom)
 (hl:∀ (V:SpaceOver P.space) (s:P.lineBundle.presheaf.obj (op V)),
  Q.lineBundle.presheaf.map (Quiver.Hom.op
   (reindexMor (congrArg (V.map ≫ ·) hs.symm))) (x.lineIso.1 V s) =
   y.lineIso.1 V s):x=y:=by
 cases x with | mk xb xs xc xl =>
 cases y with | mk yb ys yc yl =>
 dsimp only at hb hs hl;subst hb;subst hs
 congr 1;apply Subtype.ext;funext V;apply AddEquiv.ext;intro s;have h:=hl V s
 have hr:(reindexMor (rfl:V.map≫xs=V.map≫xs) :
  (⟨V.dom,V.map≫xs⟩:SpaceOver Q.space)⟶⟨V.dom,V.map≫xs⟩) = 𝟙 _:=Subtype.ext rfl
 rwa[hr,op_id,Q.lineBundle.presheaf.map_id] at h
lemma w2 {X₁ X₂ X₃:Scheme.{0}} {ι:Type} {U₁ : ι → X₁.Opens} {g₁:∀ i j, Γ(X₁,U₁ i⊓U₁ j)}
 {U₂ : ι → X₂.Opens} {g₂:∀ i j, Γ(X₂,U₂ i⊓U₂ j)}
 {U₃ : ι → X₃.Opens} {g₃:∀ i j, Γ(X₃,U₃ i⊓U₃ j)}
 {φ₁:X₁ ⟶ X₂} {φ₂:X₂ ⟶ X₃} {φ₃:X₁ ⟶ X₃}
 (hU₁:∀ i, φ₁ ⁻¹ᵁ U₂ i=U₁ i)
 (hg₁:∀ i j, φ₁.appLE (U₂ i⊓U₂ j) (U₁ i⊓U₁ j)
  (fun _ hy=>⟨(hU₁ i).ge hy.1,(hU₁ j).ge hy.2⟩) (g₂ i j)=g₁ i j)
 (hU₂:∀ i, φ₂ ⁻¹ᵁ U₃ i=U₂ i)
 (hg₂:∀ i j, φ₂.appLE (U₃ i⊓U₃ j) (U₂ i⊓U₂ j)
  (fun _ hy=>⟨(hU₂ i).ge hy.1,(hU₂ j).ge hy.2⟩) (g₃ i j)=g₂ i j)
 (hU₃:∀ i, φ₃ ⁻¹ᵁ U₃ i=U₁ i)
 (hg₃:∀ i j, φ₃.appLE (U₃ i⊓U₃ j) (U₁ i⊓U₁ j)
  (fun _ hy=>⟨(hU₃ i).ge hy.1,(hU₃ j).ge hy.2⟩) (g₃ i j)=g₁ i j)
 (hs:yoneda.map φ₁ ≫ yoneda.map φ₂ = yoneda.map φ₃) (m : ℕ)
 (V:SpaceOver (yoneda.obj X₁))
 (s:(yE U₁ g₁ m).presheaf.obj (op V)) :
 (yE U₃ g₃ m).presheaf.map (Quiver.Hom.op (reindexMor (congrArg (V.map ≫ ·) hs.symm)))
  ((pullbackModIsoComp (yA U₂ g₂ U₁ g₁ φ₁ hU₁ hg₁ m) (yA U₃ g₃ U₂ g₂ φ₂ hU₂ hg₂ m)).1 V s) =
 (yA U₃ g₃ U₁ g₁ φ₃ hU₃ hg₃ m).1 V s :=
 Subtype.ext (funext fun i=>by
  change (V.dom.presheaf.map (homOfLE _).op).hom ((V.dom.presheaf.map (homOfLE _).op).hom
    ((V.dom.presheaf.map (eqToHom _).op).hom ((V.dom.presheaf.map (eqToHom _).op).hom (s.1 i)))) =
   (V.dom.presheaf.map (eqToHom _).op).hom (s.1 i)
  simp only[← CommRingCat.comp_apply,← V.dom.presheaf.map_comp]
  exact congrArg (fun u=>(V.dom.presheaf.map u).hom (s.1 i)) (elim _ _))
lemma qw {X:Scheme.{0}} {ι:Type} {U : ι → X.Opens} {g:∀ i j, Γ(X,U i⊓U j)} {φ:X⟶X}
 (hU:∀ i, φ ⁻¹ᵁ U i=U i)
 (hg:∀ i j, φ.appLE (U i⊓U j) (U i⊓U j) (fun _ hy=>⟨(hU i).ge hy.1,(hU j).ge hy.2⟩) (g i j)=g i j)
 (hs:yoneda.map φ = 𝟙 (yoneda.obj X)) (m : ℕ)
 (V:SpaceOver (yoneda.obj X))
 (s:(yE U g m).presheaf.obj (op V)) :
 (yE U g m).presheaf.map (Quiver.Hom.op (reindexMor (congrArg (V.map ≫ ·) hs.symm)))
  ((yA U g U g φ hU hg m).1 V s) =
 (pullbackModIsoId (yE U g m)).1 V s :=
 Subtype.ext (funext fun i=>by
  change (V.dom.presheaf.map (homOfLE _).op).hom ((V.dom.presheaf.map (eqToHom _).op).hom (s.1 i)) =
   (V.dom.presheaf.map (homOfLE _).op).hom (s.1 i)
  rw[← CommRingCat.comp_apply,← V.dom.presheaf.map_comp]
  exact congrArg (fun u=>(V.dom.presheaf.map u).hom (s.1 i)) (elim _ _))
lemma qG {R₁ R₂ R₃:Type} [CommRing R₁] [CommRing R₂] [CommRing R₃] {t₁:R₁} {t₂:R₂} {t₃:R₃}
 {ht₁:IsNilpotent t₁} {ht₂:IsNilpotent t₂} {ht₃:IsNilpotent t₃}
 (σ₁:R₂ →+* R₁) (hσ₁ : σ₁ t₂ = t₁)
 (σ₂:R₃ →+* R₂) (hσ₂ : σ₂ t₃ = t₂)
 (σ₃:R₃ →+* R₁) (hσ₃ : σ₃ t₃ = t₁) (hcomp : σ₁.comp σ₂ = σ₃) :
 (wg (ht₁:=ht₁) (ht₂:=ht₂) σ₁ hσ₁) ≫
  (wg (ht₁:=ht₂) (ht₂:=ht₃) σ₂ hσ₂) =
 wg (ht₁:=ht₁) (ht₂:=ht₃) σ₃ hσ₃ :=
 have qbR:Spec.map (ofHom σ₁)≫Spec.map (ofHom σ₂) =
  Spec.map (ofHom σ₃) :=
  (Spec.map_comp _ _).symm.trans (congrArg Spec.map (hom_ext hcomp))
 have q8:yoneda.map (yh σ₁ hσ₁)≫yoneda.map (yh σ₂ hσ₂) =
  yoneda.map (yh σ₃ hσ₃) :=
  (yoneda.map_comp _ _).symm.trans (congrArg yoneda.map (kV σ₁ hσ₁ σ₂ hσ₂ σ₃ hσ₃ hcomp))
 vx qbR q8 (w2 (xI σ₁ hσ₁) (zD σ₁ hσ₁) (xI σ₂ hσ₂) (zD σ₂ hσ₂) (xI σ₃ hσ₃) (zD σ₃ hσ₃) q8 1)
lemma qh (K:Type) [Field K] {a b c : ℕ} (h1:a≤b) (h2:b≤c) :
 (yg K (Nat.succ_le_succ h1)).comp (yg K (Nat.succ_le_succ h2)) =
  yg K (Nat.succ_le_succ (le_trans h1 h2)) :=
 Ideal.Quotient.ringHom_ext (RingHom.ext fun P=>by
  simp only[RingHom.comp_apply,yg,Ideal.Quotient.factor_mk])
lemma vG (K:Type) [Field K] {a b : ℕ} (h:a≤b) :
 yg K (Nat.succ_le_succ h) (zu K b)=zu K a:=rfl
lemma wQ (K:Type) [Field K] {a b c : ℕ} (h1:a≤b) (h2:b≤c) :
 x8 K h1≫x8 K h2=x8 K (le_trans h1 h2) :=
 qG _ (vG K h1) _ (vG K h2) _ (vG K (le_trans h1 h2)) (qh K h1 h2)
lemma qJ {K:Type} [Field K] {n : ℕ} (σ:xA K (n+1) →+* xA K (n+1)) (hσ : σ (zu K n)=zu K n)
 (hid : σ = RingHom.id _) :
 uX σ hσ = 𝟙 (xG K n) :=
 have qbR:Spec.map (ofHom σ) = 𝟙 (Spec (.of (xA K (n+1)))) :=
  (congrArg (fun f=>Spec.map (ofHom f)) hid).trans (Spec.map_id _)
 have q8:yoneda.map (yh σ hσ) = 𝟙 (yoneda.obj (xg _ (zu K n))) :=
  (congrArg yoneda.map (qaN _ (zu K n) σ hσ hid)).trans (yoneda.map_id _)
 vx qbR q8 (qw (xI σ hσ) (zD σ hσ) q8 1)
lemma vM (K:Type) [Field K] (n : ℕ) :
 x8 K (le_refl n) = 𝟙 (xG K n) :=
 qJ _ rfl
  (RingHom.ext fun x=>by obtain ⟨P,rfl⟩:=mk_surjective x;rfl)
lemma w7 (k8:IsAlgebraicStack relBigPairProj) :
 ∃ (K:Type) (_:Field K) (_:IsAlgClosed K) (Phat:RelBigPair)
  (eP:Phat.base=Spec (.of (PowerSeries K)))
  (α:∀ n : ℕ,xG K n⟶Phat),
  (∀ n : ℕ,(α n).baseHom = Spec.map (ofHom (x9 K (n+1)))≫eqToHom eP.symm) ∧
  (∀ k n : ℕ, ∀ h:k≤n,x8 K h ≫ α n = α k):=by
 obtain ⟨⟨hcart,hpull⟩,_,_,_,U,u,_,hatlas⟩:=k8
 obtain ⟨I₀, π₁₀,_,_,_,⟨W₀,eW₀,g₀,_,hg₀,hsurj₀⟩,⟨eqv₀,_,_⟩⟩ :=hatlas (xG ℚ 0)
 have _:Nontrivial (xA ℚ 1):=y2 ℚ 0;obtain ⟨ptQ⟩:Nonempty (Spec (.of (xA ℚ 1))):=inferInstance
 obtain ⟨w₀,_⟩:=hsurj₀.1 ptQ
 obtain ⟨A₀,hA₀,hwA₀,_⟩:=exists_isAffineOpen_mem_and_subset (x:=w₀) (U := ⊤) trivial
 let wA:PrimeSpectrum Γ(W₀,A₀):=hA₀.isoSpec.hom.base ⟨w₀,hwA₀⟩;have _:wA.asIdeal.IsPrime:=wA.isPrime
 let K₀:Type:=wA.asIdeal.ResidueField;let K:Type:=AlgebraicClosure K₀
 let toW₀:Spec (.of K)⟶W₀ :=
  Spec.map (ofHom ((algebraMap K₀ K).comp (algebraMap Γ(W₀,A₀) K₀))) ≫hA₀.fromSpec
 let ρQ:xA ℚ 1 →+* K :=
  ((ΓSpecIso (.of (xA ℚ 1))).inv≫(toW₀ ≫ g₀).appTop ≫(ΓSpecIso (.of K)).hom).hom
 let qcv:K →+* xA K 1:=(Ideal.Quotient.mk _).comp Polynomial.C
 have hmkK0_ρ:(qcv.comp ρQ) (zu ℚ 0)=zu K 0:=by
  have hQ0:zu ℚ 0=0:=by
   dsimp only[zu];rw[eq_zero_iff_mem,mem_span_singleton,pow_one]
  have hK0:zu K 0=0:=by
   dsimp only[zu];rw[eq_zero_iff_mem,mem_span_singleton,pow_one]
  rw[hQ0,hK0,map_zero]
 let φQ:xG K 0⟶xG ℚ 0:=uX (qcv.comp ρQ) hmkK0_ρ
 let jK:Spec (.of (xA K 1))⟶Spec (.of K):=Spec.map (ofHom qcv)
 have hjK_g₀:(jK≫toW₀)≫g₀ = φQ.baseHom:=by
  have hρ_spec:Spec.map (ofHom ρQ)=toW₀ ≫ g₀:=by
   dsimp only[ρQ];exact z1 (toW₀ ≫ g₀)
  dsimp only[φQ,uX,jK];rw[assoc,← hρ_spec];exact (Spec.map_comp (ofHom ρQ) (ofHom qcv)).symm
 let s₀:I₀.obj (op (xG K 0).base):=yonedaEquiv (yoneda.map (jK≫toW₀)≫eW₀)
 have hs₀ : π₁₀.app (op (xG K 0).base) s₀ = φQ.baseHom:=by
  change yonedaEquiv ((yoneda.map (jK≫toW₀)≫eW₀) ≫ π₁₀) = φQ.baseHom
  rw[assoc,← hg₀,← yoneda.map_comp,hjK_g₀];exact id_comp φQ.baseHom
 let ψ₀:xG K 0⟶u:=eqv₀ φQ ⟨s₀,hs₀⟩
 have qcC:∀ (n : ℕ) (ψn:xG K n⟶u),∃ ψn1:xG K (n+1)⟶u,
   x8 K (Nat.le_succ n) ≫ ψn1 = ψn:=fun n ψn=>by
  obtain ⟨I, π₁,_,_,⟨W,eW,q,heW,hq,hq_sm⟩,_,⟨eqv,_,heqv_nat⟩⟩ :=hatlas (xG K (n+1))
  have _:Smooth q:=hq_sm;let ι:xG K n⟶xG K (n+1):=x8 K (Nat.le_succ n);let sn:=(eqv ι).symm ψn
  obtain ⟨E,pE,wEy,hpbE,qbg,k4⟩ :=heW (xG K n).base (yonedaEquiv.symm sn.1)
  have _:Etale pE:=qbg;have _:Surjective pE:=k4;obtain ⟨σE,hσE⟩:=@u6 K _ _ n E pE qbg k4
  let wE:E⟶W:=yonedaEquiv wEy;have qel:yoneda.map wE=wEy:=xK wEy
  let wn:Spec (.of (xA K (n+1)))⟶W := σE≫wE
  have hwn:wn≫q=Spec.map (ofHom
   (yg K (Nat.succ_le_succ (Nat.le_succ n)))):=by
   apply yoneda.map_injective;dsimp only[wn];change yoneda.map (σE≫wE)≫yoneda.map q = _
   have hσ1:yoneda.map (σE≫pE) = 𝟙 (yoneda.obj (xG K n).base) :=
    (congrArg yoneda.map hσE).trans (yoneda.map_id _)
   have hsp:yoneda.map σE≫yoneda.map pE≫yonedaEquiv.symm sn.1=yonedaEquiv.symm sn.1:=by
    rw[← assoc,← yoneda.map_comp,hσ1];exact id_comp _
   rw[yoneda.map_comp,assoc,hq,← assoc (yoneda.map wE),qel,
    ← hpbE.w,← assoc (yoneda.map σE) _ π₁,hsp]
   apply yonedaEquiv.injective
   have hl:yonedaEquiv (yonedaEquiv.symm sn.1 ≫ π₁) = π₁.app (op (xG K n).base) sn.1:=by
    dsimp only[yonedaEquiv];exact congrArg (π₁.app _) (congr_hom (I.map_id _) sn.1)
   exact hl.trans (sn.2.trans (id_comp _).symm)
  obtain ⟨wn1,qc0,qbI⟩:=@qk K _ n W q hq_sm wn hwn
  let sn1:I.obj (op (xG K (n+1)).base):=yonedaEquiv (yoneda.map wn1≫eW)
  have qeB : π₁.app (op (xG K (n+1)).base) sn1 = 𝟙 (xG K (n+1)).base:=by
   change yonedaEquiv ((yoneda.map wn1≫eW) ≫ π₁) = _
   rw[assoc,← hq,← yoneda.map_comp,show wn1≫q = 𝟙 (xG K (n+1)).base from qc0];rfl
  refine ⟨eqv (𝟙 _) ⟨sn1,qeB⟩, ?_⟩
  rw[← heqv_nat ι (𝟙 _) ⟨sn1,qeB⟩];have hι1 : ι ≫ 𝟙 (xG K (n+1)) = ι:=comp_id ι
  have qaZ:I.map ι.baseHom.op sn1=sn.1:=by
   have h1:I.map ι.baseHom.op sn1=yonedaEquiv (yoneda.map (ι.baseHom≫wn1)≫eW):=by
    dsimp only[sn1];have hn:=((yoneda.map wn1≫eW).naturality ι.baseHom.op)
    refine (congr_hom hn (𝟙 (xG K (n+1)).base)).symm.trans ?_
    exact congrArg (eW.app _) (by
     change (ι.baseHom ≫ 𝟙 _)≫wn1 = 𝟙 _ ≫ ι.baseHom≫wn1;rw[comp_id,id_comp])
   rw[h1];have qfa : ι.baseHom≫wn1=wn:=qbI;rw[qfa];dsimp only[wn]
   have hσ1:yoneda.map (σE≫pE) = 𝟙 (yoneda.obj (xG K n).base) :=
    (congrArg yoneda.map hσE).trans (yoneda.map_id _)
   apply yonedaEquiv.symm.injective;rw[symm_apply_apply];change yoneda.map (σE≫wE)≫eW = _
   rw[yoneda.map_comp,assoc,qel,← hpbE.w,← assoc, ← yoneda.map_comp,hσ1];exact id_comp _
  have:∀ (φ:xG K n⟶xG K (n+1)) (hφ : φ = ι)
   (s:{s:I.obj (op (xG K n).base) // π₁.app _ s=relBigPairProj.map φ}),
   s.1=sn.1→eqv φ s = ψn:=by
   rintro _ rfl ⟨s,hs⟩ rfl;exact apply_symm_apply (eqv ι) ψn
  exact this _ hι1 _ qaZ
 let ψ:∀ n : ℕ,xG K n⟶u:=fun n =>
  Nat.rec ψ₀ (fun k ψk=>(qcC k ψk).choose) n
 have hψ_step:∀ n : ℕ,x8 K (Nat.le_succ n) ≫ ψ (n+1) = ψ n :=fun n=>(qcC n (ψ n)).choose_spec
 have hψ_le:∀ k n : ℕ,(h:k≤n)→x8 K h ≫ ψ n = ψ k:=by
  intro k n h
  induction n with
  | zero =>
    cases Nat.eq_zero_of_le_zero h
    rw[vM,id_comp]
  | succ n ih =>
    rcases Nat.of_le_succ h with hkn | rfl
    · rw[← ih hkn,← hψ_step n,← assoc,wQ]
    · rw[vM,id_comp]
 have _:Nontrivial (xA K 1):=y2 K 0;obtain ⟨pt0⟩:Nonempty (Spec (.of (xA K 1))):=inferInstance
 obtain ⟨Uaff,qav,hptU,_⟩ :=
  exists_isAffineOpen_mem_and_subset (x:=(ψ 0).baseHom.base pt0) (U := ⊤) trivial
 have qe8:∀ (n : ℕ) (x:Spec (.of (xA K (n+1)))),
  (ψ n).baseHom.base x∈Uaff:=fun n x=>by
  have _:=ut K n;let i0:=Spec.map (ofHom (yg K (Nat.succ_le_succ (Nat.zero_le n))))
  have hx:x=i0.base pt0:=elim _ _;rw[hx];change (i0≫(ψ n).baseHom).base pt0∈Uaff
  have h0:=congrArg RelBigPairHom.baseHom (hψ_le 0 n (Nat.zero_le n))
  change i0≫(ψ n).baseHom=(ψ 0).baseHom at h0;rw[h0];exact hptU
 choose φn hφn using fun n=>uB (K:=K) (n:=n) (ψ n).baseHom Uaff qav (qe8 n)
 have hφ_compat:∀ n : ℕ,(yg K (Nat.succ_le_succ (Nat.le_succ n))).comp (φn (n+1)).hom =
   (φn n).hom:=fun n=>by
  have wG:Spec.map (φn (n+1) ≫ofHom (yg K (Nat.succ_le_succ (Nat.le_succ n)))) =
   Spec.map (φn n):=by
   have _:IsOpenImmersion qav.fromSpec:=inferInstance;apply (cancel_mono qav.fromSpec).mp
   rw[Spec.map_comp,assoc,hφn (n+1),hφn n];exact congrArg RelBigPairHom.baseHom (hψ_step n)
  have h1:=Scheme.Spec.map_injective wG;exact congrArg CommRingCat.Hom.hom (Quiver.Hom.op_inj h1)
 let φhat : Γ(u.base,Uaff) →+* PowerSeries K :=
  zJ K (fun n=>(φn n).hom) hφ_compat
 let qd2:Spec (.of (PowerSeries K))⟶u.base :=
  Spec.map (ofHom φhat)≫qav.fromSpec
 have qeI:∀ n : ℕ,
  Spec.map (ofHom (x9 K (n+1)))≫qd2=(ψ n).baseHom :=
  fun n=>by
   dsimp only[qd2];rw[← assoc,← Spec.map_comp,← hφn n];congr 2;exact hom_ext (uq K _ hφ_compat n)
 obtain ⟨Phat,eP, φP,hφP⟩:=hpull u (Spec (.of (PowerSeries K))) qd2
 let hα:=fun n : ℕ=>hcart φP (ψ n)
  (Spec.map (ofHom (x9 K (n+1)))≫eqToHom eP.symm)
  (by refine (assoc (Spec.map (ofHom (x9 K (n+1)))) (eqToHom eP.symm) φP.baseHom).trans ?_;exact
    (congrArg _ hφP).trans (qeI n))
 refine ⟨K,inferInstance,inferInstance,Phat,eP,fun n=>(hα n).choose,
  fun n=>(hα n).choose_spec.1.2,fun k n h => ?_⟩
 refine (hα k).choose_spec.2 (x8 K h≫(hα n).choose) ⟨?_, ?_⟩
 · rw[assoc,(hα n).choose_spec.1.1,hψ_le k n h]
 · change (x8 K h).baseHom≫(hα n).choose.baseHom = _
   have hbn:(hα n).choose.baseHom=Spec.map (ofHom (x9 K (n+1)))≫eqToHom eP.symm:=(hα
     n).choose_spec.1.2
   refine (congrArg ((x8 K h).baseHom ≫ ·) hbn).trans ?_
   refine (assoc (Spec.map (ofHom (yg K (Nat.succ_le_succ h)))) (Spec.map (ofHom (x9 K (n+1))))
     (eqToHom eP.symm)).symm.trans (congrArg (· ≫ eqToHom eP.symm) ?_);rw[← Spec.map_comp];congr 1
   exact hom_ext (vU K (Nat.succ_le_succ h))
lemma we {U V:Scheme.{0}} {X:Scheme.{0}ᵒᵖ ⥤ Type}
 (p:U⟶V) [Etale p] [Surjective p] (e:yoneda.obj V⟶X) (he:IsSpaceEtaleCover e) :
 IsSpaceEtaleCover (yoneda.map p≫e):=fun T t=>by
 obtain ⟨Q,q₁,q₂y,hpb,hqet,v8⟩:=he T t;have _:Etale q₁:=hqet;have _:Surjective q₁:=v8
 let q₂:Q⟶V:=yonedaEquiv q₂y;have hq₂:yoneda.map q₂ = q₂y:=xK q₂y
 have uG:IsPullback (yoneda.map q₁) (yoneda.map q₂) t e:=hq₂.symm▸hpb
 have kw:=yt (of_hasPullback q₂ p)
 exact ⟨pullback q₂ p,pullback.fst q₂ p≫q₁,yoneda.map (pullback.snd q₂ p),
  by rw[yoneda.map_comp];exact kw.paste_horiz uG,inferInstance,inferInstance⟩
lemma wc {U V:Scheme.{0}} {X:Scheme.{0}ᵒᵖ ⥤ Type}
 (p:U⟶V) [Etale p] (e:yoneda.obj V⟶X) (he:IsSpaceEtaleCover e) :
 HasSchematicProp @Etale (yoneda.map p≫e):=fun T t=>by
 obtain ⟨Q,q₁,q₂y,hpb,hqet,_⟩:=he T t;have _:Etale q₁:=hqet;let q₂:Q⟶V:=yonedaEquiv q₂y
 have uG:IsPullback (yoneda.map q₁) (yoneda.map q₂) t e :=(xK q₂y).symm▸hpb
 have kw:=yt (of_hasPullback q₂ p)
 exact ⟨pullback q₂ p,pullback.fst q₂ p≫q₁,yoneda.map (pullback.snd q₂ p),
  by rw[yoneda.map_comp];exact kw.paste_horiz uG,inferInstance⟩
lemma vJ {R:Type} [CommRing R] [IsNoetherianRing R]
 (P:RelBigPair) (fR:P.space⟶yoneda.obj (Spec (.of R)))
 (eP:P.base=Spec (.of R)) (hfR:P.hom≫yoneda.map (eqToHom eP)=fR) :
 ∃ (B:Type) (_:CommRing B) (α:R →+* B)
  (eW:yoneda.obj (Spec (.of B))⟶P.space) (_:IsSpaceEtaleCover eW)
  (_:xv P.lineBundle ⟨Spec (.of B),eW⟩),
  eW≫fR=yoneda.map (Spec.map (ofHom α)) ∧
  RingHom.Flat α ∧ RingHom.FiniteType α ∧ IsNoetherianRing B:=by
 have _:IsIso (eqToHom eP):=inferInstance;obtain ⟨U₀,eU₀,g₀,heU₀,hg₀,hfl₀⟩:=P.isFlat
 have _:Flat g₀:=hfl₀;obtain ⟨U₁,eU₁,g₁,heU₁,hg₁,qeS₁⟩:=P.isProper.2.2.1
 have _:LocallyOfFiniteType g₁:=qeS₁;obtain ⟨U₀₁,p₀,p₁y,qaC,hp₀et,hp₀surj⟩:=heU₁ U₀ eU₀
 have _:Etale p₀:=hp₀et;have _:Surjective p₀:=hp₀surj;let p₁:U₀₁ ⟶ U₁:=yonedaEquiv p₁y
 have hp₁y:yoneda.map p₁ = p₁y:=xK p₁y
 have hp₁et:Etale p₁:=by
  obtain ⟨Q,q₁,q₀y,qbW,hq₁et,_⟩:=heU₀ U₁ eU₁;have _:Etale q₁:=hq₁et
  let i1:yoneda.obj U₀₁ ⟶ yoneda.obj Q:=qbW.lift p₁y (yoneda.map p₀) qaC.w.symm
  let i2:yoneda.obj Q⟶yoneda.obj U₀₁:=qaC.lift q₀y (yoneda.map q₁) qbW.w.symm
  have h12:i1≫i2 = 𝟙 _:=qaC.hom_ext (by rw[assoc,lift_fst,lift_snd,id_comp])
   (by rw[assoc,lift_snd,lift_fst,id_comp])
  have h21:i2≫i1 = 𝟙 _:=qbW.hom_ext (by rw[assoc,lift_fst,lift_snd,id_comp])
   (by rw[assoc,lift_snd,lift_fst,id_comp])
  have _:IsIso (yoneda.map (yonedaEquiv i1)):=by
   rw[xK];exact ⟨i2,h12,h21⟩
  have _:IsIso (yonedaEquiv i1):=isIso_of_fully_faithful yoneda _
  have kG:yonedaEquiv i1≫q₁ = p₁:=yoneda.map_injective (by
   rw[yoneda.map_comp,xK,lift_fst,hp₁y])
  rw[← kG];infer_instance
 let e₀₁:yoneda.obj U₀₁ ⟶ P.space:=yoneda.map p₀ ≫ eU₀
 have he₀₁:IsSpaceEtaleCover e₀₁:=we p₀ eU₀ heU₀;let g₀₁:U₀₁ ⟶ Spec (.of R):=p₀ ≫ g₀ ≫ eqToHom eP
 have hg₀₁:yoneda.map g₀₁ = e₀₁ ≫ fR:=by
  dsimp only[g₀₁,e₀₁];rw[yoneda.map_comp,yoneda.map_comp,hg₀,← hfR,assoc,assoc]
 have hg₀₁_eq:g₀₁ = p₁ ≫ g₁ ≫ eqToHom eP:=yoneda.map_injective (by
  dsimp only[g₀₁]
  rw[yoneda.map_comp,yoneda.map_comp,yoneda.map_comp,yoneda.map_comp,
   ← assoc (yoneda.map p₀),hg₀,← assoc (yoneda.map p₁),hg₁,hp₁y]
  simp only[← assoc,qaC.w])
 have _:Flat g₀₁:=by dsimp only[g₀₁];infer_instance
 have _:LocallyOfFiniteType g₀₁:=by rw[hg₀₁_eq];infer_instance
 have hloc:∀ x:U₀₁, ∃ (Bx:Type) (_:CommRing Bx) (αx:R →+* Bx) (jx:Spec (.of Bx)⟶U₀₁),
  Etale jx∧x∈Set.range jx.base ∧
  jx≫g₀₁ = Spec.map (ofHom αx) ∧
  RingHom.Flat αx∧RingHom.FiniteType αx ∧
  Nonempty (xv P.lineBundle ⟨Spec (.of Bx),yoneda.map jx≫e₀₁⟩) :=
  fun x=>by
   obtain ⟨Wx,kx,hket,⟨wx,hwx⟩,⟨ex,hex⟩⟩:=P.isLineBundle ⟨U₀₁,e₀₁⟩ x;have _:Etale kx.1:=hket
   obtain ⟨Ax,hAx,hwxA,_⟩:=exists_isAffineOpen_mem_and_subset (x:=wx) (U := ⊤) trivial
   let Bx:Type := Γ(Wx.dom,Ax);let jx:Spec (.of Bx)⟶U₀₁:=hAx.isoSpec.inv≫Ax.ι ≫ kx.1
   have _:Etale jx:=by dsimp only[jx];infer_instance
   let hx:Spec (.of Bx)⟶Spec (.of R):=jx≫g₀₁;have hfl:Flat hx:=inferInstance
   have qeS:LocallyOfFiniteType hx:=inferInstance
   let αhom:CommRingCat.of R⟶CommRingCat.of Bx :=
    (ΓSpecIso (.of R)).inv≫hx.appTop≫(ΓSpecIso (.of Bx)).hom
   have hα_spec:hx=Spec.map αhom:=(z1 hx).symm;have hα_fl:RingHom.Flat αhom.hom:=qC hx
   have hα_ft:RingHom.FiniteType αhom.hom:=wj hx
   let kB:(⟨Spec (.of Bx),yoneda.map jx≫e₀₁⟩:SpaceOver P.space)⟶Wx :=
    ⟨hAx.isoSpec.inv≫Ax.ι,by
     have hkx:yoneda.map kx.1≫e₀₁ = Wx.map:=kx.2
     dsimp only[jx];rw[← assoc (hAx.isoSpec.inv),yoneda.map_comp (hAx.isoSpec.inv≫Ax.ι),assoc,hkx]⟩
   exact ⟨Bx,inferInstance, αhom.hom,jx,inferInstance,⟨hAx.isoSpec.hom.base ⟨wx,hwxA⟩,by
     dsimp only[jx];change ((hAx.isoSpec.hom≫hAx.isoSpec.inv)≫Ax.ι ≫ kx.1).base ⟨wx,hwxA⟩=x
     rw[Iso.hom_inv_id,id_comp];exact hwx⟩,
    hα_spec,hα_fl,hα_ft,⟨xk kB ⟨ex,hex⟩⟩⟩
 classical
 choose Bx hBcr αx jx hjx_et hjx_mem hjx_g hα_fl hα_ft htriv using hloc
 have _:IsAffine P.base:=eP.symm▸(inferInstance:IsAffine (Spec (.of R)))
 obtain ⟨Vqc,eV,qds,heV⟩:=P.isProper.2.1 P.base inferInstance (𝟙 P.base) P.space P.hom
  (𝟙 P.space) (by rw[yoneda.map_id];exact IsPullback.of_id_snd)
 have _:CompactSpace Vqc:=qds
 have qab:∀ x:U₀₁,HasSchematicProp @Etale (yoneda.map (jx x)≫e₀₁):=fun x =>
  let _:Etale (jx x):=hjx_et x
  wc (jx x) e₀₁ he₀₁
 choose Px px qx hpbx hpx_et using fun x=>qab x Vqc eV
 have qcf:∀ x:U₀₁,IsOpen (Set.range (px x).base):=fun x =>
  let _:Etale (px x):=hpx_et x
  (px x).isOpenMap.isOpen_range
 have qdR:(Set.univ:Set Vqc) ⊆ ⋃ x:U₀₁,Set.range (px x).base:=fun v _=>by
  obtain ⟨Q,q₁,q₂y,hpbQ,_,v8⟩:=he₀₁ Vqc eV;obtain ⟨z,rfl⟩:=v8.1 v;let q₂:Q⟶U₀₁:=yonedaEquiv q₂y
  have hq₂:yoneda.map q₂ = q₂y:=xK q₂y;let x:U₀₁:=q₂.base z;obtain ⟨w,hw⟩:=hjx_mem x
  have _:Etale (jx x):=hjx_et x
  obtain ⟨zw,hzw1,_⟩:=Scheme.Pullback.exists_preimage_pullback z w hw.symm
  let l:pullback q₂ (jx x)⟶Px x:=yonedaEquiv ((hpbx x).lift
   (yoneda.map (pullback.fst q₂ (jx x)≫q₁))
   (yoneda.map (pullback.snd q₂ (jx x)))
   (by rw[yoneda.map_comp,assoc,hpbQ.w,← hq₂,← assoc,
        ← yoneda.map_comp,pullback.condition,yoneda.map_comp,assoc]))
  have hlp:l≫px x=pullback.fst q₂ (jx x)≫q₁:=yoneda.map_injective (by
   rw[yoneda.map_comp,xK];exact lift_fst _ _ _ _)
  refine Set.mem_iUnion.mpr ⟨x,l.base zw, ?_⟩
  change (l≫px x).base zw=q₁.base z;rw[hlp];exact congrArg q₁.base hzw1
 obtain ⟨S,hS⟩:=isCompact_univ.elim_finite_subcover _ qcf qdR;let r:=S.card
 let idx:Fin r→U₀₁:=fun i=>(S.equivFin.symm i).1;let Bi:Fin r→Type:=fun i=>Bx (idx i)
 let _:∀ i,CommRing (Bi i):=fun i=>hBcr (idx i)
 let gi:∀ i:Fin r,yoneda.obj (Spec (.of (Bi i)))⟶P.space :=
  fun i=>yoneda.map (jx (idx i))≫e₀₁
 let eW:=yv P.isSpace Bi gi
 have heW:IsSpaceEtaleCover eW:=ui P.isSpace Bi gi (fun i=>qab (idx i))
  (fun T t y=>by
   obtain ⟨Q,q₁,q₂y,hpbQ,_,v8⟩:=heV T t;obtain ⟨z,rfl⟩:=v8.1 y;let q₂:Q⟶Vqc:=yonedaEquiv q₂y
   have hq₂:yoneda.map q₂ = q₂y:=xK q₂y;have zh:=hS (Set.mem_univ (q₂.base z))
   simp only[Set.mem_iUnion] at zh;obtain ⟨x,hxS,w,hw⟩:=zh;let i:Fin r:=S.equivFin ⟨x,hxS⟩
   have hi:idx i=x:=by simp[idx,i]
   obtain ⟨w',hw'⟩:∃ w':Px (idx i),(px (idx i)).base w'=q₂.base z:=by
    rw[hi];exact ⟨w,hw⟩
   clear w hw;rename' w'=>w,hw'=>hw
   have _:Etale (px (idx i)):=hpx_et (idx i)
   obtain ⟨zw,hzw1,_⟩:=Scheme.Pullback.exists_preimage_pullback z w hw.symm
   let kw:=yt (of_hasPullback q₂ (px (idx i)))
   have qeT:IsPullback (yoneda.map q₁) (yoneda.map q₂) t eV:=hq₂.symm▸hpbQ
   let qxi:Px (idx i)⟶Spec (.of (Bi i)):=yonedaEquiv (qx (idx i))
   have qeL:IsPullback (yoneda.map (px (idx i))) (yoneda.map qxi) eV (gi i) :=
    (xK (qx (idx i))).symm▸hpbx (idx i)
   obtain ⟨V',p',q'y,uG,_⟩:=qab (idx i) T t;let q':V'⟶Spec (.of (Bi i)):=yonedaEquiv q'y
   have qcI:IsPullback (yoneda.map p') (yoneda.map q') t (gi i) :=(xK q'y).symm▸uG
   let l:pullback q₂ (px (idx i))⟶V' :=
    yonedaEquiv (qcI.lift (yoneda.map (pullback.fst _ _ ≫ q₁))
     (yoneda.map (pullback.snd _ _ ≫ qxi)) (by
      rw[yoneda.map_comp,yoneda.map_comp,assoc,qeT.w,← assoc,kw.w,assoc,qeL.w,← assoc]))
   have hlp:l≫p'=pullback.fst _ _ ≫ q₁:=yoneda.map_injective (by
    rw[yoneda.map_comp,xK];exact lift_fst _ _ _ _)
   exact ⟨i,V',p',q',qcI,l.base zw,by
    have:=congrArg (fun k=>k.base zw) hlp
    exact this.trans (congrArg q₁.base hzw1)⟩)
 let e₀:=vt P.isSpace P.lineBundle Bi gi (fun i=>(htriv (idx i)).some)
 let _:∀ i:Fin r,Algebra R (Bi i):=fun i=>(αx (idx i)).toAlgebra
 have _:∀ i:Fin r,Module.Flat R (Bi i):=fun i=>hα_fl (idx i)
 let α:R →+* (∀ i:Fin r,Bi i):=RingHom.pi fun i => αx (idx i)
 have hα_eq:algebraMap R (∀ i:Fin r,Bi i) = α:=rfl;have hfl:RingHom.Flat α:=hα_eq▸qap Bi R
 have hft:RingHom.FiniteType α:=hα_eq▸wK Bi R (fun i=>hα_ft (idx i))
 have qdF:IsNoetherianRing (∀ i:Fin r,Bi i) :=qH Bi R (fun i=>hα_ft (idx i))
 have qeV:eW≫fR=yoneda.map (Spec.map (ofHom α)):=by
  rw[← xK (eW≫fR)];apply congrArg yoneda.map
  obtain ⟨_,_,hu⟩:=zr (x5 Bi) (zb Bi) (fun h=>yF Bi h) (fun i=>(x5 Bi i).ι ≫ Spec.map (ofHom α))
  have heq:yonedaEquiv (eW≫fR)=Spec.map (ofHom α) :=
   (hu _ fun i=>by
    apply (cancel_epi (y5 Bi i).inv).mp;rw[← assoc,A7.zKι]
    have h1:yf Bi i≫yonedaEquiv (eW≫fR) =
     yonedaEquiv (yoneda.map (yf Bi i)≫eW≫fR):=by
     apply yoneda.map_injective;rw[yoneda.map_comp,xK,xK]
    rw[h1,← assoc,xX];dsimp only[gi]
    rw[assoc,← hg₀₁,← yoneda.map_comp,hjx_g (idx i),← assoc,A7.zKι];dsimp only[yf]
    rw[← Spec.map_comp];apply yoneda.map_injective;rw[xK];rfl).trans (hu _ fun _=>rfl).symm
  exact heq
 exact ⟨∀ i:Fin r,Bi i,inferInstance, α,eW,heW,e₀,qeV,hfl,hft,qdF⟩
lemma vN (K:Type) [Field K] (Phat:RelBigPair) (eP:Phat.base=Spec (.of (PowerSeries K)))
 (α:∀ n : ℕ,xG K n⟶Phat)
 (hα_base:∀ n : ℕ,(α n).baseHom = Spec.map (ofHom (x9 K (n+1)))≫eqToHom eP.symm)
 (hα_compat:∀ (k n : ℕ) (h:k≤n),x8 K h ≫ α n = α k)
 (B:Type) [CommRing B] [IsNoetherianRing B]
 (αRB:PowerSeries K →+* B)
 (eW:yoneda.obj (Spec (.of B))⟶Phat.space) (heW:IsSpaceEtaleCover eW)
 (e₀:xv Phat.lineBundle ⟨Spec (.of B),eW⟩)
 (vl:eW≫(Phat.hom≫yoneda.map (eqToHom eP)) = yoneda.map (Spec.map (ofHom αRB)))
 (m : ℕ) (hm:1≤m) (b:B)
 (kF:∀ (Q:Scheme.{0}) (q₁ q₂:Q⟶Spec (.of B)) (hq:yoneda.map q₁ ≫ eW=yoneda.map q₂ ≫ eW),
  q₂.appTop.hom ((ΓSpecIso (.of B)).inv.hom b) = (x4 Phat.lineBundle e₀ q₁ q₂ hq)^m *
    q₁.appTop.hom ((ΓSpecIso (.of B)).inv.hom b)) :
 b=0:=by
 let R:=PowerSeries K;let fR:Phat.space⟶yoneda.obj (Spec (.of R)):=Phat.hom≫yoneda.map (eqToHom eP)
 let W:=Spec (.of B);let hW:W⟶Spec (.of R):=Spec.map (ofHom αRB);let X₀:R:=PowerSeries.X
 let xB:B := αRB X₀;let toB:B →+* Γ(W, ⊤):=(ΓSpecIso (.of B)).inv.hom
 let σ:=ud Phat.lineBundle eW heW e₀ m (toB b) kF
 have qdc:∀ n : ℕ,b∈(Ideal.span ({xB}:Set B))^n:=fun n=>by
  cases n with
  | zero=>rw[pow_zero,Ideal.one_eq_top];trivial
  | succ k =>
    rw[span_singleton_pow];let Bk:=B⧸Ideal.span ({xB^(k+1)}:Set B)
    let kl:B →+* Bk:=Ideal.Quotient.mk _
    have w5:∀ r:R,x9 K (k+1) r=0→kl (αRB r)=0 :=
     fun r hr=>by
      have qdw:X₀ ^ (k+1)∣r:=by
       rw[PowerSeries.X_pow_dvd_iff];intro j hj
       have hc:=zd K hj (∑ i∈range (k+1),
         Polynomial.C (PowerSeries.coeff (R:=K) i r)*Polynomial.X^i)
       change uF K hj (x9 K (k+1) r) = _ at hc;rw[hr,map_zero] at hc;refine Eq.trans ?_ hc.symm
       simp[Polynomial.finsetSum_coeff,Polynomial.coeff_X_pow,hj]
      obtain ⟨q,rfl⟩:=qdw;rw[map_mul,map_pow,eq_zero_iff_mem]
      exact mem_span_singleton.mpr ⟨αRB q,rfl⟩
    have yR:Function.Surjective (x9 K (k+1)):=fun z=>by
     obtain ⟨p,rfl⟩:=mk_surjective z
     refine ⟨∑ i∈range (k+1),PowerSeries.C (p.coeff i)*PowerSeries.X^i, ?_⟩
     change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ p
     have kE:∀ j < k+1,
      PowerSeries.coeff (R:=K) j (∑ i∈range (k+1),PowerSeries.C (p.coeff i)*PowerSeries.X^i) =
      p.coeff j:=fun j hj=>by
      simp[map_sum,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow,hj]
     have qcz:(∑ i∈range (k+1),
      Polynomial.C (PowerSeries.coeff (R:=K) i
       (∑ l∈range (k+1),PowerSeries.C (p.coeff l)*PowerSeries.X^l)) *
      Polynomial.X^i) =
      ∑ i∈range (k+1),Polynomial.C (p.coeff i)*Polynomial.X^i :=
      sum_congr rfl fun i hi=>by rw[kE i (mem_range.mp hi)]
     rw[qcz,Ideal.Quotient.eq,mem_span_singleton,Polynomial.X_pow_dvd_iff];intro j hj
     simp[Polynomial.coeff_sub,Polynomial.finsetSum_coeff,Polynomial.coeff_X_pow,hj]
    let αk:xA K (k+1) →+* Bk :=
     { toFun:=fun z=>kl (αRB (yR z).choose)
       map_one':=by
        have h0:x9 K (k+1) ((yR 1).choose - 1)=0:=by
         rw[map_sub,(yR 1).choose_spec,map_one,sub_self]
        have:=w5 _ h0;rwa[map_sub,map_sub,map_one,map_one,sub_eq_zero] at this
       map_zero':=by
        have h0:x9 K (k+1) (yR 0).choose=0 :=(yR 0).choose_spec;exact w5 _ h0
       map_add':=fun z₁ z₂=>by
        have h0:x9 K (k+1) ((yR (z₁ + z₂)).choose - ((yR z₁).choose+(yR z₂).choose)) =
         0:=by
         rw[map_sub,map_add,(yR _).choose_spec,(yR _).choose_spec,(yR _).choose_spec,sub_self]
        have:=w5 _ h0
        rwa[map_sub,map_sub,map_add,map_add,sub_eq_zero] at this
       map_mul':=fun z₁ z₂=>by
        have h0:x9 K (k+1) ((yR (z₁ * z₂)).choose - ((yR z₁).choose*(yR z₂).choose)) =
         0:=by
         rw[map_sub,map_mul,(yR _).choose_spec,(yR _).choose_spec,(yR _).choose_spec,sub_self]
        have:=w5 _ h0
        rwa[map_sub,map_sub,map_mul,map_mul,sub_eq_zero] at this }
    have hαk_comp : αk.comp (x9 K (k+1))=kl.comp αRB :=
     RingHom.ext fun r=>by
      have h0:x9 K (k+1) ((yR (x9 K (k+1) r)).choose -
       r)=0:=by rw[map_sub,(yR _).choose_spec,sub_self]
      have:=w5 _ h0;rwa[map_sub,map_sub,sub_eq_zero] at this
    let Wk:Scheme.{0}:=Spec (.of Bk);let ιk:Wk⟶W:=Spec.map (ofHom kl)
    let hk:Wk⟶(xG K k).base:=Spec.map (ofHom αk)
    have hwk:yoneda.map hk≫yoneda.map (α k).baseHom =
     (yoneda.map ιk≫eW)≫Phat.hom:=by
     rw[hα_base k];refine (yoneda.map_comp hk (Spec.map (ofHom (x9 K (k+1)))≫eqToHom
       eP.symm)).symm.trans ?_;change yoneda.map (Spec.map (ofHom αk)≫Spec.map (ofHom (x9 K
       (k+1)))≫eqToHom eP.symm) = _;rw[← assoc,← Spec.map_comp,
      show ofHom (x9 K (k+1))≫ofHom αk = ofHom αRB≫ofHom kl from hom_ext hαk_comp,
      Spec.map_comp,yoneda.map_comp,yoneda.map_comp,assoc,
      ← vl]
     have he1:yoneda.map (eqToHom eP)≫yoneda.map (eqToHom eP.symm) = 𝟙 (yoneda.obj Phat.base):=by
      rw[← yoneda.map_comp,eqToHom_trans,eqToHom_refl,yoneda.map_id]
     simp only[assoc];rw[he1,comp_id]
    let eWk:yoneda.obj Wk⟶(xG K k).space :=
     (α k).isCart.lift (yoneda.map hk) (yoneda.map ιk≫eW) hwk
    have qex:eWk≫(α k).spaceHom=yoneda.map ιk≫eW:=lift_snd _ _ _ _
    let β:=x8 K (Nat.le_add_right k (2*m)) ≫ α (k+2*m)
    have hβα : β = α k:=hα_compat k (k+2*m) (Nat.le_add_right k (2*m))
    let Tk:SpaceOver (xG K k).space:=⟨Wk,eWk⟩
    let eTk:xv (xG K k).lineBundle Tk :=
     uH β.lineIso Tk
      (xk (⟨ιk,by rw[hβα,qex]⟩:(⟨Wk,eWk ≫ β.spaceHom⟩:SpaceOver Phat.space)⟶⟨W,eW⟩) e₀)
    have q5:=vA K k m hm (α (k+2*m)) eW heW e₀ σ Tk eTk;dsimp only at q5
    let iov:(⟨Wk,eWk ≫ β.spaceHom⟩:SpaceOver Phat.space)⟶⟨W,eW⟩ :=
     ⟨ιk,by rw[hβα,qex]⟩
    have qbK:xz β.lineIso Tk eTk=xk iov e₀ :=
     Subtype.ext (AddEquiv.apply_symm_apply (β.lineIso.1 Tk) _)
    rw[qbK,← x3 Phat.lineBundle eW heW e₀ σ iov e₀,zP] at q5
    have hmk0:kl b=0:=by
     have:=congrArg (ΓSpecIso (.of Bk)).hom.hom q5
     rw[map_zero] at this
     have hnat:(ΓSpecIso (.of Bk)).hom.hom ((Spec.map (ofHom kl)).appTop.hom ((ΓSpecIso (.of
       B)).inv.hom b))=kl b:=by
      have h1:(ΓSpecIso (.of B)).inv≫(Spec.map (ofHom kl)).appTop≫(ΓSpecIso (.of Bk)).hom=ofHom
        kl:=by
       rw[← assoc,← ΓSpecIso_inv_naturality,assoc,Iso.inv_hom_id,comp_id]
      exact congr_hom h1 b
     exact hnat.symm.trans this
    exact (eq_zero_iff_mem (I:=Ideal.span {xB^(k+1)})).mp hmk0
 let I:Ideal B:=Ideal.span ({xB}:Set B)
 have qe5:b∈⨅ n : ℕ,I^n • (⊤:Submodule B B) :=
  (Submodule.mem_iInf _).mpr fun n=>by rw[Ideal.smul_top_eq_map];simpa using qdc n
 obtain ⟨⟨r,hrI⟩,hrb⟩:=(Ideal.mem_iInf_smul_pow_eq_bot_iff I b).mp qe5;let J:Ideal B:=vT b
 have h1mr:1 - r∈J:=by
  show (1 - r)*b=0;rw[sub_mul,one_mul];exact sub_eq_zero.mpr hrb.symm
 have qdK:∀ (Q:Scheme.{0}) (r₁ r₂:Q⟶W),IsPullback (yoneda.map r₁) (yoneda.map r₂) eW eW →
  Ideal.map ((ΓSpecIso (.of B)).inv≫r₁.appTop).hom J =
   Ideal.map ((ΓSpecIso (.of B)).inv≫r₂.appTop).hom J :=
  fun Q r₁ r₂ hpbQ=>by
   have _:IsAffine Q :=
    let _:IsAffine Phat.base:=eP.symm▸(inferInstance:IsAffine (Spec (.of R)))
    yX Phat.hom Phat.isProper.1 hpbQ
   have qgj:Etale r₁:=by
    obtain ⟨Q',p',q'y,uG,kT,_⟩:=heW W eW;have _:Etale p':=kT
    let i1:yoneda.obj Q⟶yoneda.obj Q':=uG.lift (yoneda.map r₁) (yoneda.map r₂) hpbQ.w
    let i2:yoneda.obj Q'⟶yoneda.obj Q:=hpbQ.lift (yoneda.map p') q'y uG.w
    have _:IsIso (yoneda.map (yonedaEquiv i1)):=by
     rw[xK]
     exact ⟨i2,hpbQ.hom_ext (by simp[i1,i2]) (by simp[i1,i2]),
      uG.hom_ext (by simp[i1,i2]) (by simp[i1,i2])⟩
    have _:IsIso (yonedaEquiv i1):=isIso_of_fully_faithful yoneda _
    have kG:yonedaEquiv i1≫p'=r₁:=yoneda.map_injective (by
     rw[yoneda.map_comp,xK,lift_fst])
    rw[← kG];infer_instance
   have qgb:Etale r₂:=by
    obtain ⟨Q',p',q'y,uG,kT,_⟩:=heW W eW;have _:Etale p':=kT
    let i1:yoneda.obj Q⟶yoneda.obj Q' :=
     uG.lift (yoneda.map r₂) (yoneda.map r₁) hpbQ.w.symm
    let i2:yoneda.obj Q'⟶yoneda.obj Q:=hpbQ.lift q'y (yoneda.map p') uG.w.symm
    have _:IsIso (yoneda.map (yonedaEquiv i1)):=by
     rw[xK]
     exact ⟨i2,hpbQ.hom_ext (by simp[i1,i2]) (by simp[i1,i2]),
      uG.hom_ext (by simp[i1,i2]) (by simp[i1,i2])⟩
    have _:IsIso (yonedaEquiv i1):=isIso_of_fully_faithful yoneda _
    have kG:yonedaEquiv i1≫p'=r₂:=yoneda.map_injective (by
     rw[yoneda.map_comp,xK,lift_fst])
    rw[← kG];infer_instance
   have qbU:RingHom.Flat ((ΓSpecIso (.of B)).inv≫r₁.appTop).hom :=
    (respectsIso.cancel_left_isIso _ _).mpr (appTop @Flat r₁ inferInstance)
   have hfl2:RingHom.Flat ((ΓSpecIso (.of B)).inv≫r₂.appTop).hom :=
    (respectsIso.cancel_left_isIso _ _).mpr (appTop @Flat r₂ inferInstance)
   rw[vw _ qbU b,vw _ hfl2 b]
   have kH:((ΓSpecIso (.of B)).inv≫r₂.appTop).hom b = (x4 Phat.lineBundle e₀ r₁ r₂ hpbQ.w)^m *
     ((ΓSpecIso (.of B)).inv≫r₁.appTop).hom b:=kF Q r₁ r₂ hpbQ.w
   have hu:IsUnit ((x4 Phat.lineBundle e₀ r₁ r₂ hpbQ.w)^m) :=
    (IsUnit.of_mul_eq_one _ (ki Phat.lineBundle e₀ r₁ r₂ hpbQ.w)).pow m
   ext c;change c * _ = 0↔c * _ = 0;rw[kH];constructor
   · intro hc;rw[← mul_assoc,mul_comm c,mul_assoc,hc,mul_zero]
   · intro hc;rw[← mul_assoc,mul_comm c,mul_assoc] at hc;exact hu.mul_right_eq_zero.mp hc
 have _:IsAffine Phat.base:=eP.symm▸(inferInstance:IsAffine (Spec (.of R)))
 have qeX:IsSpaceSeparated fR:=fun T u₁ u₂ hu =>
  Phat.isProper.1 T u₁ u₂ ((cancel_mono (yoneda.map (eqToHom eP))).mp
   (by simpa only[fR,assoc] using hu))
 obtain ⟨Z,iZ,hZsp,qdI,himg⟩ :=zX Phat.isSpace fR qeX eW heW J qdK
 have hcl:IsClosed (spaceImage (iZ≫fR)) :=
  Phat.isProper.2.2.2 (Spec (.of R)) (eqToHom eP.symm) Phat.space fR (𝟙 Phat.space) (by
    refine ⟨⟨by dsimp only[fR];simp[← yoneda.map_comp]⟩,⟨PullbackCone.IsLimit.mk _ (fun s=>s.snd)
      (fun s=>by
       have:=congrArg (· ≫ yoneda.map (eqToHom eP)) s.condition
       simpa only[fR,assoc,← yoneda.map_comp,eqToHom_trans,eqToHom_refl,
        yoneda.map_id,comp_id] using this.symm)
      (fun s=>comp_id s.snd)
      (fun _ _ _ h2=>h2.trans (comp_id _).symm)⟩⟩)
   Z iZ hZsp qdI
 have qcq:v9 K ∉ spaceImage (iZ≫fR):=by
  rw[himg];rintro ⟨𝔭,hJ𝔭,h𝔭⟩
  have qdx:xB ∈ 𝔭.asIdeal:=by
   have kz:X₀ ∈ (v9 K).asIdeal:=by
    exact subset_span rfl
   have h1:(Spec.map ((ΓSpecIso (.of R)).inv ≫
    (yonedaEquiv (eW≫fR)).appTop≫(ΓSpecIso (.of B)).hom)).base 𝔭 =
    v9 K:=by
    have heq:yonedaEquiv (eW≫fR)=hW:=by
     rw[vl];exact apply_symm_apply _ _
    have h2:Spec.map ((ΓSpecIso (.of R)).inv≫hW.appTop ≫
     (ΓSpecIso (.of B)).hom)=hW:=by
     dsimp only[hW];rw[← Scheme.ΓSpecIso_inv_naturality_assoc,Iso.inv_hom_id,comp_id]
    have hhW:yonedaEquiv (eW≫fR)=hW:=by rw[vl];exact apply_symm_apply _ _
    rw[heq,h2,← hhW];exact h𝔭
   rw[← h1] at kz;have hheq:yonedaEquiv (eW≫fR)=hW:=by rw[vl];exact apply_symm_apply _ _
   have hαeq:((ΓSpecIso (.of R)).inv≫hW.appTop ≫
    (ΓSpecIso (.of B)).hom).hom X₀ = xB:=by
    dsimp only[hW];rw[← Scheme.ΓSpecIso_inv_naturality_assoc,Iso.inv_hom_id,comp_id];rfl
   rw[hheq] at kz;change _ ∈ 𝔭.asIdeal at kz;rwa[hαeq] at kz
  have qdN:r ∈ 𝔭.asIdeal:=(Ideal.span_singleton_le_iff_mem 𝔭.asIdeal).mpr qdx hrI
  have qdi:(1:B) ∈ 𝔭.asIdeal:=by
   have := 𝔭.asIdeal.add_mem (hJ𝔭 h1mr) qdN;rwa[sub_add_cancel] at this
  exact 𝔭.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ qdi isUnit_one)
 have kj:spaceImage (iZ≫fR) = ∅:=wO K hcl qcq
 have qd8:J=⊤:=by
  by_contra hne
  obtain ⟨𝔪,h𝔪,hJ𝔪⟩:=Ideal.exists_le_maximal J hne;have _:=h𝔪.isPrime
  have zh:(yonedaEquiv (eW≫fR)).base ⟨𝔪,h𝔪.isPrime⟩∈spaceImage (iZ≫fR):=by
   rw[himg];exact ⟨⟨𝔪,h𝔪.isPrime⟩,hJ𝔪,rfl⟩
  rw[kj] at zh;exact zh
 have qO:b=0:=by
  have h1J:(1:B)∈J:=qd8.symm▸trivial;change 1*b=0 at h1J;rwa[one_mul] at h1J
 exact qO
lemma vy {Z:Scheme.{0}} {A:CommRingCat.{0}} {u₁ u₂:Z⟶Spec A}
 (h:(ΓSpecIso A).inv≫u₁.appTop=(ΓSpecIso A).inv≫u₂.appTop):u₁ = u₂:=by
 have h':∀ u:Z⟶Spec A,(ΓSpec.adjunction.homEquiv Z (op A)).symm u =
   Quiver.Hom.op ((ΓSpecIso A).inv≫u.appTop):=fun u=>by
  obtain ⟨χ,rfl⟩:=(ΓSpec.adjunction.homEquiv Z (op A)).surjective u;rw[symm_apply_apply]
  exact congrArg Quiver.Hom.op (ΓSpecIso_inv_ΓSpec_adjunction_homEquiv (B:=A) χ.unop).symm
 exact (ΓSpec.adjunction.homEquiv Z (op A)).symm.injective
  ((h' u₁).trans ((congrArg Quiver.Hom.op h).trans (h' u₂).symm))
lemma qn {R B:Type} [CommRing R] [CommRing B] (αRB:R →+* B) (X₀:R)
 (F:Type) [CommRing F] [Algebra R F] [IsLocalization.Away X₀ F]
 {Q:Scheme.{0}} (a:Q⟶Spec (.of F)) (b:Q⟶Spec (.of B))
 (hab:a≫Spec.map (ofHom (algebraMap R F)) = b≫Spec.map (ofHom αRB)) :
 let xB := αRB X₀;let BF:=Away xB;let _:Algebra R BF:=((algebraMap B BF).comp αRB).toAlgebra
 let αFB:F →+* BF:=IsLocalization.Away.lift (S:=F) (g:=algebraMap R BF) X₀
  (algebraMap_isUnit xB)
 ∃! l:Q⟶Spec (.of BF),l≫Spec.map (ofHom αFB)=a ∧
  l≫Spec.map (ofHom (algebraMap B BF))=b:=by
 intro xB BF _ αFB;let W:Scheme.{0}:=Spec (.of B);let hW:W⟶Spec (.of R):=Spec.map (ofHom αRB)
 let ιF:Spec (.of F)⟶Spec (.of R):=Spec.map (ofHom (algebraMap R F))
 let WF:Scheme.{0}:=Spec (.of BF);let jW:WF⟶W:=Spec.map (ofHom (algebraMap B BF))
 let hWF:WF⟶Spec (.of F):=Spec.map (ofHom αFB)
 have uz:IsUnit (((ΓSpecIso (.of B)).inv≫b.appTop).hom xB):=by
  have h1:(ΓSpecIso (.of R)).inv≫(b≫hW).appTop =
   ofHom αRB≫(ΓSpecIso (.of B)).inv≫b.appTop:=by
   dsimp only[hW];rw[comp_appTop,← assoc,← ΓSpecIso_inv_naturality,assoc]
  have h2:(ΓSpecIso (.of R)).inv≫(a ≫ ιF).appTop =
   ofHom (algebraMap R F)≫(ΓSpecIso (.of F)).inv≫a.appTop:=by
   dsimp only[ιF];rw[comp_appTop,← assoc,← ΓSpecIso_inv_naturality,assoc]
  have heq:=congrArg (fun φ=>CommRingCat.Hom.hom φ X₀) (h1.symm.trans (by rw[← hab,h2]))
  change ((ΓSpecIso (.of B)).inv≫b.appTop).hom xB =
   ((ΓSpecIso (.of F)).inv≫a.appTop).hom (algebraMap R F X₀) at heq
  rw[heq];exact (algebraMap_isUnit X₀).map _
 let φBF:BF →+* Γ(Q, ⊤):=IsLocalization.Away.lift xB uz
 let kW:=fun {A:Type} [CommRing A] (u:Q⟶Spec (.of A)) =>
  ((ΓSpecIso (.of A)).inv≫u.appTop).hom
 let l:Q⟶WF:=(ΓSpec.adjunction.homEquiv Q (op (.of BF))) (op (ofHom φBF))
 have kD:(ΓSpecIso (.of BF)).inv≫l.appTop=ofHom φBF :=
  ΓSpecIso_inv_ΓSpec_adjunction_homEquiv (ofHom φBF)
 have hlj:l≫jW=b:=vy (by
  dsimp only[jW];rw[comp_appTop,← assoc,← ΓSpecIso_inv_naturality,assoc,kD]
  have hle:∀ c:B, φBF (algebraMap B BF c)=((ΓSpecIso (.of B)).inv≫b.appTop).hom c :=
   lift_eq (S:=BF) (g:=((ΓSpecIso (.of B)).inv≫b.appTop).hom) xB uz
  exact hom_ext (RingHom.ext hle))
 have hlf:l≫hWF=a:=vy (by
  dsimp only[hWF];rw[comp_appTop,← assoc,← ΓSpecIso_inv_naturality,assoc,kD]
  refine hom_ext (ringHom_ext (powers X₀) (RingHom.ext fun r => ?_))
  have hlF:ofHom αFB≫ofHom φBF =
   (ΓSpecIso (.of F)).inv≫(l≫hWF).appTop:=by
   dsimp only[hWF];rw[comp_appTop,← assoc, ← ΓSpecIso_inv_naturality,assoc,kD]
  dsimp only[RingHom.comp_apply];change (ofHom αFB≫ofHom φBF).hom (algebraMap R F r) = _;rw[hlF]
  have h1:=congrArg (fun φ=>CommRingCat.Hom.hom φ r) (by
    have q1:hWF ≫ ιF=jW≫hW:=by
     dsimp only[hWF, ιF,jW,hW];rw[← Spec.map_comp,← Spec.map_comp]
     exact congrArg Spec.map (hom_ext (RingHom.ext fun r' =>
      lift_eq (S:=F) X₀ (algebraMap_isUnit xB) r'))
    show (ΓSpecIso (.of R)).inv≫(l≫hWF ≫ ιF).appTop = (ΓSpecIso (.of R)).inv≫(a ≫ ιF).appTop
    rw[q1,← assoc,hlj,hab])
  have uM:∀ u:Q⟶Spec (.of F),((ΓSpecIso (.of R)).inv≫(u ≫ ιF).appTop).hom r =
    ((ΓSpecIso (.of F)).inv≫u.appTop).hom (algebraMap R F r):=fun u=>by
   dsimp only[ιF];rw[comp_appTop,← assoc,← ΓSpecIso_inv_naturality];rfl
  have h1':((ΓSpecIso (.of R)).inv≫((l≫hWF) ≫ ιF).appTop).hom r =
   ((ΓSpecIso (.of R)).inv≫(a ≫ ιF).appTop).hom r:=by rw[assoc];exact h1
  exact (uM (l≫hWF)).symm.trans (h1'.trans (uM a)))
 refine ⟨l,⟨hlf,hlj⟩,fun l' ⟨_,hlj'⟩=>vy ?_⟩
 rw[kD];apply hom_ext;refine ringHom_ext (powers xB) (RingHom.ext fun c => ?_)
 have hc:=congrArg (fun φ=>CommRingCat.Hom.hom φ c)
  (congrArg (fun u=>(ΓSpecIso (.of B)).inv≫u.appTop) hlj')
 dsimp only[jW] at hc;rw[comp_appTop,← assoc,← ΓSpecIso_inv_naturality,assoc] at hc
 exact hc.trans (lift_eq (S:=BF) (g:=((ΓSpecIso (.of B)).inv≫b.appTop).hom) xB uz c).symm
lemma wl {F BF:Type} [Field F] [CommRing BF] [Nontrivial BF]
 [Algebra F BF] [Algebra.FiniteType F BF] {XF:Scheme.{0}ᵒᵖ ⥤ Type}
 (eWF:yoneda.obj (Spec (.of BF))⟶XF) (zv:IsSpaceEtaleCover eWF) :
 ∃ d : ℕ,spaceKrullDim XF=((d : ℕ∞):WithBot ℕ∞):=by
 let WF:Scheme.{0}:=Spec (.of BF)
 have hge:(0:WithBot ℕ∞)≤spaceKrullDim XF:=by
  let u:{V:SpaceOver XF // IsSpaceEtale V.map} :=
   ⟨⟨WF,eWF⟩,fun T t=>let ⟨Q,p,q,hpb,het,_⟩:=zv T t;⟨Q,p,q,hpb,het⟩⟩
  refine le_trans ?_ (le_iSup (fun w:{V:SpaceOver XF // IsSpaceEtale V.map} =>
   topologicalKrullDim w.1.dom) u)
  change (0:WithBot ℕ∞)≤topologicalKrullDim (PrimeSpectrum BF)
  rw[topologicalKrullDim_eq_ringKrullDim];exact ringKrullDim_nonneg_of_nontrivial
 have hle:spaceKrullDim XF≤ringKrullDim BF:=iSup_le fun ⟨V,hVet⟩=>by
  obtain ⟨Q,p,qy,hpbQ,hpet,qbv⟩:=zv V.dom V.map;have _:Etale p:=hpet;have _:Surjective p:=qbv
  let q:Q⟶WF:=yonedaEquiv qy
  have hq_et:Etale q:=by
   obtain ⟨Q',p',q'y,uG,kT⟩:=hVet WF eWF;have _:Etale p':=kT
   let i1:yoneda.obj Q⟶yoneda.obj Q':=uG.lift qy (yoneda.map p) hpbQ.w.symm
   let i2:yoneda.obj Q'⟶yoneda.obj Q:=hpbQ.lift q'y (yoneda.map p') uG.w.symm
   have _:IsIso (yoneda.map (yonedaEquiv i1)):=by
    rw[xK]
    exact ⟨i2,hpbQ.hom_ext (by rw[assoc,lift_fst,lift_snd,id_comp])
      (by rw[assoc,lift_snd,lift_fst,id_comp]),
     uG.hom_ext (by rw[assoc,lift_fst,lift_snd,id_comp]) (by rw[assoc,lift_snd,lift_fst,id_comp])⟩
   have _:IsIso (yonedaEquiv i1):=isIso_of_fully_faithful yoneda _
   have kG:yonedaEquiv i1≫p'=q:=yoneda.map_injective (by
    rw[yoneda.map_comp,xK,lift_fst,xK])
   rw[← kG];infer_instance
  have w1:∀ z:V.dom, ∃ Oz:V.dom.Opens,z∈Oz ∧
   topologicalKrullDim Oz≤ringKrullDim BF:=fun z=>by
   obtain ⟨Oz,hOz,hzO,_⟩:=exists_isAffineOpen_mem_and_subset (x:=z) (U := ⊤) trivial
   have _:IsAffine (Oz:Scheme.{0}):=hOz;have _:CompactSpace (Oz:Scheme.{0}):=inferInstance
   have qft:∀ y:(Oz:Scheme.{0}), ∃ Aq:Q.Opens,IsAffineOpen Aq ∧
    Aq≤p ⁻¹ᵁ Oz∧y.1∈Set.range (Aq.ι ≫ p).base:=fun y=>by
    obtain ⟨qy',hqy'⟩:=qbv.1 y.1
    obtain ⟨Aq,hAq,hqyA,qby⟩:=exists_isAffineOpen_mem_and_subset
     (x:=qy') (U:=p ⁻¹ᵁ Oz) (by show p.base qy'∈Oz;rw[hqy'];exact y.2)
    exact ⟨Aq,hAq,qby,⟨qy',hqyA⟩,hqy'⟩
   choose Aq hAq qby hAqmem using qft
   let pO:∀ y:(Oz:Scheme.{0}),(Aq y:Scheme.{0})⟶(Oz:Scheme.{0}) :=
    fun y=>p.resLE Oz (Aq y) (qby y)
   have qaV:∀ y,Etale (pO y):=fun y =>
    MorphismProperty.of_postcomp @Etale (W':=@Etale) (pO y) Oz.ι inferInstance
     (by dsimp only[pO];rw[resLE_comp_ι];infer_instance)
   have qbN:∀ y,IsOpen (Set.range (pO y).base):=fun y =>
    let _:=qaV y;(pO y).isOpenMap.isOpen_range
   have qbZ:(Set.univ:Set (Oz:Scheme.{0})) ⊆
    ⋃ y:(Oz:Scheme.{0}),Set.range (pO y).base:=fun y _=>by
    obtain ⟨w,hw⟩:=hAqmem y
    exact Set.mem_iUnion.mpr ⟨y,w,Subtype.ext (by
     change (pO y≫Oz.ι).base w=y.1;dsimp only[pO];rw[resLE_comp_ι];exact hw)⟩
   classical
   obtain ⟨Sy,hSy⟩:=isCompact_univ.elim_finite_subcover _ qbN qbZ;let ry:=Sy.card
   let iy:Fin ry→(Oz:Scheme.{0}):=fun i=>(Sy.equivFin.symm i).1
   let Ei:Fin ry→Type:=fun i => Γ(Q,Aq (iy i));let _:∀ i,CommRing (Ei i):=fun i=>inferInstance
   let φi:∀ i:Fin ry, Γ((Oz:Scheme.{0}), ⊤) →+* Ei i:=fun i =>
    ((pO (iy i)).appTop≫(Aq (iy i)).topIso.hom).hom
   have hφi_fl:∀ i,RingHom.Flat (φi i):=fun i=>by
    have _:IsAffine (Aq (iy i):Scheme.{0}):=hAq (iy i)
    exact (respectsIso.cancel_right_isIso _ _).mpr (appTop @Flat (pO (iy i))
      (let _:=qaV (iy i);inferInstance))
   let _:∀ i,Algebra Γ((Oz:Scheme.{0}), ⊤) (Ei i):=fun i=>(φi i).toAlgebra
   have _:∀ i,Module.Flat Γ((Oz:Scheme.{0}), ⊤) (Ei i):=fun i=>hφi_fl i
   let φtot : Γ((Oz:Scheme.{0}), ⊤) →+* (∀ i:Fin ry,Ei i):=RingHom.pi φi
   have hφtot_fl:RingHom.Flat φtot:=qap Ei Γ((Oz:Scheme.{0}), ⊤)
   have hφtot_surj:Function.Surjective (PrimeSpectrum.comap φtot):=fun 𝔭=>by
    let y0:(Oz:Scheme.{0}):=(Oz:Scheme.{0}).isoSpec.inv.base 𝔭;have hm:=hSy (Set.mem_univ y0)
    simp only[Set.mem_iUnion] at hm;obtain ⟨y,hyS,w,hw⟩:=hm;let i:Fin ry:=Sy.equivFin ⟨y,hyS⟩
    have hi:iy i=y:=by simp[iy,i]
    have h':∀ (y':(Oz:Scheme.{0})) (hy':y'=y), ∃ w':(Aq y':Scheme.{0}),(pO y').base w'=y0:=by
     rintro _ rfl;exact ⟨w,hw⟩
    obtain ⟨w',hw'⟩:=h' (iy i) hi;let 𝔮i:PrimeSpectrum (Ei i):=(hAq (iy i)).isoSpec.hom.base w'
    refine ⟨PrimeSpectrum.comap (uR Ei i) 𝔮i, ?_⟩
    have kG:(hAq (iy i)).isoSpec.hom≫Spec.map (ofHom (φi i)) =
     pO (iy i)≫(Oz:Scheme.{0}).isoSpec.hom:=by
     change (hAq (iy i)).isoSpec.hom≫Spec.map ((pO (iy i)).appTop≫(Aq (iy i)).topIso.hom) =
       _;rw[Spec.map_comp,← assoc]
     have ha:(hAq (iy i)).isoSpec.hom≫Spec.map (Aq (iy i)).topIso.hom =
      (Aq (iy i):Scheme.{0}).toSpecΓ:=by
      rw[IsAffineOpen.isoSpec_hom,Scheme.Opens.toSpecΓ,assoc,
       ← Spec.map_comp,Iso.hom_inv_id,Spec.map_id,comp_id]
     rw[ha,← toSpecΓ_naturality (pO (iy i))];rfl
    change ((hAq (iy i)).isoSpec.hom≫Spec.map (ofHom (φi i))).base w' = 𝔭
    rw[kG];change (Oz:Scheme.{0}).isoSpec.hom.base ((pO (iy i)).base w') = 𝔭;rw[hw']
    change ((Oz:Scheme.{0}).isoSpec.inv≫(Oz:Scheme.{0}).isoSpec.hom).base 𝔭 = 𝔭
    rw[Iso.inv_hom_id];rfl
   have qa9:ringKrullDim (∀ i:Fin ry,Ei i)≤ringKrullDim BF:=by
    rw[← topologicalKrullDim_eq_ringKrullDim]
    refine yC (x5 Ei)
     (fun x=>(mem_iSup (s:=x5 Ei) (x:=x)).mp ((zb Ei).symm▸trivial)) _ fun i => ?_
    refine (zV (y5 Ei i)).trans_le ?_
    change topologicalKrullDim (PrimeSpectrum (Ei i))≤ringKrullDim BF
    rw[topologicalKrullDim_eq_ringKrullDim]
    let gq:Spec (.of (Ei i))⟶WF:=(hAq (iy i)).isoSpec.inv≫(Aq (iy i)).ι ≫ q
    have _:IsAffine (Aq (iy i):Scheme.{0}):=hAq (iy i)
    have qcX:Etale gq:=by dsimp only[gq];infer_instance
    let ψ:BF →+* Ei i :=
     (((ΓSpecIso (.of BF)).inv≫gq.appTop)≫(ΓSpecIso (.of (Ei i))).hom).hom
    have hψet:RingHom.Etale ψ :=(RingHom.Etale.respectsIso.cancel_right_isIso _ _).mpr
      ((RingHom.Etale.respectsIso.cancel_left_isIso _ _).mpr (appTop @Etale gq qcX))
    exact z5 ψ hψet
   refine ⟨Oz,hzO, ?_⟩
   have qb9:topologicalKrullDim (Oz:Scheme.{0}) =
    ringKrullDim Γ((Oz:Scheme.{0}), ⊤) :=
    (zV (Oz:Scheme.{0}).isoSpec).trans (topologicalKrullDim_eq_ringKrullDim _)
   exact qb9.trans_le ((uf φtot hφtot_fl hφtot_surj).trans qa9)
  exact yC (fun z:V.dom=>(w1 z).choose) (fun z=>⟨z,(w1 z).choose_spec.1⟩) _
   (fun z=>(w1 z).choose_spec.2)
 have hlt:spaceKrullDim XF < ⊤ :=lt_of_le_of_lt hle (um F BF)
 cases hs:spaceKrullDim XF with
 | bot=>rw[hs] at hge;exact absurd hge (WithBot.not_coe_le_bot 0)
 | coe n =>
   cases n with
   | top=>rw[hs] at hlt;exact False.elim (lt_irrefl _ hlt)
   | coe d=>exact ⟨d,rfl⟩
lemma vB {F:Type} [Field F] {XF:Scheme.{0}ᵒᵖ ⥤ Type}
 {fF:XF⟶yoneda.obj (Spec (.of F))} (LF:SpaceModule XF) {WF:Scheme.{0}}
 (eWF:yoneda.obj WF⟶XF) (zv:IsSpaceEtaleCover eWF)
 (e₀F:xv LF ⟨WF,eWF⟩) (m : ℕ)
 (σF:GlobalSections F fF (yB LF eWF zv e₀F m))
 (h0:xD LF eWF zv e₀F (σF.1 ⟨WF,eWF⟩) e₀F=0) : σF=0 :=
 Subtype.ext (funext fun T=>Subtype.ext (show (σF.1 T).1=0 by
  let PT:SpaceOver XF :=
   ⟨xR eWF zv T,yoneda.map (xi eWF zv T)≫T.map⟩
  let pT:PT⟶T:=⟨xi eWF zv T,rfl⟩
  let qT:PT⟶⟨WF,eWF⟩ :=
   ⟨xr eWF zv T,(xj eWF zv T).w.symm⟩
  have hPT0:xD LF eWF zv e₀F (σF.1 PT) (xk qT e₀F)=0:=by
   rw[← x3 LF eWF zv e₀F σF qT e₀F,h0,map_zero]
  have wG:=xZ LF eWF zv e₀F (σF.1 PT) (xk qT e₀F);rw[hPT0,map_zero] at wG
  have qce:(σF.1 PT).1=0 :=((q2 LF _ _).isUnit.pow m).mul_right_eq_zero.mp wG.symm
  have qd1:(xy eWF zv pT).appTop.hom (σF.1 T).1=0 :=(congrArg Subtype.val (σF.2 pT)).trans qce
  have hcoh:(xi eWF zv PT).appTop.hom (σF.1 T).1=0:=by
   have hc:=(σF.1 T).2 _ (xy eWF zv pT) (xi eWF zv PT) (xJ eWF zv pT)
   rw[qd1,mul_zero] at hc;exact hc
  exact yr eWF zv PT (hcoh.trans (map_zero _).symm)))
lemma vd {X:Scheme.{0}ᵒᵖ ⥤ Type} (L:SpaceModule X)
 {W PF:Scheme.{0}} {eW:yoneda.obj W⟶X} (e₀:xv L ⟨W,eW⟩)
 {m₀:yoneda.obj PF⟶X} (f₁ f₂:PF⟶W) (hm:m₀ = yoneda.map f₂ ≫ eW)
 (hf1:yoneda.map f₁ ≫ eW=m₀) :
 xn L (xk (⟨f₂,hm.symm⟩:(⟨PF,m₀⟩:SpaceOver X)⟶⟨W,eW⟩) e₀)
  (xk (⟨f₁,hf1⟩:(⟨PF,m₀⟩:SpaceOver X)⟶⟨W,eW⟩) e₀).1 =
 x4 L e₀ f₁ f₂ (hf1.trans hm):=by
 rw[← yU L hm.symm,xT];dsimp only[x4,xk]
 have ha:reindexMor hm.symm≫(⟨f₂,hm.symm⟩:(⟨PF,m₀⟩:SpaceOver X)⟶⟨W,eW⟩) =
  ⟨f₂,rfl⟩:=Subtype.ext (id_comp _)
 rw[ha,← map_comp_apply]
 exact congrArg (fun u=>xn L _ (L.presheaf.map u e₀.1))
  (congrArg Quiver.Hom.op (Subtype.ext (id_comp _)))
lemma uZ {X XF:Scheme.{0}ᵒᵖ ⥤ Type} {pX:XF⟶X}
 {L:SpaceModule X} {LF:SpaceModule XF} (eLF:PullbackModIso pX LF L)
 {W WF PF:Scheme.{0}} {eW:yoneda.obj W⟶X} {eWF:yoneda.obj WF⟶XF}
 {jW:WF⟶W} (zv:eWF≫pX=yoneda.map jW≫eW)
 (e₀:xv L ⟨W,eW⟩) (e₀F:xv LF ⟨WF,eWF⟩)
 (he₀F:e₀F=uH eLF _ (xk (⟨jW,zv.symm⟩:(⟨WF,eWF≫pX⟩:SpaceOver X)⟶⟨W,eW⟩) e₀))
 (q₁F q₂F:PF⟶WF) (hqF:yoneda.map q₁F≫eWF=yoneda.map q₂F≫eWF)
 {P:Scheme.{0}} (jP:PF⟶P) (q₁ q₂:P⟶W)
 (hq1:q₁F≫jW=jP≫q₁) (hq2:q₂F≫jW=jP≫q₂)
 (hq:yoneda.map q₁ ≫ eW=yoneda.map q₂ ≫ eW) :
 xn LF (xk (⟨q₂F,rfl⟩:(⟨PF,yoneda.map q₂F≫eWF⟩:SpaceOver XF)⟶⟨WF,eWF⟩) e₀F)
  (xk (⟨q₁F,hqF⟩:(⟨PF,yoneda.map q₂F≫eWF⟩:SpaceOver XF)⟶⟨WF,eWF⟩) e₀F).1 =
 jP.appTop.hom (x4 L e₀ q₁ q₂ hq):=by
 let PFov:SpaceOver XF:=⟨PF,yoneda.map q₂F≫eWF⟩
 let e₀W:=xk (⟨jW,zv.symm⟩:(⟨WF,eWF≫pX⟩:SpaceOver X)⟶⟨W,eW⟩) e₀;rw[z9,← uh eLF PFov]
 have wI:∀ (f:PF⟶WF) (hf:yoneda.map f≫eWF=PFov.map),
  (xz eLF PFov (xk (⟨f,hf⟩:PFov⟶⟨WF,eWF⟩) e₀F)).1 =
  (xk (⟨f≫jW,by
   show (yoneda.map f≫yoneda.map jW)≫eW=PFov.map≫pX
   rw[assoc,← zv,← assoc,hf]⟩ :
   (⟨PF,PFov.map≫pX⟩:SpaceOver X)⟶⟨W,eW⟩) e₀).1:=fun f hf=>by
  rw[he₀F]
  change eLF.1 PFov (LF.presheaf.map (Quiver.Hom.op (⟨f,hf⟩:PFov⟶⟨WF,eWF⟩))
   ((eLF.1 ⟨WF,eWF⟩).symm e₀W.1)) = _
  rw[eLF.2.1 (⟨f,hf⟩:PFov⟶⟨WF,eWF⟩),AddEquiv.apply_symm_apply]
  exact (map_comp_apply L.presheaf _ _ e₀.1).symm
 have hm:PFov.map≫pX=yoneda.map (q₂F≫jW)≫eW:=by
  dsimp only[PFov];rw[assoc,zv,← assoc,← yoneda.map_comp]
 have hp2:xz eLF PFov (xk (⟨q₂F,rfl⟩:PFov⟶⟨WF,eWF⟩) e₀F) =
  xk (⟨q₂F≫jW,hm.symm⟩:(⟨PF,PFov.map≫pX⟩:SpaceOver X)⟶⟨W,eW⟩) e₀ :=
  Subtype.ext (wI q₂F rfl)
 refine (congrArg (fun b=>xn L b _) hp2).trans ?_
 refine (congrArg (xn L _) (wI q₁F hqF)).trans ?_
 exact (vd L e₀ (q₁F≫jW) (q₂F≫jW) hm _).trans (yS L e₀ hq1 hq2 _ _)
lemma u4 {B:Type} [CommRing B] {P:Scheme.{0}} [IsAffine P] (xB:B) (xC : Γ(P, ⊤)) (q:P⟶Spec (.of B))
 (hx:IsUnit (((algebraMap Γ(P, ⊤) (Away xC)).comp ((ΓSpecIso (.of B)).inv≫q.appTop).hom) xB)) :
 Spec.map (ofHom
  (IsLocalization.Away.lift (S:=Away xB) xB hx)) ≫
  Spec.map (ofHom (algebraMap B (Away xB))) =
 (Spec.map (ofHom (algebraMap Γ(P, ⊤) (Away xC))) ≫
  P.isoSpec.inv)≫q:=by
 have h1:Spec.map (ofHom
  (IsLocalization.Away.lift (S:=Away xB) xB hx)) ≫
  Spec.map (ofHom (algebraMap B (Away xB))) =
  Spec.map (ofHom (algebraMap Γ(P, ⊤) (Away xC))) ≫
   Spec.map ((ΓSpecIso (.of B)).inv≫q.appTop):=by
  rw[← Spec.map_comp,← Spec.map_comp];congr 1;apply hom_ext
  exact RingHom.ext fun c=>lift_eq (S:=Away xB) xB hx c
 have hq:P.isoSpec.inv≫q=Spec.map ((ΓSpecIso (.of B)).inv≫q.appTop):=by
  rw[Iso.inv_comp_eq,Spec.map_comp]
  change q=P.toSpecΓ ≫ Spec.map q.appTop≫Spec.map (ΓSpecIso (.of B)).inv
  rw[← Scheme.toSpecΓ_naturality_assoc q];simp
 rw[h1,assoc,hq]
lemma u8 (K:Type) [Field K] (Phat:RelBigPair) (eP:Phat.base=Spec (.of (PowerSeries K)))
 (α:∀ n : ℕ,xG K n⟶Phat)
 (hα_base:∀ n : ℕ,(α n).baseHom = Spec.map (ofHom (x9 K (n+1)))≫eqToHom eP.symm)
 (hα_compat:∀ k n : ℕ,(h:k≤n)→x8 K h ≫ α n = α k)
 (B:Type) [CommRing B] [IsNoetherianRing B] (αRB:PowerSeries K →+* B)
 (eW:yoneda.obj (Spec (.of B))⟶Phat.space) (heW:IsSpaceEtaleCover eW)
 (e₀:xv Phat.lineBundle ⟨Spec (.of B),eW⟩)
 (vl:eW≫Phat.hom≫yoneda.map (eqToHom eP) = yoneda.map (Spec.map (ofHom αRB)))
 (qK:∀ b:B, αRB PowerSeries.X*b=0→b=0)
 (F:Type) [Field F] [Algebra (PowerSeries K) F]
 [IsLocalization.Away (PowerSeries.X:PowerSeries K) F]
 {XF:Scheme.{0}ᵒᵖ ⥤ Type}
 (fF:XF⟶yoneda.obj (Spec (.of F))) (pX:XF⟶Phat.space)
 (hpbF:IsPullback fF pX
  (yoneda.map (Spec.map (ofHom (algebraMap (PowerSeries K) F))≫eqToHom eP.symm))
  Phat.hom)
 (eWF:yoneda.obj (Spec (.of (Away (αRB PowerSeries.X))))⟶XF)
 (zv:IsSpaceEtaleCover eWF)
 (qc:eWF≫pX = yoneda.map (Spec.map (ofHom (algebraMap B (Away (αRB PowerSeries.X)))))≫eW)
 (LF:SpaceModule XF) (eLF:PullbackModIso pX LF Phat.lineBundle)
 (m : ℕ) (hm1:1≤m)
 (e₀F:xv LF ⟨Spec (.of (Away (αRB PowerSeries.X))),eWF⟩)
 (he₀F:e₀F=uH eLF _ (xk (⟨Spec.map (ofHom (algebraMap B (Away (αRB PowerSeries.X)))),
   qc.symm⟩:(⟨_,eWF≫pX⟩:SpaceOver Phat.space)⟶⟨Spec (.of B),eW⟩) e₀)) :
 Subsingleton (GlobalSections F fF (yB LF eWF zv e₀F m)):=by
 let R:Type:=PowerSeries K
 let fR:Phat.space⟶yoneda.obj (Spec (.of R)):=Phat.hom≫yoneda.map (eqToHom eP)
 let W:Scheme.{0}:=Spec (.of B);let hW:W⟶Spec (.of R):=Spec.map (ofHom αRB);let X₀:R:=PowerSeries.X
 let xB:B := αRB X₀;let ιF:Spec (.of F)⟶Spec (.of R):=Spec.map (ofHom (algebraMap R F))
 let ιF':Spec (.of F)⟶Phat.base := ιF≫eqToHom eP.symm;let BF:Type:=Away xB
 let WF:Scheme.{0}:=Spec (.of BF);let jW:WF⟶W:=Spec.map (ofHom (algebraMap B BF))
 let MF':=yB LF eWF zv e₀F m;refine ⟨fun σ₁ σ₂ => ?_⟩
 suffices hzero:∀ σF:GlobalSections F fF MF', σF=0 by
  exact sub_eq_zero.mp (hzero (σ₁ - σ₂))
 intro σF
 let aF:BF:=(ΓSpecIso (.of BF)).hom.hom
  (xD LF eWF zv e₀F (σF.1 ⟨WF,eWF⟩) e₀F)
 obtain ⟨⟨_,N₀,rfl⟩,b₀,hb₀⟩ :
  ∃ (s:powers xB) (b₀:B),aF*algebraMap B BF s.1=algebraMap B BF b₀:=by
  obtain ⟨⟨b₀,s⟩,hs⟩:=IsLocalization.mk'_surjective (powers xB) aF
  exact ⟨s,b₀,by rw[← hs];exact mk'_spec BF b₀ s⟩
 let P:Scheme.{0}:=xR eW heW ⟨W,eW⟩;let q₁:P⟶W:=xi eW heW ⟨W,eW⟩;let q₂:P⟶W:=xr eW heW ⟨W,eW⟩
 have kh:IsPullback (yoneda.map q₁) (yoneda.map q₂) eW eW :=xj eW heW ⟨W,eW⟩
 have _:IsAffine Phat.base:=eP.symm▸(inferInstance:IsAffine (Spec (.of R)))
 have _:IsAffine P :=yX Phat.hom Phat.isProper.1 kh
 let toB:B →+* Γ(W, ⊤):=(ΓSpecIso (.of B)).inv.hom;let φ₁:B →+* Γ(P, ⊤):=q₁.appTop.hom.comp toB
 let φ₂:B →+* Γ(P, ⊤):=q₂.appTop.hom.comp toB
 have qeU:q₁ ≫ hW=q₂ ≫ hW:=yoneda.map_injective (by
  rw[yoneda.map_comp,yoneda.map_comp,← vl];simp only[← assoc,kh.w])
 let xC : Γ(P, ⊤) := φ₁ xB
 have qah : φ₂ xB=xC:=by
  have h1:∀ q:P⟶W,((ΓSpecIso (.of R)).inv≫(q≫hW).appTop).hom X₀ = q.appTop.hom (toB xB) :=
   fun q=>by
    dsimp only[hW,toB,xB];rw[comp_appTop,← assoc,← ΓSpecIso_inv_naturality];rfl
  exact (h1 q₂).symm.trans ((congrArg (fun u:P⟶Spec (.of R)=>((ΓSpecIso (.of R)).inv≫u.appTop).hom
    X₀) qeU.symm).trans (h1 q₁))
 let CF:Type:=Away xC;let PF:Scheme.{0}:=Spec (.of CF)
 let jP:PF⟶P:=Spec.map (ofHom (algebraMap Γ(P, ⊤) CF))≫P.isoSpec.inv
 have qck:∀ c : Γ(P, ⊤),
  (ΓSpecIso (.of CF)).hom.hom (jP.appTop.hom c)=algebraMap Γ(P, ⊤) CF c:=fun c=>by
  dsimp only[jP]
  have h1:P.isoSpec.inv.appTop ≫(Spec.map (ofHom (algebraMap Γ(P, ⊤) CF))).appTop ≫
   (ΓSpecIso (.of CF)).hom=ofHom (algebraMap Γ(P, ⊤) CF):=by
   rw[ΓSpecIso_naturality,← assoc]
   have h2:P.isoSpec.inv.appTop≫(ΓSpecIso Γ(P, ⊤)).hom = 𝟙 Γ(P, ⊤):=by
    rw[← Scheme.toSpecΓ_appTop];change P.isoSpec.inv.appTop≫P.isoSpec.hom.appTop = 𝟙 Γ(P, ⊤)
    rw[← comp_appTop,Iso.hom_inv_id,id_appTop]
   exact (congrArg (· ≫ ofHom (algebraMap Γ(P, ⊤) CF)) h2).trans (id_comp _)
  rw[comp_appTop,← CommRingCat.comp_apply,assoc];exact congrArg (fun φ=>CommRingCat.Hom.hom φ c) h1
 have qcR:IsUnit (((algebraMap Γ(P, ⊤) CF).comp φ₁) xB) :=
  algebraMap_isUnit (S:=CF) xC
 let ψ₁F:BF →+* CF:=IsLocalization.Away.lift xB qcR
 have qbV:IsUnit (((algebraMap Γ(P, ⊤) CF).comp φ₂) xB):=by
  show IsUnit (algebraMap Γ(P, ⊤) CF (φ₂ xB));rw[qah];exact algebraMap_isUnit (S:=CF) xC
 let ψ₂F:BF →+* CF:=IsLocalization.Away.lift xB qbV;let q₁F:PF⟶WF:=Spec.map (ofHom ψ₁F)
 let q₂F:PF⟶WF:=Spec.map (ofHom ψ₂F);have qaf:q₁F≫jW=jP≫q₁:=u4 xB xC q₁ qcR
 have qad:q₂F≫jW=jP≫q₂:=u4 xB xC q₂ qbV
 have qaD:yoneda.map q₁F≫eWF=yoneda.map q₂F≫eWF:=hpbF.hom_ext (by
   have _:Mono ιF':=by
    dsimp only[ιF'];have _:Mono ιF:=by
     refine ⟨fun {Z} u₁ u₂ hu => ?_⟩
     apply vy;apply hom_ext;refine ringHom_ext (powers X₀) (RingHom.ext fun r => ?_)
     have hr:=congrArg (fun u=>((ΓSpecIso (.of R)).inv≫u.appTop).hom r) hu;dsimp only[ιF] at hr
     simp only[comp_appTop,← assoc,← ΓSpecIso_inv_naturality] at hr;exact hr
    infer_instance
   rw[← cancel_mono (yoneda.map ιF')]
   have uM:∀ (qF:PF⟶WF) (q:P⟶W),qF≫jW=jP≫q →((yoneda.map qF≫eWF)≫fF)≫yoneda.map ιF' =
     yoneda.map jP≫(yoneda.map q≫eW)≫Phat.hom:=fun qF q hqF=>by
    rw[assoc,assoc,hpbF.w,← assoc eWF,qc,assoc,
     ← assoc (yoneda.map qF),← yoneda.map_comp,hqF,yoneda.map_comp,
     assoc,assoc]
   rw[uM q₁F q₁ qaf,uM q₂F q₂ qad,kh.w])
  (by
   rw[assoc,assoc,qc,
   ← assoc,← assoc,← yoneda.map_comp,← yoneda.map_comp,
   qaf,qad,yoneda.map_comp jP q₁,yoneda.map_comp jP q₂,
   assoc,assoc,kh.w])
 let uP : Γ(P, ⊤):=x4 Phat.lineBundle e₀ q₁ q₂ kh.w
 have qdj:algebraMap Γ(P, ⊤) CF (φ₂ b₀)=algebraMap Γ(P, ⊤) CF (uP^m * φ₁ b₀):=by
  let PFov:SpaceOver XF:=⟨PF,yoneda.map q₂F≫eWF⟩;let k1:PFov⟶⟨WF,eWF⟩:=⟨q₁F,qaD⟩
  let k2:PFov⟶⟨WF,eWF⟩:=⟨q₂F,rfl⟩;have hn1:=x3 LF eWF zv e₀F σF k1 e₀F
  have hn2:=x3 LF eWF zv e₀F σF k2 e₀F
  have hch:=zq LF eWF zv e₀F (σF.1 PFov) (xk k1 e₀F) (xk k2 e₀F)
  have qee:xD LF eWF zv e₀F (σF.1 ⟨WF,eWF⟩) e₀F =
   (ΓSpecIso (.of BF)).inv.hom aF:=by
   dsimp only[aF];rw[← CommRingCat.comp_apply,Iso.hom_inv_id];rfl
  rw[← hn1,← hn2,qee] at hch;have qdG:=congrArg (ΓSpecIso (.of CF)).hom.hom hch
  have qcT:∀ (ψF:BF →+* CF) (z:BF),(ΓSpecIso (.of CF)).hom.hom ((Spec.map (ofHom ψF)).appTop.hom
     ((ΓSpecIso (.of BF)).inv.hom z)) = ψF z:=fun ψF z=>by
   have h1:(ΓSpecIso (.of BF)).inv≫(Spec.map (ofHom ψF)).appTop≫(ΓSpecIso (.of CF)).hom=ofHom ψF:=by
    rw[← assoc,← ΓSpecIso_inv_naturality,assoc,Iso.inv_hom_id,comp_id]
   exact congr_hom h1 z
  rw[map_mul,map_pow,qcT ψ₂F,qcT ψ₁F] at qdG
  have qdT:(ΓSpecIso (.of CF)).hom.hom (xn LF (xk k2 e₀F) (xk k1 e₀F).1) =
   algebraMap Γ(P, ⊤) CF uP:=by
   rw[← qck uP];congr 1;exact uZ eLF qc e₀ e₀F he₀F q₁F q₂F qaD jP q₁ q₂ qaf qad kh.w
  rw[qdT] at qdG;have wz:=congrArg (· * algebraMap Γ(P, ⊤) CF (xC^N₀)) qdG
  have h1 : ψ₁F aF*algebraMap Γ(P, ⊤) CF (xC^N₀)=algebraMap Γ(P, ⊤) CF (φ₁ b₀):=by
   have:=congrArg ψ₁F hb₀
   dsimp only at this;rw[map_mul,lift_eq (S:=BF),lift_eq (S:=BF)]
     at this;dsimp only[RingHom.comp_apply] at this;rw[RingHom.map_pow φ₁] at this;exact this
  have h2 : ψ₂F aF*algebraMap Γ(P, ⊤) CF (xC^N₀)=algebraMap Γ(P, ⊤) CF (φ₂ b₀):=by
   have:=congrArg ψ₂F hb₀
   dsimp only at this;rw[map_mul,lift_eq (S:=BF),lift_eq (S:=BF)]
     at this;dsimp only[RingHom.comp_apply] at this;rw[RingHom.map_pow φ₂,qah] at this;exact this
  rw[h2,mul_assoc,h1,← map_pow,← map_mul] at wz;exact wz
 obtain ⟨⟨_,N₁,rfl⟩,hN₁⟩ :=(eq_iff_exists (powers xC) CF).mp qdj;let b:B:=xB^N₁ * b₀
 have qcg:q₂.appTop.hom (toB b)=uP^m*q₁.appTop.hom (toB b):=by
  change φ₂ (xB^N₁ * b₀)=uP^m * φ₁ (xB^N₁ * b₀);rw[map_mul,map_pow,qah,map_mul,map_pow]
  refine hN₁.trans (by ring)
 have kF:∀ (Q:Scheme.{0}) (r₁ r₂:Q⟶W) (hr:yoneda.map r₁ ≫ eW=yoneda.map r₂ ≫ eW),
  r₂.appTop.hom (toB b) =
   (x4 Phat.lineBundle e₀ r₁ r₂ hr)^m*r₁.appTop.hom (toB b) :=
  fun Q r₁ r₂ hr=>by
   let l:Q⟶P:=yonedaEquiv (kh.lift (yoneda.map r₁) (yoneda.map r₂) hr)
   have hl1:l≫q₁ = r₁:=yoneda.map_injective (by
    rw[yoneda.map_comp,xK];exact lift_fst _ _ _ _)
   have hl2:l≫q₂ = r₂:=yoneda.map_injective (by
    rw[yoneda.map_comp,xK];exact lift_snd _ _ _ _)
   have hc1:l.appTop.hom (q₁.appTop.hom (toB b))=r₁.appTop.hom (toB b):=by rw[← hl1,comp_appTop];rfl
   have hc2:l.appTop.hom (q₂.appTop.hom (toB b))=r₂.appTop.hom (toB b):=by rw[← hl2,comp_appTop];rfl
   have hl:r₂.appTop.hom (toB b)=l.appTop.hom uP^m*r₁.appTop.hom (toB b):=by
    rw[← hc2,qcg,RingHom.map_mul,RingHom.map_pow,hc1]
   refine hl.trans ?_;congr 2;rw[z9];exact yS Phat.lineBundle e₀ hl1 hl2 _ _
 have qO:b=0:=vN K Phat eP α hα_base hα_compat B αRB eW heW e₀ vl m hm1 b kF
 have hb₀_zero:b₀ = 0:=by
  dsimp only[b] at qO
  have qaU:∀ n : ℕ,xB^n*b₀ = 0→b₀ = 0:=fun n=>by
   induction n with
   | zero=>rw[pow_zero,one_mul];exact id
   | succ n ih=>rw[pow_succ',mul_assoc];exact fun h=>ih (qK _ h)
  exact qaU N₁ qO
 have qa5:aF=0:=by
  rw[hb₀_zero,map_zero] at hb₀
  have hu:IsUnit (algebraMap B BF (xB^N₀)):=by
   rw[map_pow];exact (algebraMap_isUnit (S:=BF) xB).pow N₀
  dsimp only at hb₀;exact hu.mul_left_eq_zero.mp hb₀
 have qaM:xD LF eWF zv e₀F (σF.1 ⟨WF,eWF⟩) e₀F=0:=by
  have:xD LF eWF zv e₀F (σF.1 ⟨WF,eWF⟩) e₀F =
   (ΓSpecIso (.of BF)).inv.hom aF:=by
   dsimp only[aF];rw[← CommRingCat.comp_apply,Iso.hom_inv_id];rfl
  rw[this,qa5,map_zero]
 exact vB LF eWF zv e₀F m σF qaM
lemma wF {R B F:Type} [CommRing R] [CommRing B] [CommRing F]
 (αRB:R →+* B) (X₀:R) [Algebra R F] [IsLocalization.Away X₀ F]
 (hft:@Algebra.FiniteType R B _ _ αRB.toAlgebra) :
 let xB := αRB X₀;let BF:=Away xB;let _:Algebra R BF:=((algebraMap B BF).comp αRB).toAlgebra
 let αFB:F →+* BF:=IsLocalization.Away.lift (S:=F) (g:=algebraMap R BF) X₀
  (algebraMap_isUnit xB)
 let _:Algebra F BF := αFB.toAlgebra
 Algebra.FiniteType F BF:=by
 intro xB BF _ αFB _;let _:Algebra R B := αRB.toAlgebra;have hα_ft:Algebra.FiniteType R B:=hft
 classical
 obtain ⟨S,hS⟩:=hα_ft.out
 refine ⟨⟨S.image (algebraMap B BF) ∪ {invSelf xB},top_le_iff.mp fun z _ => ?_⟩⟩
 obtain ⟨⟨b,_,n,rfl⟩,rfl⟩:=IsLocalization.mk'_surjective (powers xB) z
 have hmk:IsLocalization.mk' BF b (⟨xB^n,n,rfl⟩:powers xB) =
  algebraMap B BF b*(invSelf xB)^n:=by
  rw[IsLocalization.mk'_eq_mul_mk'_one];congr 1
  have qdA:invSelf (S:=BF) xB^n *
   algebraMap B BF (xB^n)=1:=by
   rw[map_pow,← mul_pow,mul_comm,mul_invSelf,one_pow]
  exact mk'_eq_iff_eq_mul.mpr ((map_one (algebraMap B BF)).trans qdA.symm)
 change IsLocalization.mk' BF b (⟨xB^n,n,rfl⟩:powers xB) ∈ _;rw[hmk]
 refine Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _
  (Algebra.subset_adjoin (Finset.mem_union_right _ (Finset.mem_singleton_self _))) n)
 refine Algebra.adjoin_induction (fun s hs=>Algebra.subset_adjoin (Finset.mem_union_left _
   (Finset.mem_image_of_mem _ hs)))
  (fun r=>by
   have:algebraMap B BF (αRB r)=algebraMap F BF (algebraMap R F r) :=
    (lift_eq (S:=F) (g:=algebraMap R BF) X₀ (show IsUnit (algebraMap B BF xB) from algebraMap_isUnit
      xB) r).symm
   change algebraMap B BF (αRB r) ∈ _;rw[this];exact Subalgebra.algebraMap_mem _ _)
  (fun _ _ _ _ hu hv=>by rw[map_add];exact Subalgebra.add_mem _ hu hv)
  (fun _ _ _ _ hu hv=>by rw[map_mul];exact Subalgebra.mul_mem _ hu hv)
  (hS.symm▸trivial:b∈Algebra.adjoin R (S:Set B))
lemma vC {A B C:Scheme.{0}ᵒᵖ ⥤ Type} (u:A⟶C) (v:B⟶C) :
 ∃ (P:Scheme.{0}ᵒᵖ ⥤ Type) (fst:P⟶A) (snd:P⟶B),IsPullback fst snd u v:=by
 let P:Scheme.{0}ᵒᵖ ⥤ Type :=
  { obj:=fun T=>{p:A.obj T×B.obj T // u.app T p.1=v.app T p.2}
    map:=fun {T₁ T₂} k=>TypeCat.ofHom fun p =>⟨(A.map k p.1.1,B.map k p.1.2),by
      have h1:=congr_hom (u.naturality k) p.1.1;have h2:=congr_hom (v.naturality k) p.1.2
      exact h1.trans ((congrArg (C.map k) p.2).trans h2.symm)⟩
    map_id:=fun T=>ConcreteCategory.hom_ext _ _ fun p=>Subtype.ext (Prod.ext
     (congr_hom (A.map_id T) p.1.1)
     (congr_hom (B.map_id T) p.1.2))
    map_comp:=fun k₁ k₂=>ConcreteCategory.hom_ext _ _ fun p=>Subtype.ext (Prod.ext
     (congr_hom (A.map_comp k₁ k₂) p.1.1)
     (congr_hom (B.map_comp k₁ k₂) p.1.2)) }
 let fst:P⟶A:={ app:=fun _=>TypeCat.ofHom fun p=>p.1.1 }
 let snd:P⟶B:={ app:=fun _=>TypeCat.ofHom fun p=>p.1.2 }
 have hw:fst≫u=snd≫v :=NatTrans.ext (funext fun _=>ConcreteCategory.hom_ext _ _ fun p=>p.2)
 exact ⟨P,fst,snd,⟨⟨hw⟩,⟨PullbackCone.IsLimit.mk hw
  (fun s=>{ app:=fun T=>TypeCat.ofHom fun y =>⟨(s.fst.app T y,s.snd.app T y),
    congr_hom (NatTrans.congr_app s.condition T) y⟩ })
  (fun _=>rfl) (fun _=>rfl)
  (fun _ _ h1 h2=>NatTrans.ext (funext fun T=>ConcreteCategory.hom_ext _ _ fun y =>
   Subtype.ext (Prod.ext (congr_hom (NatTrans.congr_app h1 T) y)
    (congr_hom (NatTrans.congr_app h2 T) y))))⟩⟩⟩
theorem z2:¬ IsAlgebraicStack relBigPairProj:=by
 intro k8;obtain ⟨K,hKf,qfz,Phat,eP, α,hα_base,hα_compat⟩:=w7 k8
 let _:Field K:=hKf;let _:IsAlgClosed K:=qfz;let R:Type:=PowerSeries K
 have _:IsNoetherianRing R:=vF K
 let fR:Phat.space⟶yoneda.obj (Spec (.of R)):=Phat.hom≫yoneda.map (eqToHom eP)
 obtain ⟨B,hBcr, αRB,eW,heW,e₀,vl,hα_flat,hα_ft,qa6⟩ :=vJ Phat fR eP rfl
 let _:CommRing B:=hBcr;have _:IsNoetherianRing B:=qa6;let _:Algebra R B := αRB.toAlgebra
 have _:Module.Flat R B:=hα_flat;have _:Algebra.FiniteType R B:=hα_ft;let W:Scheme.{0}:=Spec (.of B)
 let hW:W⟶Spec (.of R):=Spec.map (ofHom αRB);let X₀:R:=PowerSeries.X;let xB:B := αRB X₀
 have qK:∀ b:B,xB*b=0→b=0:=fun b hb=>by
  let qb7:R →ₗ[R] R:=LinearMap.mulLeft R X₀
  have qdr:Injective qb7:=fun u v huv =>
   mul_left_cancel₀ (PowerSeries.X_ne_zero:(PowerSeries.X:PowerSeries K)≠0) huv
  have qdQ:=Module.Flat.lTensor_preserves_injective_linearMap (M:=B) qb7 qdr
  let eBR:TensorProduct R B R ≃ₗ[R] B:=TensorProduct.rid R B
  have h0:qb7.lTensor B (eBR.symm b)=qb7.lTensor B (eBR.symm 0):=by
   apply eBR.injective;simp only[map_zero];change eBR (b ⊗ₜ[R] (X₀ • (1:R)))=0
   rw[TensorProduct.tmul_smul,map_smul,TensorProduct.rid_tmul,one_smul,Algebra.smul_def];exact hb
  exact eBR.symm.injective (qdQ h0)
 have qc4:Nontrivial B:=by
  have _:Nontrivial (xA K 1):=y2 K 0
  have _:Nontrivial (MvPolynomial (Fin 2) (xA K 1)):=inferInstance
  let T0:Scheme.{0}:=Spec (.of (MvPolynomial (Fin 2) (xA K 1)))
  obtain ⟨z0⟩:Nonempty T0:=inferInstance
  obtain ⟨Q,q₁,q₂y,_,_,v8⟩:=heW T0 (yoneda.map (xp _ (zu K 0) 0)≫(α 0).spaceHom)
  obtain ⟨qz,_⟩:=v8.1 z0
  exact (PrimeSpectrum.nonempty_iff_nontrivial (R:=B)).mp ⟨(yonedaEquiv q₂y).base qz⟩
 let F:Type:=Away X₀;let _:Field F:=(v6 K).toField
 let ιF:Spec (.of F)⟶Spec (.of R):=Spec.map (ofHom (algebraMap R F));let BF:Type:=Away xB
 have qcD:Nontrivial BF:=⟨⟨0,1,fun h01=>by
  obtain ⟨⟨_,n,rfl⟩,hn⟩ :=(map_eq_zero_iff (powers xB) BF (1:B)).mp (by rw[map_one];exact h01.symm)
  rw[mul_one] at hn
  have qbj:∀ k : ℕ,xB^k≠0:=fun k=>by
   induction k with
   | zero=>rw[pow_zero];exact one_ne_zero
   | succ k ih=>rw[pow_succ'];exact fun h=>ih (qK _ h)
  exact qbj n hn⟩⟩
 let _:Algebra R BF:=((algebraMap B BF).comp αRB).toAlgebra
 let αFB:F →+* BF:=IsLocalization.Away.lift (S:=F) (g:=algebraMap R BF) X₀
  (show IsUnit (algebraMap B BF xB) from algebraMap_isUnit xB)
 let _:Algebra F BF := αFB.toAlgebra;have qf5:Algebra.FiniteType F BF:=wF αRB X₀ hα_ft
 let WF:Scheme.{0}:=Spec (.of BF);let jW:WF⟶W:=Spec.map (ofHom (algebraMap B BF))
 let hWF:WF⟶Spec (.of F):=Spec.map (ofHom αFB)
 have q1:hWF ≫ ιF=jW≫hW:=by
  dsimp only[hWF, ιF,jW,hW];rw[← Spec.map_comp,← Spec.map_comp];congr 1
  exact hom_ext (RingHom.ext fun r=>lift_eq (S:=F) (g:=algebraMap R BF) X₀ (show IsUnit (algebraMap
    B BF xB) from algebraMap_isUnit xB) r)
 let ιF':Spec (.of F)⟶Phat.base := ιF≫eqToHom eP.symm
 obtain ⟨XF,fF,pX,hpbF⟩:=vC (yoneda.map ιF') Phat.hom
 have qdd:yoneda.map hWF≫yoneda.map ιF'=(yoneda.map jW≫eW)≫Phat.hom:=by
  dsimp only[ιF']
  have he1:yoneda.map (eqToHom eP)≫yoneda.map (eqToHom eP.symm) = 𝟙 (yoneda.obj Phat.base):=by
   rw[← yoneda.map_comp,eqToHom_trans,eqToHom_refl,yoneda.map_id]
  rw[← yoneda.map_comp,← assoc hWF,q1,assoc,yoneda.map_comp jW,
   yoneda.map_comp hW,← assoc (yoneda.map jW),← vl]
  dsimp only[fR];simp only[assoc];rw[he1,comp_id]
 let eWF:yoneda.obj WF⟶XF:=hpbF.lift (yoneda.map hWF) (yoneda.map jW≫eW) qdd
 have qbJ:∀ {Q:Scheme.{0}} (a:Q⟶Spec (.of F)) (b:Q⟶W),a ≫ ιF=b≫hW→∃! l:Q⟶WF,l≫hWF=a∧l≫jW=b:=fun a b
   hab=>qn αRB X₀ F a b hab
 have _:IsOpenImmersion jW:=IsOpenImmersion.of_isLocalization xB
 have zv:IsSpaceEtaleCover eWF:=fun T t=>by
  obtain ⟨Q,q₁,q₂y,hpbQ,hqet,v8⟩:=heW T (t≫pX);have _:Etale q₁:=hqet;have _:Surjective q₁:=v8
  let q₂:Q⟶W:=yonedaEquiv q₂y;have hq₂:yoneda.map q₂ = q₂y:=xK q₂y
  let aQ:Q⟶Spec (.of F):=q₁ ≫ yonedaEquiv (t≫fF)
  have haQ:aQ ≫ ιF=q₂ ≫ hW:=yoneda.map_injective (by
   dsimp only[aQ];have h1:yoneda.map (yonedaEquiv (t≫fF))=t≫fF:=xK _
   have h2:=congrArg (· ≫ Phat.hom≫yoneda.map (eqToHom eP)) hpbQ.w;simp only[assoc] at h2
   change yoneda.map q₁ ≫ t≫pX≫fR=q₂y≫eW≫fR at h2;dsimp only[fR] at h2;rw[← assoc pX,← hpbF.w] at h2
   rw[yoneda.map_comp,yoneda.map_comp,assoc,h1,yoneda.map_comp,← vl,hq₂]
   refine Eq.trans ?_ (congrArg (q₂y ≫ ·) rfl)
   dsimp only[fR];rw[← hq₂]
   have h3:yoneda.map q₁ ≫ (t≫fF)≫yoneda.map ιF'≫yoneda.map (eqToHom eP) =
    yoneda.map q₂ ≫ eW≫fR:=by
    have h3:=congrArg (fun x=>x≫fR) hpbQ.w;dsimp only[fR] at h3 ⊢;rw[← hq₂] at h3;simpa only[assoc,←
      assoc pX,← hpbF.w] using h3
   dsimp only[ιF'] at h3
   simpa only[assoc,← yoneda.map_comp,eqToHom_trans,eqToHom_refl,yoneda.map_id,comp_id] using h3)
  obtain ⟨lQ,⟨hlQa,hlQj⟩,_⟩:=qbJ aQ q₂ haQ
  have qbk:yoneda.map q₁ ≫ t=yoneda.map lQ≫eWF:=hpbF.hom_ext (by
    dsimp only[eWF];rw[assoc (yoneda.map lQ),lift_fst,← yoneda.map_comp,hlQa];dsimp only[aQ]
    rw[yoneda.map_comp,xK,assoc])
   (by
    dsimp only[eWF];rw[assoc (yoneda.map lQ),lift_snd,← assoc,
     ← yoneda.map_comp,hlQj,hq₂,← hpbQ.w,assoc])
  refine ⟨Q,q₁,yoneda.map lQ,⟨⟨qbk⟩,⟨PullbackCone.IsLimit.mk qbk
   (fun s=>hpbQ.lift s.fst (s.snd≫yoneda.map jW) (by
    have hc:=congrArg (· ≫ pX) s.condition;dsimp only[eWF] at hc
    simpa only[assoc,lift_snd,hq₂] using hc))
   (fun _=>lift_fst _ _ _ _)
   (fun s=>by
    rw[← cancel_mono (yoneda.map jW)];have _:Mono (yoneda.map jW):=inferInstance
    rw[assoc,← yoneda.map_comp,hlQj,hq₂];exact lift_snd _ _ _ _)
   (fun s d h1 h2=>hpbQ.hom_ext (h1.trans (lift_fst _ _ _ _).symm) (by
    rw[lift_snd,← h2,assoc,← hq₂,← hlQj,yoneda.map_comp]))⟩⟩,
   inferInstance,inferInstance⟩
 obtain ⟨d,hd⟩:∃ d : ℕ,spaceKrullDim XF=((d : ℕ∞):WithBot ℕ∞) :=
  wl (F:=F) eWF zv
 obtain ⟨LF,⟨eLF⟩,hbigF⟩:=Phat.isRelBig F ιF' XF fF pX hpbF;obtain ⟨c,qdS,N,hN⟩:=hbigF d hd
 let m : ℕ:=max N 1;have hm1:1≤m:=le_max_right N 1;obtain ⟨MF,hMF,qax⟩:=hN m (le_max_left N 1) hm1
 let e₀F:xv LF ⟨WF,eWF⟩ :=
  uH eLF ⟨WF,eWF⟩ (xk
   (⟨jW,by dsimp only[eWF];rw[lift_snd]⟩:(⟨WF,eWF≫pX⟩:SpaceOver Phat.space)⟶⟨W,eW⟩) e₀)
 let MF':=yB LF eWF zv e₀F m
 have vo:Subsingleton (GlobalSections F fF MF') :=
  u8 K Phat eP α hα_base hα_compat B αRB eW heW e₀ vl qK
   F fF pX hpbF eWF zv (lift_snd _ _ _ _) LF eLF m hm1 e₀F rfl
 let leqv:=vS F fF hMF
  (z3 LF eWF zv e₀F m)
 have _:Subsingleton (GlobalSections F fF MF):=leqv.toEquiv.subsingleton
 have qew:finrank F (GlobalSections F fF MF)=0:=Module.finrank_zero_of_subsingleton
 rw[qew,Nat.cast_zero] at qax;have qc5:(0 : ℝ) < (m : ℝ)^d:=pow_pos (Nat.cast_pos.mpr (by omega)) d
 exact not_lt_of_ge qax (mul_pos qdS qc5)
end Endgame
end A8
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_212651.main) :=
  A8.z2
