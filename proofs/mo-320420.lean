import OMAStatements.S_mo_320420
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.CrossProduct

namespace Mathoverflow320420

open OMA.S_mo_320420

/-- Congruence of Euclidean realizations modulo orientation-preserving rigid motions `SE^+(3)`. -/
def euclideanProperSetoid {n : ℕ} (faces : Finset (Finset (Fin n)))
    (p : Fin n → EuclideanSpace ℝ (Fin 3)) : Setoid (EuclideanRealizations faces p) where
  r q₁ q₂ := ∃ (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (t : EuclideanSpace ℝ (Fin 3)),
    LinearMap.det R.toLinearEquiv.toLinearMap = 1 ∧
    ∀ v : Fin n, R (q₁.1 v) + t = q₂.1 v
  iseqv :=
    ⟨fun _ => ⟨LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)), 0,
      LinearMap.det_id, fun _ => add_zero _⟩,
     fun {q₁ _} ⟨R, t, hdet, hg⟩ =>
       ⟨R.symm, -(R.symm t),
        mul_left_cancel₀ (one_ne_zero' ℝ)
          ((hdet.symm ▸ (LinearMap.det_comp R.toLinearEquiv.toLinearMap
            R.symm.toLinearEquiv.toLinearMap).symm).trans
            ((congrArg LinearMap.det (LinearMap.ext R.apply_symm_apply)).trans
              (LinearMap.det_id.trans (mul_one 1).symm))),
        fun v =>
          add_neg_eq_of_eq_add
            ((congrArg R.symm (hg v)).symm.trans
              ((R.symm.map_add (R (q₁.1 v)) t).trans
                (congrArg (fun z => z + R.symm t) (R.symm_apply_apply (q₁.1 v)))))⟩,
     fun {q₁ _ _} ⟨R₁, t₁, hd₁, h₁⟩ ⟨R₂, t₂, hd₂, h₂⟩ =>
       ⟨R₁.trans R₂, R₂ t₁ + t₂,
        (LinearMap.det_comp R₂.toLinearEquiv.toLinearMap R₁.toLinearEquiv.toLinearMap).trans
          ((congrArg₂ (· * ·) hd₂ hd₁).trans (mul_one 1)),
        fun v =>
          (add_assoc (R₂ (R₁ (q₁.1 v))) (R₂ t₁) t₂).symm.trans
            ((congrArg (fun z => z + t₂) (R₂.map_add (R₁ (q₁.1 v)) t₁).symm).trans
              ((congrArg (fun z => R₂ z + t₂) (h₁ v)).trans (h₂ v)))⟩⟩

/-- The configuration space of `(faces, p)` in Euclidean `3`-space modulo `SE^+(3)`. -/
def EuclideanProperFlexSpace {n : ℕ} (faces : Finset (Finset (Fin n)))
    (p : Fin n → EuclideanSpace ℝ (Fin 3)) :
    Set (Quotient (euclideanProperSetoid faces p)) :=
  connectedComponent
    (Quotient.mk (euclideanProperSetoid faces p) ⟨p, fun _ _ _ _ _ _ => rfl⟩)

/-- The standard unit `d`-sphere in `(d + 1)`-dimensional Euclidean space. -/
def UnitSphere (d : ℕ) : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1

section

open ContDiff Finset Metric Function Relation ContinuousLinearMap Real

private theorem z4 : ¬ SimplyConnectedSpace Circle := by
 intro s; let X:=Circle.exp; let D (u v : Circle):=((v*u⁻¹ : Circle) : ℂ).arg
 have E {u v w} (p : dist u v<1) (q : dist v w<1) : D u v+D v w=D u w:= by
  have b {x y : Circle} (h : dist x y<1) : |D x y| < Real.pi/2:= by
   change dist x.1 y.1<1 at h; rw [dist_comm,dist_eq_norm] at h
   let z : Circle:=y*x⁻¹; have e : (z : ℂ) - 1=(y.1 - x.1)*(x⁻¹ : Circle):= by
    rw [sub_mul,Circle.coe_mul,← Circle.coe_mul x,mul_inv_cancel,Circle.coe_one]
   have r:=(Complex.abs_re_le_norm ((z : ℂ) - 1)).trans_lt
    (by rwa [e,norm_mul,Circle.norm_coe,mul_one])
   simp only [Complex.sub_re,Complex.one_re,abs_lt] at r
   exact Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl (by linarith))
  have:=abs_lt.mp (b p); have:=abs_lt.mp (b q)
  rw [← Circle.arg_exp (x:=D u v+D v w) (by linarith) (by linarith),Circle.exp_add,
   Circle.exp_arg,Circle.exp_arg,mul_comm (v*u⁻¹),mul_assoc,inv_mul_cancel_left]
 let P:=2*Real.pi; have:=pi_pos; let M : Path (1 : Circle) 1:=⟨⟨(X <| P * ·.1),
  X.continuous.comp (continuous_const.mul continuous_subtype_val)⟩,by simp [X],
  by simp [X,P,Circle.exp_two_pi]⟩
 obtain ⟨F⟩ := @SimplyConnectedSpace.paths_homotopic _ _ s 1 1 M (.refl 1)
 obtain ⟨d,O,f⟩:=uniformContinuous_iff.mp
  (CompactSpace.uniformContinuous_of_continuous F.continuous) 1 one_pos
 obtain ⟨n,u⟩:=exists_nat_gt (1/d); let N:=n+3
 have : (3 : ℝ)≤N:= by exact_mod_cast Nat.le_add_left 3 n
 have A : (0 : ℝ)<N:= by linarith
 let B (k : ℕ) : unitInterval:=⟨(min k N : ℕ)/N,div_nonneg (Nat.cast_nonneg _) A.le,
  (div_le_one A).mpr (by exact_mod_cast min_le_right k N)⟩
 have C {a} (h : a<N) : dist (B a) (B (a+1))<d:=(show dist (B a) (B (a+1))=1/N by
   rw [Subtype.dist_eq,dist_comm,Real.dist_eq]; simp [B,min_eq_left h.le,
    min_eq_left (Nat.succ_le_of_lt h),← sub_div])▸(div_lt_comm₀ A O).mpr
   (u.trans_le (by exact_mod_cast Nat.le_add_right n 3))
 let G i j:=F (B i,B j); have g {a b c e} p q : dist (G a c) (G b e)<1:=f (max_lt p q)
 have H {k} : dist (B k) (B k)<d:= by simpa using O
 have S {i} (p : i<N) m (q : m≤N) : (∑ j∈range m,D (G i j) (G i (j+1))) +
   D (G i m) (G (i+1) m)=D (G i 0) (G (i+1) 0) +
   ∑ j∈range m,D (G (i+1) j) (G (i+1) (j+1)):= by
  induction m with | zero=>simp | succ k o =>
   have:=(E (g H (C q)) (g (C p) H)).trans (E (g (C p) H) (g H (C q))).symm
   simp only [sum_range_succ]; linarith [o (Nat.le_of_lt q)]
 have I : B 0=0:=Subtype.ext (by simp [B]); have J : B N=1:=Subtype.ext
  (by simp [B,A.ne']); let R i := ∑ j∈range N,D (G i j) (G i (j+1))
 have Q i (p : i≤N) : R 0=R i:= by induction i with | zero=>rfl | succ k o =>
  exact (o (Nat.le_of_succ_le p)).trans (by simpa [R,G,I,J,D] using S p N le_rfl)
 have K {m} (h : m≤N) : G 0 m=X (P*(m/N)):= by
  change F (B 0,B m)=_; rw [I,F.apply_zero]; simp [M,B,(by exact_mod_cast h : (m:ℝ)≤N)]
 have L : R 0 = ∑ _∈range N,P/N:=sum_congr rfl fun j m=> by
  have l:=mem_range.mp m; dsimp only [D,X]; rw [K l.le,K l]; dsimp only [X]
  rw [← Circle.exp_neg,← Circle.exp_add,
   show P*(((j+1 : ℕ) : ℝ)/N) + -(P*(j/N))=P/N by push_cast; ring]
  exact Circle.arg_exp (by linarith [div_pos (mul_pos two_pos pi_pos) A])
   ((div_le_iff₀ A).mpr (by dsimp only [P]; nlinarith))
 rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel₀ _ A.ne',Q N le_rfl,
  show R N=0 from sum_eq_zero fun _ _=> by simp [G,J,D]] at L
 dsimp only [P] at L; linarith

private theorem z5 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace
 Y] (e : X ≃ₜ Y) (hY : ¬ SimplyConnectedSpace Y) : ¬ SimplyConnectedSpace X :=
 mt e.toHomotopyEquiv.simplyConnectedSpace_iff.mp hY

private theorem z7 : Nonempty (UnitSphere 1 ≃ₜ Circle) := by
 let e:=Complex.orthonormalBasisOneI.repr.symm
 have p (x : UnitSphere 1) : e x.1∈Submonoid.unitSphere ℂ :=
  mem_sphere_zero_iff_norm.mpr (by simpa using mem_sphere_zero_iff_norm.mp x.2)
 have q (z : Circle) : e.symm z.1∈UnitSphere 1:= by simp [UnitSphere,Circle.norm_coe]
 exact ⟨⟨⟨fun x=>⟨e x.1,p x⟩,fun z=>⟨e.symm z.1,q z⟩,fun _=>Subtype.ext
  (e.symm_apply_apply _),fun _=>Subtype.ext (e.apply_symm_apply _)⟩,.subtype_mk
  (e.continuous.comp continuous_subtype_val) p,
  .subtype_mk (e.symm.continuous.comp continuous_subtype_val) q⟩⟩

private noncomputable def sU {d} {w : EuclideanSpace ℝ (Fin (d + 1))} (h : w ≠ 0) :
  UnitSphere d := ⟨‖w‖⁻¹ • w, by simp [UnitSphere, norm_smul, inv_mul_cancel₀
  (norm_ne_zero_iff.mpr h)]⟩

private theorem zw {X} [TopologicalSpace X] {d} {f : X → EuclideanSpace ℝ (Fin (d + 1))} (c :
 Continuous f) (h : ∀ x, f x ≠ 0) : Continuous fun x => sU (h x) :=
 .subtype_mk ((c.norm.inv₀ fun x => norm_ne_zero_iff.mpr (h x)).smul c) _

private theorem z8 (d : ℕ) (hd : 1 ≤ d) : PathConnectedSpace (UnitSphere d) := by
 let e i : UnitSphere d:=⟨EuclideanSpace.single i 1,by simp [UnitSphere,PiLp.norm_single]⟩
 have f (x : UnitSphere d) : ‖x.1‖=1:=mem_sphere_zero_iff_norm.mp x.2
 have g (x y : UnitSphere d) (q : x.1+y.1≠0) : Joined x y:= by
  let p (t : unitInterval):=(1 - t.1)•x.1+t.1•y.1; have n t : p t≠0:=fun z=> by
   have h:=congrArg norm (eq_neg_of_add_eq_zero_left z); simp only [norm_neg,norm_smul,f,
    mul_one,norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr t.2.2),abs_of_nonneg t.2.1] at h
   exact q ((smul_eq_zero.mp (by dsimp only [p] at z; rwa [show t.1=2⁻¹ by linarith,
    show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num,← smul_add] at z)).resolve_left (by norm_num))
  have v := @continuous_subtype_val ℝ _ (· ∈ unitInterval)
  exact ⟨⟨⟨_,zw (((continuous_const.sub v).smul continuous_const).add (v.smul continuous_const))
   n⟩,Subtype.ext (by simp [sU,f]),Subtype.ext (by simp [sU,f])⟩⟩
 have k : (0 : Fin (d+1))≠⟨1,by omega⟩:= by simp [Fin.ext_iff]
 have j u : Joined (e 0) u:=if h : (e 0).1+u.1=0 then (g _ (e ⟨1,by omega⟩) fun z=> by
  simpa [e,PiLp.single_apply,k] using congrArg (· 0) z).trans (g _ u fun z=> by
  simpa [eq_neg_of_add_eq_zero_right h,e,PiLp.single_apply,k] using congrArg (· 0) z)
  else g _ u h
 exact .mk ⟨e 0⟩ fun x y=>(j x).symm.trans (j y)

private theorem z9 (d : ℕ) : CompactSpace (UnitSphere d) :=
 isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)

private theorem za (d : ℕ) : Nontrivial (UnitSphere d) := by
 have m (t : ℝ) (h : |t| = 1) : EuclideanSpace.single 0 t∈UnitSphere d:= by
  simp [UnitSphere,PiLp.norm_single,h]
 exact ⟨⟨_,m 1 (by simp)⟩,⟨_,m (-1) (by simp)⟩,fun h=> by
  linarith [show (1 : ℝ) = -1 by simpa using congrArg (·.1 0) h]⟩

private theorem uN {d} (u : UnitSphere d) {t : ℝ} (m : 0 ≤ t) : ‖t • u.1‖ = t := by
 simp [norm_smul,abs_of_nonneg m,mem_sphere_zero_iff_norm.mp u.2]

private theorem iM {m k} {ψ : (Fin m → ℝ) × (Fin k → ℝ) → Fin k → ℝ} {ρ} (p : 0 < ρ) (P : ContDiffOn
 ℝ 3 ψ (ball (0, 0) ρ)) (z : ψ (0, 0) = 0) (A : (Fin k → ℝ) ≃L[ℝ] Fin k → ℝ) (H : fderiv ℝ (fun y =>
 ψ (0, y)) 0 = A.toContinuousLinearMap) : ∃ (h : (Fin m → ℝ) → Fin k → ℝ) (r s : ℝ), 0 < r ∧ 0 < s ∧
 h 0 = 0 ∧ (∀ {x : Fin m → ℝ} {y : Fin k → ℝ}, ‖x‖ ≤ r → ‖y‖ ≤ s → (x, y) ∈ ball (0, 0) ρ) ∧ (∀ {x},
 ‖x‖ < r → ContDiffAt ℝ 3 h x ∧ ‖h x‖ < s / 2 ∧ ψ (x, h x) = 0) ∧ (∀ {x y}, ‖x‖ < r → ‖y‖ < s → ψ
 (x, y) = 0 → y = h x) ∧ HasFDerivAt h (-A.symm.toContinuousLinearMap.comp (fderiv ℝ (fun x => ψ (x,
 0)) 0)) 0 := by
 have K : (3 : WithTop ℕ∞)≠0:= by simp
 let C : Fin m→ℝ:=0; let E : Fin k→ℝ:=0; have w:=P.contDiffAt (ball_mem_nhds _ p)
 have F:=(w.differentiableAt K).hasFDerivAt; let D:=fderiv ℝ ψ (0,0)
 let B:=fderiv ℝ (fun x => ψ (x,0)) 0; have M x y : D (x,y)=B x+A y:= by
  rw [show B x=(D.comp (inl ℝ _ _)) x from DFunLike.congr_fun (F.comp C
   (hasFDerivAt_prodMk_left C E)).fderiv x,show A y=(D.comp (inr ℝ _ _)) y from
   DFunLike.congr_fun (H.symm.trans (F.comp E (hasFDerivAt_prodMk_right C E)).fderiv) y]
  simp [← D.map_add]
 let L : _ ≃L[ℝ] _ := .equivOfInverse ((fst ℝ _ _).prod D)
  ((fst ℝ _ _).prod ((A.symm : _ →L[ℝ] _).comp (snd ℝ _ _ - B.comp (fst ℝ _ _))))
  (fun ⟨_,_⟩=> by simp [M]) fun ⟨_,_⟩=> by simp [M]
 have d : HasFDerivAt (fun x=>(x.1,ψ x)) (L : _ →L[ℝ] _) (0,0):=hasFDerivAt_fst.prodMk F
 have W:=contDiffAt_fst.prodMk w; have G:=W.hasStrictFDerivAt' d K
 let f:=G.toOpenPartialHomeomorph _; have I:=G.mem_toOpenPartialHomeomorph_source
 have O : f (0,0)=(0,0):=Prod.ext rfl z
 have T : (C,E)∈f.target:=O▸G.image_mem_toOpenPartialHomeomorph_target
 have Q : f.symm (0,0)=(0,0):= by have o:=f.left_inv I; rwa [O] at o
 let h x:=(f.symm (x,0)).2; have S : h 0=0:=congrArg Prod.snd Q
 have U:=G.toOpenPartialHomeomorph_coe; have V : ContDiffAt ℝ 3 h 0:=contDiffAt_snd.comp C
  ((f.contDiffAt_symm T (by rwa [U,Q]) (by rwa [U,Q])).comp C
   (contDiffAt_id.prodMk contDiffAt_const))
 obtain ⟨a,b,l⟩:=isOpen_iff.mp (f.open_source.inter isOpen_ball) _ ⟨I,mem_ball_self p⟩
 let s:=a/2; have Y:=half_pos b
 have J {x y} (g : ‖x‖≤s) (n : ‖y‖≤s) : (x,y)∈f.source∧(x,y)∈ball (0,0) ρ :=
  l (by simp [Prod.dist_eq,g.trans_lt (half_lt_self b),n.trans_lt (half_lt_self b)])
 obtain ⟨i,j,o⟩:=Metric.eventually_nhds_iff.mp (Filter.inter_mem (V.eventually (by simp))
  (Filter.inter_mem ((f.open_target.preimage (continuous_id.prodMk continuous_const)).mem_nhds T)
   (V.continuousAt.preimage_mem_nhds (ball_mem_nhds (h 0) (half_pos Y)))))
 let r:=min i s; have X : 0<r:=lt_min j Y
 have N {x} (n : ‖x‖<r) : ContDiffAt ℝ 3 h x∧‖h x‖<s/2 ∧ ψ (x,h x)=0:= by
  obtain ⟨c,g,t⟩:=o (by simpa [C] using n.trans_le (min_le_left _ _))
  obtain ⟨u,v⟩:=Prod.mk.inj (U▸f.right_inv g)
  rw [← Prod.eta (f.symm _),u] at v; exact ⟨c,by simpa [S] using t,v⟩
 refine ⟨h,r,s,X,Y,S,fun g n=>(J (g.trans (min_le_right _ _)) n).2,N,fun {x y} g n e =>
  (congrArg Prod.snd ((show f (x,y)=(x,0) from Prod.ext rfl e) ▸
   f.left_inv (J (g.le.trans (min_le_right _ _)) n.le).1)).symm,?_⟩
 have g : HasFDerivAt h (fderiv ℝ h 0) 0:=(V.differentiableAt K).hasFDerivAt
 have e:=((show HasFDerivAt ψ D (C,h C) by rwa [S]).comp C ((hasFDerivAt_id C).prodMk g)).unique
  ((hasFDerivAt_const E C).congr_of_eventuallyEq (by
   filter_upwards [ball_mem_nhds C X] with x n; exact (N (by simpa [C] using n)).2.2))
 suffices fderiv ℝ h 0=_ by rwa [this] at g
 exact ContinuousLinearMap.ext fun u=>A.injective (by
  simpa using eq_neg_of_add_eq_zero_right (M u _▸DFunLike.congr_fun e u))

private theorem ze {d k : ℕ} (hd : 1 ≤ d) (φ₀ : (Fin (d + 1) → ℝ) × (Fin k → ℝ) → ℝ)
 (ψ : (Fin (d + 1) → ℝ) × (Fin k → ℝ) → (Fin k → ℝ)) (ρ : ℝ) (hρ : 0 < ρ) (hφ : ContDiffOn ℝ 3 φ₀
 (Metric.ball (0, 0) ρ)) (hψ : ContDiffOn ℝ 3 ψ (Metric.ball (0, 0) ρ)) (hφ0 : φ₀ (0, 0) = 0) (hψ0 :
 ψ (0, 0) = 0) (hdφ0 : fderiv ℝ φ₀ (0, 0) = 0) (A : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ)) (hA : fderiv ℝ
 (fun y : Fin k → ℝ => ψ (0, y)) 0 = A.toContinuousLinearMap) (hneg : ∀ u : Fin (d + 1) → ℝ, u ≠ 0 →
 let v : (Fin (d + 1) → ℝ) × (Fin k → ℝ) := (u, -A.symm (fderiv ℝ (fun x : Fin (d + 1) → ℝ => ψ (x,
 0)) 0 u)); fderiv ℝ (fun p => fderiv ℝ φ₀ p v) (0, 0) v < 0) : ∃ r₀ σ₀ ε₀ : ℝ, 0 < r₀ ∧ 0 < σ₀ ∧ 0
 < ε₀ ∧ (∀ x : Fin (d + 1) → ℝ, ∀ y : Fin k → ℝ, ‖x‖ ≤ r₀ → ‖y‖ ≤ σ₀ → ((x, y) : (Fin (d + 1) → ℝ) ×
 (Fin k → ℝ)) ∈ Metric.ball (0, 0) ρ) ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → (∀ x : Fin (d + 1) → ℝ, ∀ y : Fin
 k → ℝ, ‖x‖ < r₀ → ‖y‖ < σ₀ → φ₀ (x, y) = -(ε ^ 2) → ψ (x, y) = 0 → ‖x‖ ≤ r₀ / 2 ∧ ‖y‖ ≤ σ₀ / 2) ∧
 Nonempty ({p : (Fin (d + 1) → ℝ) × (Fin k → ℝ) // ‖p.1‖ < r₀ ∧ ‖p.2‖ < σ₀ ∧ φ₀ p = -(ε ^ 2) ∧ ψ p =
 0} ≃ₜ UnitSphere d) := by
 have _:=hd; have z : (3 : WithTop ℕ∞)≠0:= by simp
 obtain ⟨h,a,s,v,Y,o,J,N,u1,D⟩:=iM hρ hψ hψ0 A hA
 let I : EuclideanSpace ℝ (Fin (d+1)) ≃L[ℝ] _:=EuclideanSpace.equiv _ ℝ
 have Q w : ‖I w‖≤‖w‖:=(pi_norm_le_iff_of_nonneg (norm_nonneg w)).mpr (PiLp.norm_apply_le w)
 let q w:=(I w,h (I w)); let g w := φ₀ (q w); have S : q 0=(0,0):= by simp [q,o]
 have C {w} (m : ‖w‖<a) : ContDiffAt ℝ 3 φ₀ (q w):=hφ.contDiffAt (isOpen_ball.mem_nhds
  (J ((Q w).trans m.le) ((N ((Q w).trans_lt m)).2.1.le.trans (half_le_self Y.le))))
 have E {w} (m : ‖w‖<a) : ContDiffAt ℝ 3 q w:=I.contDiff.contDiffAt.prodMk
  ((N ((Q w).trans_lt m)).1.comp w I.contDiff.contDiffAt)
 let O : EuclideanSpace ℝ (Fin (d+1)):=0; have i : ‖O‖<a:= by simpa [O] using v
 have F:=(((hφ.contDiffAt (ball_mem_nhds _ hρ)).fderiv_right le_rfl).differentiableAt
  two_ne_zero).hasFDerivAt
 have G {w} (m : ‖w‖<a) : fderiv ℝ g w=_:=fderiv_comp w ((C m).differentiableAt z)
  ((E m).differentiableAt z)
 have j:=D.comp O (I.hasFDerivAt (x:=O)); have L : HasFDerivAt q _ O:=I.hasFDerivAt.prodMk j
 have B:=(((S.symm▸F).comp O L).clm_comp
  (((E i).fderiv_right le_rfl).differentiableAt two_ne_zero).hasFDerivAt).congr_of_eventuallyEq
  (by filter_upwards [ball_mem_nhds O v] with w m; exact G (by simpa [O] using m))
 have f : fderiv ℝ g 0=0:= by simpa [O,S,hdφ0] using G i
 let H:=fderiv ℝ (fderiv ℝ g) 0; obtain ⟨x,_⟩:=za d
 obtain ⟨T,_,y⟩:=(@isCompact_univ _ _ (z9 d)).exists_isMaxOn
  ⟨x,⟨⟩⟩ (isBoundedBilinearMap_apply.continuous.comp
   ((H.continuous.comp continuous_subtype_val).prodMk continuous_subtype_val)).continuousOn
 let c := -H T.1 T.1/2; have p : 0<c:= by
  let w:=(I T.1,-A.symm (fderiv ℝ (fun x => ψ (x,0)) 0 (I T.1)))
  have n:=hneg (I T.1) fun e=> by
   simpa [I.map_eq_zero_iff.mp e] using mem_sphere_zero_iff_norm.mp T.2
  dsimp only at n; rw [(F.clm_apply (hasFDerivAt_const w _)).fderiv] at n
  have : H T.1 T.1=fderiv ℝ (fderiv ℝ φ₀) (0,0) w w:= by
   rw [show H=_ from B.fderiv,L.fderiv]; dsimp only [O]; simp [S,hdφ0,w]
  simp only [comp_zero,zero_add,flip_apply] at n; dsimp only [c]; linarith
 have W : g 0=0:= by simp [g,S,hφ0]
 obtain ⟨t,w,x⟩:=Metric.eventually_nhds_iff.mp
  (B.differentiableAt.hasFDerivAt.isLittleO.bound p)
 have n:=lt_min v w; let R:=min a t/2; have b:=half_pos n
 have U:=(half_lt_self n).trans_le (min_le_left _ _)
 have V (u : UnitSphere d) : ContinuousOn (fun t=>g (t•u.1)) (Set.Icc 0 R) ∧
   AntitoneOn (fun t=>g (t•u.1)+c/2*t^2) (Set.Icc 0 R):= by
  have i t (m : t∈Set.Icc 0 R):=let n:=((uN u m.1).trans_le m.2).trans_lt U
   (show DifferentiableAt ℝ g _ from ((C n).comp _ (E n)).differentiableAt
    z).hasFDerivAt.comp_hasDerivAt t
    (by simpa only [one_smul] using (hasDerivAt_id' t).smul_const u.1)
  have j t (m : t∈Set.Icc 0 R):=(i t m).add ((hasDerivAt_pow 2 t).const_mul (c/2))
  refine ⟨fun t m=>(i t m).continuousAt.continuousWithinAt,antitoneOn_of_deriv_nonpos
   (convex_Icc 0 R) (fun t m=>(j t m).continuousAt.continuousWithinAt)
   (fun t m=>(j t (interior_subset m)).differentiableAt.differentiableWithinAt) fun t m => ?_⟩
  have m:=interior_subset m
  rw [show deriv (fun t=>g (t•u.1)+c/2*t^2) t=_ from (j t m).deriv]
  have l:=x (y:=t•u.1) (by
   simpa [O,uN u m.1] using m.2.trans_lt ((half_lt_self n).trans_le (min_le_right _ _)))
  have:=(le_abs_self _).trans ((norm_eq_abs _▸le_opNorm (fderiv ℝ g (t•u.1) - H (t•u.1))
   u.1).trans (by simpa [O,f,uN u m.1,mem_sphere_zero_iff_norm.mp u.2] using l))
  have : H u.1 u.1≤H T.1 T.1:=y ⟨⟩; have : fderiv ℝ g (t•u.1) u.1=t*H u.1 u.1 +
   (fderiv ℝ g (t•u.1) - H (t•u.1)) u.1:= by simp [map_smul]
  simp only [Nat.cast_ofNat]; dsimp only [c] at *; nlinarith [m.1]
 have l {w} (m : ‖w‖≤R) : g w ≤ -(c/2)*‖w‖^2:=if e : w=0 then by simp [e,W] else by
  have n:=(V (sU e)).2 ⟨le_rfl,b.le⟩ ⟨norm_nonneg w,m⟩ (norm_nonneg w)
  simp only [zero_smul,W,sU,smul_inv_smul₀ (norm_ne_zero_iff.mpr e)] at n; nlinarith
 let M:=max 1 ‖I.symm.toContinuousLinearMap‖; have m : 0<M:=one_pos.trans_le (le_max_left _ _)
 let r:=R/M; have X:=div_pos b m; have j : r≤R:=div_le_self b.le (le_max_left _ _)
 have F:=j.trans U.le; have O {x} (n : ‖x‖<r) : ‖I.symm x‖<R :=
  ((I.symm.toContinuousLinearMap.le_opNorm x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
   (norm_nonneg x))).trans_lt ((lt_div_iff₀' m).mp n)
 refine ⟨r,s,sqrt (c/2)*(r/2),X,Y,mul_pos (sqrt_pos.mpr (half_pos p)) (half_pos X),
  fun _ _ n=>J (n.trans F),fun e n t => ?_⟩
 have z:=half_pos X; have : e^2<c/2*(r/2)^2:= by
  simpa only [← sq,mul_pow,sq_sqrt (half_pos p).le] using mul_self_lt_mul_self n.le t
 have B {x y} (m : ‖x‖<r) (w : ‖y‖<s) (f : φ₀ (x,y) = -(e^2)) (i : ψ (x,y)=0) :
   y=h x∧g (I.symm x) = -(e^2)∧‖x‖≤r/2∧‖y‖≤s/2:= by
  have n:=m.trans (j.trans_lt U); have u:=u1 n w i
  have k : g (I.symm x) = -(e^2):= by simpa [g,q,← u] using f
  exact ⟨u,k,by simpa using (Q (I.symm x)).trans (abs_lt_of_sq_lt_sq'
   (by nlinarith [l (O m).le]) z.le).2.le,u▸(N n).2.1.le⟩
 let P := {x | ‖x.1‖<r∧‖x.2‖<s ∧ φ₀ x = -(e^2) ∧ ψ x=0}
 let K:=closedBall (0 : Fin (d+1)→ℝ) (r/2) ×ˢ closedBall (0 : Fin k→ℝ) (s/2)
 have Z {x} : x∈K↔‖x.1‖≤r/2∧‖x.2‖≤s/2:= by simp [K]
 have c:=isCompact_iff_compactSpace.mp <| (Set.ext fun _=>⟨fun ⟨a,b,f,i⟩ =>
  ⟨Z.mpr (B a b f i).2.2,Prod.ext f i⟩,fun ⟨m,f⟩=>⟨(Z.mp m).1.trans_lt (half_lt_self X),
   (Z.mp m).2.trans_lt (half_lt_self Y),Prod.mk.inj f⟩⟩ : P=K ∩ (fun x=>(φ₀ x,ψ x)) ⁻¹'
  {(-(e^2),0)})▸((isCompact_closedBall _ _).prod (isCompact_closedBall _
  _)).of_isClosed_subset (((hφ.continuousOn.prodMk hψ.continuousOn).mono fun _ m =>
   J ((Z.mp m).1.trans ((half_le_self X.le).trans F)) ((Z.mp m).2.trans
    (half_le_self Y.le))).preimage_isClosed_of_isClosed
   (isClosed_closedBall.prod isClosed_closedBall) isClosed_singleton) Set.inter_subset_left
 have f (x : P):=B x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2; have v (x : P) : I.symm x.1.1≠0 :=
  fun u=> by linarith [(congrArg g u).symm.trans (f x).2.1,W,sq_pos_of_pos n]
 let y (x : P) : UnitSphere d:=sU (v x)
 have t (x : P) : ‖I.symm x.1.1‖•(y x).1=I.symm x.1.1 :=
  smul_inv_smul₀ (norm_ne_zero_iff.mpr (v x)) _
 refine ⟨fun _ _ a b m i=>(B a b m i).2.2,⟨@Continuous.homeoOfEquivCompactToT2 P _ _ _ c _
  (.ofBijective y ⟨fun a b m=>Subtype.ext ?_,fun u => ?_⟩)
  (zw (I.symm.continuous.comp (continuous_fst.comp continuous_subtype_val)) v)⟩⟩
 · have w (a b : P) (m : y a=y b) : ‖I.symm b.1.1‖≤‖I.symm a.1.1‖:=le_of_not_gt fun i=> by
    have k:=(V (y a)).2 ⟨norm_nonneg _,(O a.2.1).le⟩ ⟨norm_nonneg _,(O b.2.1).le⟩ i.le
    dsimp only at k; rw [t a,(f a).2.1,m,t b,(f b).2.1] at k
    linarith [mul_lt_mul_of_pos_left
     (by simpa only [← sq] using mul_self_lt_mul_self (norm_nonneg _) i) (half_pos p)]
   have i : a.1.1=b.1.1:=I.symm.injective (by
    rw [← t a,← t b,le_antisymm (w b a m.symm) (w a b m),m])
   exact Prod.ext i ((f a).1.trans ((congrArg h i).trans (f b).1.symm))
 · have w : r/2≤R:= by linarith
   have k : -(e^2)∈Set.Icc (g ((r/2)•u.1)) (g ((0 : ℝ)•u.1)):=⟨by
    have:=l ((uN u z.le).trans_le w); rw [uN u z.le] at this; linarith,
    by simpa [W] using sq_nonneg e⟩
   obtain ⟨i,k,m⟩:=intermediate_value_Icc' z.le ((V u).1.mono (Set.Icc_subset_Icc_right w)) k
   have o:=k.1.lt_of_ne fun s=> by
    linarith [(by simpa [← s] using m : g 0=_),W,sq_pos_of_pos n]
   have x:=((Q _).trans_eq (uN u k.1)).trans_lt (k.2.trans_lt (half_lt_self X))
   obtain ⟨_,a,b⟩:=N (x.trans (j.trans_lt U))
   exact ⟨⟨q (i•u.1),x,a.trans (half_lt_self Y),m,b⟩,
    Subtype.ext (by simp [y,sU,q,uN u k.1,inv_smul_smul₀ o.ne'])⟩

private theorem zf {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
 [CompactSpace Z] [PreconnectedSpace Z] (s : Setoid X) (U : Set X) (x₀ : X) (z₀ : Z) (ι : Z → X) (hU
 : IsOpen U) (hι_cont : Continuous ι) (hι0 : ι z₀ = x₀) (hιU : ∀ z : Z, ι z ∈ U) (hι_inj :
 Function.Injective (fun z : Z => Quotient.mk s (ι z))) (hU_cov : ∀ x ∈ U, ∃ z : Z, s.r x (ι z))
 (hsat : ∀ x₁ x₂ : X, s.r x₁ x₂ → x₁ ∈ U → ∃ V : Set X, IsOpen V ∧ x₂ ∈ V ∧ ∀ y ∈ V, ∃ y' ∈ U, s.r y
 y') (hclosed : ∀ K : Set Z, IsClosed K → IsClosed {x : X | ∃ z ∈ K, s.r x (ι z)}) :
 connectedComponent (Quotient.mk s x₀) = Set.range (fun z : Z => Quotient.mk s (ι z)) ∧ Nonempty
 (connectedComponent (Quotient.mk s x₀) ≃ₜ Z) := by
 have _:=hU; let g z:=Quotient.mk s (ι z)
 have A : Continuous g:=continuous_quotient_mk'.comp hι_cont
 have B K : Quotient.mk s ⁻¹' (g '' K) = {x | ∃ z∈K,s.r x (ι z)} := Set.ext fun _=> by
  simp only [g,Set.mem_preimage,Set.mem_image,Quotient.eq]; exact exists_congr fun _ =>
   and_congr_right fun _=>⟨s.symm,s.symm⟩
 have C : IsClosedMap g:=fun K h=>isClosed_coinduced.mpr ((B K).symm▸hclosed K h)
 have D : Quotient.mk s x₀∈Set.range g:=⟨z₀,congrArg (Quotient.mk s) hι0⟩
 have F:=Set.image_univ (f:=g)
 have E:=(IsClopen.connectedComponent_subset ⟨F▸C _ isClosed_univ,
  isOpen_coinduced.mpr <| F▸(B _).symm▸isOpen_iff_forall_mem_open.mpr
   fun x ⟨z,_,r⟩=>let ⟨V,o,p,q⟩:=hsat _ x (s.symm r) (hιU z)
   ⟨V,fun y m=>let ⟨u,v,e⟩:=q y m; let ⟨w,h⟩:=hU_cov u v
    ⟨w,⟨⟩,s.trans e h⟩,o,p⟩⟩ D).antisymm
  ((isPreconnected_range A).subset_connectedComponent D)
 exact ⟨E,⟨(Homeomorph.setCongr E).trans
  (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap A hι_inj
   C).isEmbedding.toHomeomorph.symm⟩⟩

private theorem H {m} (u r : Fin m → ℝ) {D} (I : 0 < D) (J : ∀ a, 0 < u a) (K : ∀ a, 0 < r a) (L :
 ∀ {a b}, a < b → r a * u b < r b * u a) : ∃ μ : ℝ, 0 < μ ∧ ∀ w : Fin m → ℝ, μ * ∑ a, w a ^ 2 ≤ ∑ a,
 ∑ b, (u (max a b) * r (min a b) / D) * w a * w b := by
 rcases m with _ | n; · exact ⟨1,one_pos,fun _=> by simp⟩
 let q a:=r a/(u a*D)
 let d (k : Fin (n+1)):=if k.1=0 then q k else q k - q ⟨k.1 - 1,by omega⟩
 have A k : 0<d k:=if h : k.1=0 then by
     simp only [d,h,ite_true]; exact div_pos (K k) (mul_pos (J k) I)
   else by
     have:=L (show ⟨k.1 - 1,by omega⟩<k by change k.1 - 1<k.1; omega)
     rw [show d k=_ from if_neg h,sub_pos,div_lt_div_iff₀ (mul_pos (J _) I)
      (mul_pos (J k) I)]; nlinarith
 have s c (M : c<n+1) : ∑ k with k≤⟨c,M⟩,d k=q ⟨c,M⟩:= by
   have E (k a : Fin (n+1)) : k∈filter (· ≤ a) univ↔k.1≤a.1:= by
     simp only [mem_filter,mem_univ,true_and,Fin.le_def]
   induction c with
   | zero=>rw [show filter (· ≤ (⟨0,M⟩ : Fin _)) univ = {⟨0,M⟩} by
      ext; simp only [E,mem_singleton,Fin.ext_iff]; omega]; simp [d]
   | succ j O =>
     have l : j<n+1:= by omega
     rw [show filter (· ≤ (⟨j+1,M⟩ : Fin _)) univ=insert ⟨j+1,M⟩
      (filter (· ≤ ⟨j,l⟩) univ) by ext; simp only [E,mem_insert,Fin.ext_iff]; omega,
      sum_insert (by simp only [E]; omega),O l]; simp [d]
 let Q (w : Fin (n+1)→ℝ) := ∑ a,∑ b,(u (max a b)*r (min a b)/D)*w a*w b
 have B w : Q w = ∑ k,d k*(∑ a,if k≤a then u a*w a else 0)^2:= by
   symm; simp_rw [sq,sum_mul_sum,mul_sum]; rw [sum_comm]; refine sum_congr rfl fun a _ => ?_
   rw [sum_comm]; refine sum_congr rfl fun b _ => ?_
   have:=(J a).ne'; have:=(J b).ne'; have:=I.ne'
   trans (∑ x with x≤min a b,d x)*(u a*u b*w a*w b)
   · rw [sum_filter,sum_mul]; refine sum_congr rfl fun x _ => ?_
     by_cases g : x≤a <;> by_cases h : x≤b <;>
      simp only [g,h,le_min_iff,and_self,and_false,false_and,ite_true,ite_false] <;> ring
   rw [s _ (min a b).2]; dsimp only [q]; rcases le_total a b with h | h
   · rw [min_eq_left h,max_eq_right h]; field_simp
   · rw [min_eq_right h,max_eq_left h]; field_simp
 have C i:=PiLp.continuous_apply 2 (fun _ : Fin (n+1)=>ℝ) i
 obtain ⟨v,S,M⟩:=(isCompact_sphere 0 1).exists_isMinOn ⟨EuclideanSpace.single 0 1,by
   simp [PiLp.norm_single]⟩ (f:=(Q ·.ofLp)) (continuous_finsetSum _ fun a _ =>
   continuous_finsetSum _ fun b _=>(continuous_const.mul (C a)).mul (C b)).continuousOn
 refine ⟨Q v,((B v).symm▸sum_nonneg fun k _=>mul_nonneg (A k).le (sq_nonneg _) :
   0≤Q v).lt_of_ne fun P => ?_,fun w => ?_⟩
 · have f k : v k=0:= by
     induction e : n - k.1 using Nat.strong_induction_on generalizing k with | h _ O =>
     have z:=sq_eq_zero_iff.mp ((mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (A i).le (sq_nonneg _)).mp ((B v).symm.trans P.symm) k
      (mem_univ k))).resolve_left (A k).ne')
     rw [sum_eq_single k (fun a _ N=>if g : k≤a then (if_pos g).trans (mul_eq_zero_of_right _
      (O _ (by have:=Fin.le_def.mp g; have:=Fin.val_ne_of_ne N; omega) a rfl))
      else if_neg g) (by simp),if_pos le_rfl] at z
     exact (mul_eq_zero.mp z).resolve_left (J k).ne'
   simp [show v=0 from PiLp.ext f] at S
 · let y : EuclideanSpace ℝ _:=WithLp.toLp 2 w; rw [show ∑ a,w a^2=‖y‖^2 by
     simp [EuclideanSpace.norm_sq_eq,y]]; by_cases z : y=0
   · simp [z,show w=0 from funext fun a=>congrArg (· a) z]
   have:=norm_ne_zero_iff.mpr z; refine (mul_le_mul_of_nonneg_right ((M (sU z).2).trans_eq
     (show Q (sU z).1.ofLp=‖y‖⁻¹ ^ 2*Q w by
      simp only [sU,Q,mul_sum,PiLp.smul_apply,smul_eq_mul,y]
      exact sum_congr rfl fun _ _=>sum_congr rfl fun _ _=> by ring))
     (sq_nonneg _)).trans_eq (by rw [mul_right_comm,← mul_pow,inv_mul_cancel₀ this,one_pow,
      one_mul])

private theorem zg {m : ℕ} (L : ℝ) (z : Fin m → ℝ) (hL : 0 < L) (hz_lo : ∀ a : Fin m,
 -L < z a) (hz_hi : ∀ a : Fin m, z a < L) (hmono : StrictMono z) : ∃ μ : ℝ, 0 < μ ∧ ∀ w : Fin m → ℝ,
 μ * (∑ a : Fin m, (w a) ^ 2) ≤ ∑ a : Fin m, ∑ b : Fin m, ((L - z (max a b)) * (L + z (min a b)) /
 (2 * L)) * w a * w b :=
 H (L - z ·) (L + z ·) (mul_pos two_pos hL) (fun a => by linarith [hz_hi a])
  (fun a => by linarith [hz_lo a]) fun h => by nlinarith [hmono h]

private def zh (K j r : ℕ) (hK : 0 < K) : Fin (6 * K) :=
  ⟨6 * (j % K) + r % 6,
    Nat.lt_of_lt_of_le
      (Nat.add_lt_add_left (Nat.mod_lt r (Nat.succ_pos 5)) (6 * (j % K)))
      (Nat.mul_le_mul_left 6 (Nat.succ_le_of_lt (Nat.mod_lt j hK)))⟩

private def zi (K j : ℕ) (hK : 0 < K) : Finset (Fin (6 * K) × Fin (6 * K) × Fin (6 * K)) :=
  let v := fun r => zh K j r hK
  {(v 1,v 3,v 2),(v 3,v 4,v 2),(v 4,v 0,v 2),(v 1,v 0,v 5),(v 3,v 1,v 5),(v 0,v 4,v 5)}

private def zj {N : ℕ} (u₀ u₁ u₂ w₀ w₁ w₂ : Fin N) :
    Finset (Fin N × Fin N × Fin N) :=
  {(u₀,u₁,w₀),(u₀,w₀,u₂),(u₁,u₂,w₁),(u₁,w₁,w₀),(u₂,w₀,w₂),(u₂,w₂,w₁)}

private def zk (K j : ℕ) (hK : 0 < K) :
    Finset (Fin (6 * K) × Fin (6 * K) × Fin (6 * K)) :=
  let u := fun r => zh K j r hK
  let w := fun r => zh K (j + 1) r hK
  zj (u 4) (u 3) (u 5) (w 0) (w 2) (w 1)

private def zl (K : ℕ) (hK : 0 < K) :
    Finset (Fin (6 * K) × Fin (6 * K) × Fin (6 * K)) :=
  (Finset.range K).biUnion (fun j => zi K j hK ∪ zk K j hK)

private def zm (K : ℕ) (hK : 0 < K) : Finset (Finset (Fin (6 * K))) :=
  (zl K hK).image (fun t => ({t.1,t.2.1,t.2.2} : Finset (Fin (6 * K))))

private def W {n} (t : Fin n × Fin n × Fin n) : Finset (Fin n) := {t.1, t.2.1, t.2.2}

private def iO {n} (o : Finset (Fin n × Fin n × Fin n)) (a b c : Fin n) :=
 (a,b,c) ∈ o ∨ (b,c,a) ∈ o ∨ (c,a,b) ∈ o

private theorem mE {n} {F : Finset (Finset (Fin n))} {e} : e ∈ SimplicialEdges F ↔ e.card = 2 ∧ ∃ t
 ∈ F, e ⊆ t := by
 simp only [SimplicialEdges,mem_filter,mem_biUnion,mem_powerset,and_comm]

private theorem Z {α} [DecidableEq α] (a b c : α) : ({a, c, b} : Finset α) = {a, b, c} ∧ ({b, a, c}
 : Finset α) = {a, b, c} ∧ ({b, c, a} : Finset α) = {a, b, c} ∧ ({c, a, b} : Finset α) = {a, b, c}
 := by
 refine ⟨?_,?_,?_,?_⟩ <;> (ext; simp only [mem_insert,mem_singleton]; tauto)

private theorem rS {α} {r : α → α → Prop} (s : ∀ {x y}, r x y → r y x) {x y} (h : ReflTransGen r x
 y) : ReflTransGen r y x :=
 ReflTransGen.mono (fun _ _ => s) _ _ (ReflTransGen.swap _ _ h)

private theorem lK {n} {F : Finset (Finset (Fin n))} (c : ∀ t ∈ F, t.card = 3) (l : ∀ v,
 IsSimpleCycleAdj (VertexLinkAdj F v)) {e} (g : e ∈ SimplicialEdges F) : (F.filter (e ⊆ ·)).card = 2
 := by
 obtain ⟨v,u,f,rfl⟩:=card_eq_two.mp (mE.mp g).1
 rw [← (l v).2.2.2.1 ⟨u,f.symm,g⟩,← Set.ncard_coe_finset]
 refine (Set.ncard_congr (fun w _=>({v,u,w.1} : Finset _))
  (fun _ h=>mem_filter.mpr ⟨h.2,insert_subset_insert v (by simp)⟩)
  (fun a b m _ h=>Subtype.ext (by simpa [a.2.1,Subtype.coe_ne_coe.mpr m.1.symm] using
   (h▸by simp : a.1∈({v,u,b.1} : Finset _)))) fun t ht => ?_).symm
 obtain ⟨d,s⟩:=mem_filter.mp (mem_coe.mp ht); obtain ⟨w,k⟩:=card_eq_one.mp
  (by rw [card_sdiff_of_subset s,c t d,card_pair f] : (t \ {v,u}).card=1)
 obtain ⟨i,j⟩ : w≠v∧w≠u :=
  not_or.mp fun h=>(mem_sdiff.mp (k▸mem_singleton_self w)).2 (by simpa using h)
 have q : ({v,u,w} : Finset _)=t:= by
  rw [← union_sdiff_of_subset s,k]; ext; simp only [mem_union,mem_insert,mem_singleton]; tauto
 exact ⟨⟨w,i,mE.mpr ⟨card_pair i.symm,t,d,q▸insert_subset_insert v (by simp)⟩⟩,
  ⟨Subtype.coe_ne_coe.mp j.symm,q.symm▸d⟩,q⟩

private theorem cQ {A B} {r : A → A → Prop} {s : B → B → Prop} (e : A ≃ B) (q : ∀ x y, s (e x) (e y)
 ↔ r x y) (c : IsSimpleCycleAdj r) : IsSimpleCycleAdj s := by
 obtain ⟨⟨k⟩,i,p,g,n⟩:=c; refine ⟨⟨e k⟩,fun u m => ?_,fun u w m => ?_,fun u => ?_,
   fun u w => ?_⟩ <;> obtain ⟨a,rfl⟩:=e.surjective u
 · exact i a ((q a a).mp m)
 · obtain ⟨b,rfl⟩:=e.surjective w; exact (q b a).mpr (p a b ((q a b).mp m))
 · rw [← g a,← Set.ncard_image_of_injective _ e.injective]; congr 1
   ext w; obtain ⟨b,rfl⟩:=e.surjective w; simp [q]
 · obtain ⟨b,rfl⟩:=e.surjective w
   exact ReflTransGen.lift e (fun _ _=>(q _ _).mpr) _ _ (n a b)

private theorem zy {m j} (g : 3 ≤ m) (k : j < m) : (j + 1) % m < m ∧ (j + 1) % m ≠ j ∧ (j + m - 1) %
 m < m ∧ ((j + m - 1) % m + 1) % m = j ∧ (j + m - 1) % m ≠ j ∧ (j + 1) % m ≠ (j + m - 1) % m ∧ ((j +
 1) % m + m - 1) % m = j := by
 have e a b (h : b<m) : a=b∨a=b+m→a%m=b:= by
  rintro (rfl|rfl); exacts [Nat.mod_eq_of_lt h,by rw [Nat.add_mod_right,Nat.mod_eq_of_lt h]]
 rw [e (j+m - 1) (if j=0 then m - 1 else j - 1) (by split_ifs <;> omega)
   (by split_ifs <;> omega),e (j+1) (if j+1<m then j+1 else 0) (by split_ifs <;> omega)
   (by split_ifs <;> omega),e _ j k (by split_ifs <;> omega),
  e _ j k (by split_ifs <;> omega)]; split_ifs <;> omega

private theorem vQ {K} (p : 0 < K) (j r) : (zh K j r p).1 / 6 = j % K ∧ (zh K j r p).1 % 6
 = r % 6 := by
 dsimp only [zh]; omega

private theorem vE {K a b} (p : 0 < K) (h : a % K = b % K) (s) :
  zh K a s p = zh K b s p := Fin.ext (by dsimp only [zh]; rw [h])

private theorem vd {K} (p : 0 < K) (x : Fin (6 * K)) : zh K (x.1 / 6) (x.1 % 6) p = x ∧ x.1 / 6
 < K ∧ x.1 % 6 < 6 :=
 ⟨Fin.ext (by dsimp only [zh]; rw [Nat.mod_eq_of_lt (by omega),
  Nat.mod_eq_of_lt (by omega)]; omega),by omega,by omega⟩

private def g7 {α} (a b c d e f g : α) : ℕ → α
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | _ + 6 => g

private def Y : ℕ → ℕ | 0 => 7 | 1 => 5 | 2 => 6 | 3 => 6 | 4 => 5 | _ => 7

private theorem d3 (r) : 3 ≤ Y r := by rcases r with _ | _ | _ | _ | _ | _ <;> simp [Y]

private def vN (r) (i : Fin (Y r)) : Fin (Y r) :=
 ⟨(i.1 + 1) % Y r,Nat.mod_lt _ (by have := d3 r; omega)⟩

private theorem lA {r} (h : r < 6) (P : ∀ s, Fin (Y s) → Prop) (a : ∀ i, P 0 i) (b : ∀ i, P 1 i)
 (c : ∀ i, P 2 i) (d : ∀ i, P 3 i) (e : ∀ i, P 4 i) (f : ∀ i, P 5 i) (i : Fin (Y r)) : P r i := by
 rcases (by omega : r=0∨r=1∨r=2∨r=3∨r=4∨r=5) with
  rfl|rfl|rfl|rfl|rfl|rfl; exacts [a i,b i,c i,d i,e i,f i]

private def tL K (p : 0 < K) (j r : ℕ) (i : Fin (Y r)) : Fin (6 * K) :=
 let v s := zh K j s p; let u s := zh K ((j + K - 1) % K) s p
 let w s := zh K (j + 1) s p; let z := v 0
 (match r with
 | 0 => g7 (v 2) (v 4) (v 5) (v 1) (u 5) (u 4) (u 3) | 1 => g7 (v 3) (v 2) (u 5) z (v 5) z z
 | 2 => g7 (v 1) (v 3) (v 4) z (u 3) (u 5) z | 3 => g7 (v 4) (v 2) (v 1) (v 5) (w 2) (w 0) z
 | 4 => g7 z (v 2) (v 3) (w 0) (v 5) z z
 | _ + 5 => g7 (v 1) z (v 4) (w 0) (w 1) (w 2) (v 3)) i.1

private theorem tK {K j r} (h : 3 ≤ K) (p : 0 < K) (E : j < K) (F : r < 6) : Injective (tL K p j r)
 ∧ (∀ i, tL K p j r i ≠ zh K j r p) ∧ ∀ i, iO (zl K p) (zh K j r p) (tL K p
 j r i) (tL K p j r (vN r i)) := by
 obtain ⟨_,H,A,I,J,_⟩:=zy h E; have G:=Nat.mod_eq_of_lt E
 let tg (x : Fin (6 * K)) : ℕ := (if x.1 / 6 = j then 0 else 6) + x.1 % 6
 have hn s (hs : s < 6) : tg (zh K j s p) = s ∧ tg (zh K ((j + K - 1) % K) s p) = 6 + s ∧
     tg (zh K (j + 1) s p) = 6 + s := by
   simp [tg, (vQ p _ _).1, (vQ p _ _).2, Nat.mod_eq_of_lt hs, G, H, J]
 have ⟨j0, u0, w0⟩ := hn 0 (by omega); have ⟨j1, u1, w1⟩ := hn 1 (by omega)
 have ⟨j2, u2, w2⟩ := hn 2 (by omega); have ⟨j3, u3, w3⟩ := hn 3 (by omega)
 have ⟨j4, u4, w4⟩ := hn 4 (by omega); have ⟨j5, u5, w5⟩ := hn 5 (by omega)
 have C {S} (hs : S⊆zl K p) {a b c} :
     iO S a b c→iO (zl K p) a b c:=Or.imp (hs ·) (Or.imp (hs ·) (hs ·))
 have D {a} (ha : a<K) {x y z} (h : iO (zk K a p) x y z) :=
   C (fun _ m=>mem_biUnion.mpr ⟨a,mem_range.mpr ha,mem_union_right _ m⟩) h
 let L:=tL K p j
 refine ⟨lA F (fun s i => ∀ l,L s i=L s l→i=l) ?_ ?_ ?_ ?_ ?_ ?_,
   lA F (fun s i=>L s i≠zh K j s p) ?_ ?_ ?_ ?_ ?_ ?_,
   lA F (fun s i=>iO _ (zh K j s p) (L s i) (L s (vN s i))) ?_ ?_ ?_ ?_ ?_ ?_⟩
 all_goals first
   | (intro i l e; have et := congrArg tg e; fin_cases i <;> fin_cases l <;> first | rfl |
        (exfalso; dsimp [L, tL, g7] at et
         norm_num only [j0,u0,w0,j1,u1,w1,j2,u2,w2,j3,u3,w3,j4,u4,w4,j5,u5,w5] at et))
   | (intro i e; have et := congrArg tg e; fin_cases i <;>
        (dsimp [L, tL, g7] at et
         norm_num only [j0,u0,w0,j1,u1,w1,j2,u2,w2,j3,u3,w3,j4,u4,w4,j5,u5,w5] at et))
   | (intro i; fin_cases i <;> first
       | (refine C (fun _ m=>mem_biUnion.mpr ⟨j,mem_range.mpr E,mem_union_left _ m⟩) ?_
          simp [L,tL,g7,vN,Y,iO,zi]; done)
       | (refine D E ?_; simp [L,tL,g7,vN,Y,iO,zk,zj]
          done)
       | (dsimp only [L,tL,vN,Y]; simp only [g7,vE p (G.trans I.symm)]
          exact D A (by simp [iO,zk,zj])))

private theorem V {K a b c} (p : 0 < K) (h : iO (zl K p) a b c) : ({a, b, c} :
 Finset _) ∈ zm K p := by
 rcases h with h | h | h; exacts [mem_image.mpr ⟨_,h,rfl⟩,
  (Z a b c).2.2.1▸mem_image.mpr ⟨_,h,rfl⟩,(Z a b c).2.2.2▸mem_image.mpr ⟨_,h,rfl⟩]

private theorem tM {K} (hK : 3 ≤ K) (p : 0 < K) : (∀ q ∈ zl K p, q.1 ≠ q.2.1 ∧ q.2.1
 ≠ q.2.2 ∧ q.2.2 ≠ q.1) ∧ (∀ t ∈ zm K p, t.card = 3) ∧ (∀ q ∈ zl K p, ∀ s
 ∈ zl K p, W q = W s → q = s) ∧ (∀ v, (zm K p).filter (v ∈ ·) =
 univ.image fun i => ({v, tL K p (v.1 / 6) (v.1 % 6) i, tL K p (v.1 / 6) (v.1 % 6) (vN _ i)} :
 Finset _)) ∧ ∀ v u, ({v, u} : Finset _) ∈ SimplicialEdges (zm K p) ↔ ∃ i, tL K p (v.1 /
 6) (v.1 % 6) i = u := by
 let F:=zm K p; let o:=zl K p
 have A q (m : q∈o) : q.1≠q.2.1∧q.2.1≠q.2.2∧q.2.2≠q.1:= by
   have f {x y : Fin (6*K)} (h : x.1%6≠y.1%6) : x≠y:=fun e=>h (e▸rfl)
   obtain ⟨_,_,m⟩:=mem_biUnion.mp m; rcases mem_union.mp m with h | h <;>
    simp only [zi,zk,zj,mem_insert,
     mem_singleton] at h <;> rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>
    refine ⟨f ?_,f ?_,f ?_⟩ <;> simp only [(vQ p _ _).2] <;> omega
 have B t (m : t∈F) : t.card=3:=let ⟨_,m,e⟩:=mem_image.mp m
   let ⟨a,b,c⟩:=A _ m
   e▸(card_insert_of_notMem (by simp [a,c.symm])).trans (congrArg (· + 1) (card_pair b))
 have C {α} [DecidableEq α] (a b c d e f : α) : ({a,b,c,d,e,f} : Finset α).card≤6:= by
   iterate 5 refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
   exact (card_singleton _).le
 have : o.card≤12*K:=card_biUnion_le.trans ((sum_le_sum fun _ _=>(card_union_le _ _).trans
   (Nat.add_le_add (C ..) (C ..))).trans (by simp [mul_comm]))
 let L (v : Fin (6*K)):=tL K p (v.1/6) (v.1%6)
 let g v i : Finset _ := {v,L v i,L v (vN _ i)}
 have D v : univ.image (g v)⊆F.filter (v ∈ ·)∧(univ.image (g v)).card=Y (v.1%6):= by
   obtain ⟨H,I,J⟩:=vd p v; obtain ⟨c,M,N⟩:=tK hK p I J; rw [H] at M N
   refine ⟨image_subset_iff.mpr fun i _=>mem_filter.mpr ⟨V p (N i),by simp [g]⟩,
    (card_image_of_injective _ fun i l e=>Fin.ext ?_).trans (by simp)⟩
   have O:=d3 (v.1%6); have P:=zy O i.2; have f:=e▸(by simp [g] : L v i∈g v i)
   have k:=e▸(by simp [g] : L v (vN _ i)∈g v i); dsimp only [g,L] at f k
   simp only [vN,mem_insert,mem_singleton,M,false_or,c.eq_iff,Fin.ext_iff] at f k
   exact f.elim id fun a=>(k.elim (fun b=>(zy O l.2).2.2.2.2.2.1
    (by rw [← a,← P.2.2.2.2.2.2,b])) fun b=>P.2.1 (b.trans a.symm)).elim
 have : ∑ v : Fin (6*K),Y (v.1%6)=36*K:= by
   rw [← (finProdFinEquiv.trans (finCongr (mul_comm K 6))).sum_comp,Fintype.sum_prod_type]
   simp [Y,Fin.sum_univ_six,finProdFinEquiv_apply_val,mul_comm]
 have : ∑ v,(F.filter (v ∈ ·)).card=3*F.card:= by
   simp only [card_filter]; rw [sum_comm,sum_congr rfl fun T m=> by
    rw [← card_filter,filter_mem_eq_inter,univ_inter,B T m]]; simp [mul_comm]
 have G (v : Fin (6*K)) (_ : v∈univ):=(D v).2▸card_le_card (D v).1
 have:=sum_le_sum G; have : F.card≤o.card:=card_image_le
 have E v : F.filter (v ∈ ·)=univ.image (g v):=(eq_of_subset_of_card_le (D v).1
   (by rw [(D v).2]; exact ((sum_eq_sum_iff_of_le G).mp (by omega) v (mem_univ v)).symm.le)).symm
 refine ⟨A,B,fun _ a _ b=>injOn_of_card_image_eq (by omega : F.card=o.card) a b,E,
   fun v u=>⟨fun Q => ?_,fun ⟨i,e⟩ => ?_⟩⟩
 · obtain ⟨R,T,S,U⟩:=mE.mp Q
   obtain ⟨i,_,rfl⟩:=mem_image.mp (E v▸mem_filter.mpr ⟨S,U (by simp)⟩)
   exact (by simpa [g,show u≠v by rintro rfl; simp at R] using U (by simp : u∈_) :
    u=_∨u=_).elim (⟨i,·.symm⟩) (⟨_,·.symm⟩)
 · obtain ⟨H,I,J⟩:=vd p v; obtain ⟨_,M,N⟩:=tK hK p I J; rw [H] at M N
   exact e▸mE.mpr ⟨card_pair (M i).symm,_,V p (N i),insert_subset_insert v (by simp)⟩

private theorem tE {K j r k} (h : 3 ≤ K) (p : 0 < K) (c : j < K) (d : r < 6) (e : k < Y r) :
 ({zh K j r p, tL K p j r ⟨k, e⟩} : Finset _) ∈ SimplicialEdges (zm K p) := by
 obtain ⟨a,b⟩:=vQ p j r; rw [Nat.mod_eq_of_lt c] at a; rw [Nat.mod_eq_of_lt d] at b
 refine ((tM h p).2.2.2.2 _ _).mpr ⟨⟨k,b.symm▸e⟩,?_⟩
 generalize (zh K j r p).1/6=x,(zh K j r p).1%6=y at a b; subst a b; rfl

private theorem zo (K : ℕ) (hK : 3 ≤ K) (hpos : 0 < K) :
 IsClosedSimplicialSurface (zm K hpos) := by
 obtain ⟨A,B,W,X,C⟩:=tM hK hpos; let F:=zm K hpos
 have D v : IsSimpleCycleAdj (VertexLinkAdj F v):= by
  obtain ⟨E,G,H⟩:=vd hpos v; obtain ⟨I,J,L⟩:=tK hK hpos G H; rw [E] at J L
  let c:=tL K hpos (v.1/6) (v.1%6); have M:=d3 (v.1%6)
  have N : ∀ k (g : k<Y (v.1%6)),ReflTransGen (fun i l=>vN _ i=l∨vN _ l=i)
     ⟨0,by omega⟩ ⟨k,g⟩:=fun k=> by
   induction k with | zero=>exact fun _ => .refl | succ _ f =>
     exact fun g=>(f (Nat.lt_of_succ_lt g)).tail (.inl (Fin.ext (Nat.mod_eq_of_lt g)))
  refine cQ (.ofBijective (fun i=>(⟨c i,J i,(C v _).mpr ⟨i,rfl⟩⟩ : VertexLinkSet F v))
   ⟨fun _ _ e=>I (Subtype.ext_iff.mp e),fun ⟨u,_,e⟩=>let ⟨i,r⟩:=(C v u).mp e
     ⟨i,Subtype.ext r⟩⟩) (fun i l=>⟨fun ⟨g,f⟩=> by
     obtain ⟨_,_,s⟩:=mem_image.mp (X v▸mem_filter.mpr ⟨f,by simp⟩)
     have a:=s▸(by simp : c i∈({v,c i,c l} : Finset _))
     have b:=s▸(by simp : c l∈({v,c i,c l} : Finset _))
     dsimp only [c] at a b; simp only [mem_insert,mem_singleton,J,false_or,I.eq_iff] at a b
     rcases a with rfl|rfl <;> rcases b with rfl|rfl <;>
      (first | exact absurd rfl g | exact .inl rfl | exact .inr rfl),fun h =>
     ⟨fun e=>(zy M i.2).2.1 (by rwa [← I (Subtype.ext_iff.mp e),or_self,Fin.ext_iff]
      at h),h.elim (· ▸ V hpos (L i)) (· ▸ (Z v (c l) _).1▸V hpos (L l))⟩⟩)
   ⟨⟨⟨0,by omega⟩⟩,fun i h=>(zy M i.2).2.1 (by simpa [vN,Fin.ext_iff] using h),
     fun _ _=>Or.symm,fun i => ?_,fun i l=>(rS Or.symm (N i.1 i.2)).trans (N l.1 l.2)⟩
  have O:=zy M i.2; let P : Fin (Y _):=⟨_,O.2.2.1⟩
  rw [show {l | vN _ i=l∨vN _ l=i} = {vN _ i,P} from Set.ext fun l =>
   ⟨fun h=>Or.imp Eq.symm (fun (e : vN _ l=i)=>Fin.ext (by
     dsimp only [P]; rw [← congrArg Fin.val e]; exact (zy M l.2).2.2.2.2.2.2.symm)) h,
    fun h=>Or.imp Eq.symm (fun (e : l=P)=>e▸Fin.ext O.2.2.2.1) h⟩,
   Set.ncard_pair (Fin.ne_of_val_ne O.2.2.2.2.2.1)]
 let T:=zh K 0 0 hpos; let U x y:=({x,y} : Finset _)∈SimplicialEdges F
 have Q {j} (c : j<K) r k {y} (d : r<6:= by omega) (e : k<Y r:= by simp [Y])
   (f : tL K hpos j r ⟨k,e⟩=y:= by rfl) : U (zh K j r hpos) y:=f▸tE hK hpos c d e
 have b0 j : j<K→ReflTransGen U T (zh K j 0 hpos):= by
  induction j with
  | zero=>exact fun _ => .refl
  | succ k ih =>
   intro g; have l:=Nat.lt_of_succ_lt g; exact ((ih l).tail (Q l 0 1)).tail (Q l 4 3)
 have R x : ReflTransGen U T x:= by
  obtain ⟨hx,G,H⟩:=vd hpos x; rw [← hx]; have h:=b0 _ G
  match x.1%6,H with
  | 0,_=>exact h | 1,_=>exact h.tail (Q G 0 3) | 2,_=>exact h.tail (Q G 0 0)
  | 3,_=>exact (h.tail (Q G 0 3)).tail (Q G 1 0) | 4,_=>exact h.tail (Q G 0 1)
  | 5,_=>exact h.tail (Q G 0 2) | _+6,q=>omega
 have S v : ∃ t∈F,v∈t:=let ⟨⟨_,_,m⟩⟩:=(D v).1
  let ⟨_,t,h,s⟩:=mE.mp m; ⟨t,h,s (by simp)⟩
 refine ⟨let ⟨t,m,_⟩:=S ⟨0,by omega⟩; ⟨t,m⟩,B,S,fun _=>lK B D,D,
  fun u w=>(rS (fun h=> by dsimp only [U]; rwa [pair_comm]) (R u)).trans (R w),
  zl K hpos,fun _ _ _=>A _,fun _=> by simp [zm],
  fun _ _ _ a _ _ _ b=>W _ a _ b,fun v u ⟨w,g⟩ => ?_⟩
 obtain ⟨i,rfl⟩:=(C v u).mp (mE.mpr ⟨card_pair (by
  rcases g with h | h | h <;> (have:=A _ h; tauto)),_,V hpos g,
  insert_subset_insert v (by simp)⟩)
 obtain ⟨E,G,H⟩:=vd hpos v; obtain ⟨_,_,d,e,_⟩:=zy (d3 _) i.2
 have P:=(tK hK hpos G H).2.2 ⟨_,d⟩; rw [E,show vN _ ⟨_,d⟩=i from Fin.ext e] at P
 exact ⟨_,by dsimp only [iO] at P; tauto⟩

private theorem zq {n : ℕ} {faces : Finset (Finset (Fin n))} (hsurf :
 IsClosedSimplicialSurface faces) {t : Finset (Fin n)} (ht : t ∈ faces) : ∃ t' ∈ faces, (t ∩
 t').card = 2 := by
 have c:=hsurf.2.1 t ht; obtain ⟨e,m⟩:=powersetCard_nonempty.mpr (by omega : 2≤t.card)
 obtain ⟨a,b⟩:=mem_powersetCard.mp m; obtain ⟨s,m⟩:=card_pos.mp (by
  rw [card_erase_of_mem (mem_filter.mpr ⟨ht,a⟩),hsurf.2.2.2.1 e (mE.mpr ⟨b,t,ht,a⟩)]; omega)
 obtain ⟨d,f,g⟩:= by simpa only [mem_erase,mem_filter] using m
 have:=card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left,fun q =>
  d (eq_of_subset_of_card_le (inter_eq_left.mp q) (by rw [c,hsurf.2.1 s f])).symm⟩)
 exact ⟨s,f,le_antisymm (by omega) (b▸card_le_card (subset_inter a g))⟩

private theorem zr {K : ℕ} (hK : 3 ≤ K) (hpos : 0 < K) {E : Type*} (indep4
 : (Fin 4 → E) → Prop) (hperm : ∀ (f : Fin 4 → E) (σ : Equiv.Perm (Fin 4)), indep4 f → indep4 (f ∘
 σ)) (q : Fin (6 * K) → E) (hlat : ∀ j < K, let v := fun r => q (zh K j r hpos); indep4 ![v 1,
 v 3, v 2, v 5] ∧ indep4 ![v 3, v 2, v 1, v 4] ∧ indep4 ![v 4, v 2, v 3, v 0] ∧ indep4 ![v 0, v 4, v
 2, v 5] ∧ indep4 ![v 0, v 5, v 1, v 4] ∧ indep4 ![v 1, v 5, v 0, v 3]) (hcol : ∀ j < K,
 let u₀ := q (zh K j 4 hpos); let u₁ := q (zh K j 3 hpos);
 let u₂ := q (zh K j 5 hpos); let w₀ := q (zh K (j + 1) 0 hpos);
 let w₁ := q (zh K (j + 1) 2 hpos); let w₂ := q (zh K (j + 1) 1 hpos); indep4 ![u₀, u₁,
 u₂, w₀] ∧ indep4 ![u₀, u₁, w₁, w₀] ∧ indep4 ![w₀, u₁, u₂, w₁] ∧ indep4 ![u₀, u₂, w₀, w₂] ∧ indep4
 ![u₁, u₂, w₁, w₂] ∧ indep4 ![w₀, w₁, u₂, w₂] ∧ indep4 ![u₀, u₁, q (zh K j 2 hpos), w₀] ∧
 indep4 ![u₁, u₂, q (zh K j 1 hpos), w₁] ∧ indep4 ![u₂, u₀, q (zh K j 0 hpos), w₀] ∧
 indep4 ![w₀, w₁, q (zh K (j + 1) 4 hpos), u₁] ∧ indep4 ![w₁, w₂, q (zh K (j + 1) 3 hpos),
 u₂] ∧ indep4 ![w₂, w₀, q (zh K (j + 1) 5 hpos), u₂]) : ∀ t₁ ∈ zm K hpos, ∀ t₂ ∈
 zm K hpos, (t₁ ∩ t₂).card = 2 → ∃ f : Fin 4 → Fin (6 * K), Function.Injective f ∧
 (Finset.univ.image f) = t₁ ∪ t₂ ∧ indep4 (q ∘ f) := by
 have _ := @hperm; obtain ⟨_,A,_,y,o⟩:=tM hK hpos; intro k W l X V
 obtain ⟨a,b,_,f⟩:=card_eq_two.mp V
 obtain ⟨v,u,p,U⟩ : ∃ v u,u.1%6≤v.1%6∧k ∩ l = {v,u} :=
  if h : b.1%6≤a.1%6 then ⟨a,b,h,f⟩ else ⟨b,a,by omega,f.trans (pair_comm _ _)⟩
 obtain ⟨i,rfl⟩:=(o v u).mp (mE.mpr ⟨U▸V,k,W,U▸inter_subset_left⟩)
 obtain ⟨B,C,D⟩:=vd hpos v; obtain ⟨E,F,_⟩:=tK hK hpos C D; rw [B] at F
 let L:=tL K hpos (v.1/6); let c:=L (v.1%6); have G:=d3 (v.1%6)
 have H:=zy G i.2; let I : Fin _:=⟨_,H.2.2.1⟩; let J:=vN _ i
 have M T (g : T∈zm K hpos) (R : {v,c i} ⊆ T) :
   T = {v,c i,c J} ∨ T = {v,c I,c i} := by
  obtain ⟨s,_,rfl⟩:=mem_image.mp (y v▸mem_filter.mpr ⟨g,R (by simp)⟩)
  have f:=R (by simp : c i∈_); dsimp only [c,L] at f
  simp only [mem_insert,mem_singleton,F,false_or,E.eq_iff] at f
  rcases f with rfl|rfl; · exact .inl rfl
  exact .inr (by rw [show s=I from Fin.ext (zy G s.2).2.2.2.2.2.2.symm,
   show vN _ I=vN _ s from Fin.ext H.2.2.2.1])
 have N (x y z w : Fin (6*K)) : ({x,y,z} : Finset _) ∪ {x,w,y} = {x,y,w,z} := by
  ext; simp only [mem_union,mem_insert,mem_singleton]; tauto
 have O : k≠l:=fun e=> by rw [e,inter_self,A _ X] at V; omega
 have Z : k ∪ l = {v,c i,c I,c J} := by
  rcases M k W (U▸inter_subset_left) with rfl|rfl <;>
   rcases M l X (U▸inter_subset_right) with rfl|rfl
  exacts [(O rfl).elim,N ..,(union_comm _ _).trans (N ..),(O rfl).elim]
 obtain ⟨a,b,d,e,f,g⟩:=hlat _ C; obtain ⟨j,k,l,n,o,r,s,t,u,_,_,_⟩:=hcol _ C
 have Q:=zy hK C; obtain ⟨_,_,_,_,_,_,_,_,_,w,x,y⟩:=hcol _ Q.2.2.1
 simp only [vE hpos (Q.2.2.2.1.trans (Nat.mod_eq_of_lt C).symm)] at w x y
 let P s := ∃ a b d e,({a,b,d,e} : Finset _)=s∧indep4 ![q a,q b,q d,q e]
 have m {r i a b d e s} (g : indep4 ![q a,q b,q d,q e]) (p : {a,b,d,e} = s:= by
  dsimp only [L,tL,vN,Y]; norm_num only; simp [g7,Subset.antisymm_iff,insert_subset_iff]) :
  (L r i).1%6≤r→P s:=fun _=>⟨a,b,d,e,p,g⟩
 have z {r i s} (A : ¬ (L r i).1%6≤r:= by
  dsimp only [L,tL,Y]; simp only [g7,(vQ hpos _ _).2]; omega) :
  (L r i).1%6≤r→P s:=(absurd · A)
 obtain ⟨a,b,d,e,R,A⟩ : P {v,c i,c I,c J} := by
  dsimp only [c,I,J]; nth_rw 1 [← B]; refine lA D (fun r i=>(L r i).1%6≤r →
   P {zh K (v.1/6) r hpos,L r i,L r ⟨(i.1+Y r - 1)%Y r,
    Nat.mod_lt _ (by have:=d3 r; omega)⟩,L r (vN r i)}) ?_ ?_ ?_ ?_ ?_ ?_ i p <;> intro i <;>
   fin_cases i
  exacts [z,z,z,z,z,z,z,z,z,z,m y,z,m x,z,z,m w,z,z,z,m b,m a,z,m l,
   m k,m e,m d,m s,m j,z,m g,m f,m u,m n,m r,m o,m t]
 have S : univ.image ![a,b,d,e] = {a,b,d,e} := by
  ext x; simp [Fin.exists_fin_succ,eq_comm]
 refine ⟨_,fun _ _=>(card_image_iff (s:=univ)).mp ?_ (mem_univ _) (mem_univ _),
  S.trans (R.trans Z.symm),
  (show q ∘ ![a,b,d,e] = ![q a,q b,q d,q e] by ext s; fin_cases s <;> rfl).symm▸A⟩
 have n k : v≠c k:=(F k).symm; rw [S,R,card_insert_of_notMem (by simp [n]),
  card_insert_of_notMem (by
  simp [c,L,E.eq_iff,Fin.ext_iff,J,vN,I,H.2.1.symm,H.2.2.2.2.1.symm]),card_pair
  (E.ne (Fin.ne_of_val_ne H.2.2.2.2.2.1).symm)]; rfl

private theorem zs {K : ℕ} (hK : 3 ≤ K) (hpos : 0 < K) {E : Type*} (d : E → E →
 ℝ) (hd_refl : ∀ x, d x x = 0) (hd_symm : ∀ x y, d x y = d y x) (p q : Fin (6 * K) → E) : (∀ e ∈
 SimplicialEdges (zm K hpos), ∀ u ∈ e, ∀ v ∈ e, d (q u) (q v) = d (p u) (p v)) ↔ (∀ j <
 K, let vp := fun r => p (zh K j r hpos); let vq := fun r => q (zh K j r hpos); (∀ a b :
 Fin 6, a ≠ b → a.1 + 3 ≠ b.1 → b.1 + 3 ≠ a.1 → d (vq a.1) (vq b.1) = d (vp a.1) (vp b.1)) ∧
 (let up₀ := vp 4; let up₁ := vp 3; let up₂ := vp 5; let wp₀ := p (zh K (j + 1) 0 hpos);
 let wp₁ := p (zh K (j + 1) 2 hpos); let wp₂ := p (zh K (j + 1) 1 hpos); let uq₀ := vq 4;
 let uq₁ := vq 3; let uq₂ := vq 5; let wq₀ := q (zh K (j + 1) 0 hpos);
 let wq₁ := q (zh K (j + 1) 2 hpos); let wq₂ := q (zh K (j + 1) 1 hpos); d wq₀ uq₀ = d wp₀
 up₀ ∧ d wq₀ uq₁ = d wp₀ up₁ ∧ d wq₀ uq₂ = d wp₀ up₂ ∧ d wq₁ wq₀ = d wp₁ wp₀ ∧ d wq₁ uq₁ = d wp₁ up₁
 ∧ d wq₁ uq₂ = d wp₁ up₂ ∧ d wq₂ wq₀ = d wp₂ wp₀ ∧ d wq₂ wq₁ = d wp₂ wp₁ ∧ d wq₂ uq₂ = d wp₂ up₂))
 := by
 let R x y:=d (q x) (q y)=d (p x) (p y)
 have A {x y} (h : R x y) : R y x:= by dsimp only [R]; rw [hd_symm (q _),hd_symm (p _),h]
 refine ⟨fun f j E => ?_,fun c e m u i v l=>if G : u=v then by simp [G,hd_refl] else ?_⟩
 · have B {a r y} (g : a<K) (k) (F : r<6:= by omega) (h : k<Y r:= by simp [Y])
     (e : tL K hpos a r ⟨k,h⟩=y:= by rfl) : R (zh K a r hpos) y :=
     e▸f _ (tE hK hpos g F h) _ (by simp) _ (by simp)
   have C:=vE hpos (Nat.mod_mod (j+1) K).symm; refine ⟨fun a b o g h => ?_,?_⟩
   · fin_cases a <;> fin_cases b <;> first
       | exact (o rfl).elim | exact (g rfl).elim | exact (h rfl).elim | exact B E 0
       | exact B E 1 | exact B E 2 | exact B E 3 | exact B E 4 | exact B E 6
   · have m:=(zy hK E).1; dsimp only; exact ⟨A (B E 3),A (B E 5),A (B E 3),
       by rw [C,C]; exact B m 3,A (B E 4),A (B E 5),by rw [C,C]; exact B m 3,
       by rw [C,C]; exact B m 1,A (B E 4)⟩
 · obtain ⟨s,rfl⟩:=((tM hK hpos).2.2.2.2 u v).mp (eq_of_subset_of_card_le
     (insert_subset i (singleton_subset_iff.mpr l)) (by rw [(mE.mp m).1,card_pair G])▸m)
   obtain ⟨w,E,F⟩:=vd hpos u; have D:=zy hK E
   obtain ⟨o,_,_,_,_,_,_,_,_,_⟩:=c _ E
   obtain ⟨_,g,h,j,_,k,n,_,_,r⟩:=c _ D.2.2.1
   simp only [vE hpos (D.2.2.2.1.trans (Nat.mod_eq_of_lt E).symm)] at g h j k n r
   change R u _; nth_rw 1 [← w]
   refine lA F (fun r s=>R (zh K (u.1/6) r hpos) (tL K hpos (u.1/6) r s))
     ?_ ?_ ?_ ?_ ?_ ?_ s <;> intro s <;> fin_cases s <;> dsimp only [tL,R] <;> simp only [g7] <;>
     first
       | (refine o ⟨_,by omega⟩ ⟨_,by omega⟩ (by simp) ?_ ?_ <;> (dsimp only; omega))
       | assumption | exact A (by assumption)

private def zA {V} (r : V → V → Prop) (b d u w : V) : Prop :=
 r u w ∧ ¬ ((u = b ∧ w = d) ∨ (u = d ∧ w = b))

private def Q {α} (a b c u v : α) : Prop :=
 (u = a ∧ v = b) ∨ (u = b ∧ v = c) ∨ (u = c ∧ v = a)

private theorem X {n B p x y} (c : x ≠ p) (h : ({p, x, y} : Finset (Fin n)) ∈ B) : x ∈
 VertexLinkSet B p :=
 ⟨c,mE.mpr ⟨card_pair c.symm,_,h,insert_subset_insert p (by simp)⟩⟩

private theorem T {n N B p q r u w} {k : Fin n → Fin N} (c : Injective k) (d : p ≠ q ∧ q ≠ r ∧ r ≠
 p) (t : ({p, q, r} : Finset _) ∈ B) (i : u ≠ k p) (j : w ≠ k p) : (u ≠ w ∧ ({k p, u, w} : Finset _)
 ∈ (B.erase {p, q, r}).image (image k)) ↔ ∃ x y : VertexLinkSet B p, k x.1 = u ∧ k y.1 = w ∧ zA
 (VertexLinkAdj B p) ⟨q, X d.1.symm t⟩ ⟨r, X d.2.2 ((Z p q r).1 ▸ t)⟩ x y := by
 have Q {x y} (f : x≠p) (g : y≠p) (o : x≠y) : ({p,x,y} : Finset _) = {p,q,r} ↔
   (x=q∧y=r)∨(x=r∧y=q):=⟨fun e=> by
  have a : x∈({p,q,r} : Finset _):=e▸by simp
  have b : y∈({p,q,r} : Finset _):=e▸by simp
  simp only [mem_insert,mem_singleton,f,g,false_or] at a b
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> tauto,
  by rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩); exacts [rfl,(Z p _ _).1]⟩
 refine ⟨fun ⟨l,m⟩ => ?_,fun ⟨x,y,F,G,⟨H,K⟩,no⟩=>F▸G ▸
  let o:=Subtype.coe_ne_coe.mpr H; ⟨c.ne o,mem_image.mpr ⟨_,mem_erase.mpr
   ⟨by simpa [Q x.2.1 y.2.1 o,Subtype.ext_iff] using no,K⟩,by simp⟩⟩⟩
 obtain ⟨s,I,A⟩:=mem_image.mp m
 have C z (J : z∈({k p,u,w} : Finset _)):=mem_image.mp (A▸J)
 obtain ⟨x,_,rfl⟩:=C u (by simp); obtain ⟨y,_,rfl⟩:=C w (by simp)
 obtain ⟨D,E⟩:=mem_erase.mp (image_injective c (A.trans (by simp : _=image k {p,x,y}))▸I)
 exact ⟨⟨x,X (c.ne_iff.mp i) E⟩,⟨y,X (c.ne_iff.mp j) ((Z p x y).1▸E)⟩,rfl,rfl,
  ⟨Subtype.coe_ne_coe.mp (c.ne_iff.mp l),E⟩,by
  simpa [Q (c.ne_iff.mp i) (c.ne_iff.mp j) (c.ne_iff.mp l),Subtype.ext_iff] using D⟩

private theorem U {n N B p z} {k : Fin n → Fin N} (c : Injective k) (g : z ≠ k p) (h : ({k p, z} :
 Finset _) ∈ (SimplicialEdges B).image (image k)) : ∃ x : VertexLinkSet B p, k x.1 = z := by
 obtain ⟨_,e,i⟩:=mem_image.mp h
 obtain ⟨x,_,rfl⟩:=mem_image.mp (i▸mem_insert_of_mem (mem_singleton_self z))
 exact ⟨⟨x,c.ne_iff.mp g,image_injective c (i.trans (by simp : _=image k {p,x}))▸e⟩,rfl⟩

private theorem A {n B} (b : IsClosedSimplicialSurface B) {T e : Finset (Fin n)} (t : T ∈ B)
  (h : e ∈ SimplicialEdges B) : ∃ s ∈ B.erase T, e ⊆ s := if c : e ⊆ T then
  let ⟨s, m⟩ := card_pos.mp (by
    rw [filter_erase, card_erase_of_mem (mem_filter.mpr ⟨t, c⟩), b.2.2.2.1 e h]; omega)
  ⟨s, (mem_filter.mp m).1, (mem_filter.mp m).2⟩
  else let ⟨_, s, m, p⟩ := mE.mp h; ⟨s, mem_erase.mpr ⟨fun q => c (q ▸ p), m⟩, p⟩

end

section

open Metric Finset Matrix Filter Function Submodule WithLp

open PiLp (norm_sq_eq_of_L2 continuousLinearEquiv)

open ContinuousLinearMap (proj apply inl inr continuous_det)

open LinearMap (det_toLpLin injective_iff_surjective)

open Fin (sum_univ_three sum_univ_four sum_univ_five sum_univ_add sum_univ_castSucc addCases
 last lastCases natAdd castAdd castSucc isValue reduceFinMk zero_eta mk_one val_zero val_one
 val_two)

private noncomputable def zD (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) := toLp 2 ![x, y, z]

private noncomputable def zE (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
 toLp 2 (crossProduct u.ofLp v.ofLp)

private def D (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) :=
 (of ![(p 1 - p 0).ofLp, (p 2 - p 0).ofLp, (p 3 - p 0).ofLp]).det

private noncomputable def E (a : Matrix (Fin 3) (Fin 3) ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
 EuclideanSpace ℝ (Fin 3) := toLp 2 (a *ᵥ x.ofLp)

private def O (a : Matrix (Fin 3) (Fin 3) ℝ) := a * aᵀ = 1 ∧ a.det = 1

private theorem sM {a b} (h : O a) (g : O b) : O (a * b) := ⟨by
 rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc a, g.1, mul_one, h.1], by simp [h.2, g.2]⟩

private theorem sT {a} (h : O a) : O aᵀ := ⟨by simpa using mul_eq_one_comm.2 h.1, by simp [h.2]⟩

private theorem zF (x y : EuclideanSpace ℝ (Fin 3)) : inner ℝ x y = x.ofLp ⬝ᵥ y.ofLp := by
 simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]

private theorem mI {a} (h : O a) x : E aᵀ (E a x) = x ∧ E a (E aᵀ x) = x ∧ ‖E a x‖ = ‖x‖ :=
 have t := mul_eq_one_comm.2 h.1; ⟨by ext; simp [E, mulVec_mulVec, t],
 by ext; simp [E, mulVec_mulVec, h.1], (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by
  simp only [← real_inner_self_eq_norm_sq, zF, E, dotProduct_mulVec, ← mulVec_transpose,
   mulVec_mulVec, t, one_mulVec])⟩

private noncomputable def mL {a} (h : O a) :
 EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) := { toLpLin 2 2 a with
  invFun := E aᵀ, left_inv x := (mI h x).1, right_inv x := (mI h x).2.1,
  norm_map' x := (mI h x).2.2 }

private def mP (i j : Fin 3) :=
 (proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).comp (proj (R := ℝ) (φ := fun _ : Fin 3 => _) i)

private noncomputable def zG (i : Fin 3) := EuclideanSpace.proj (𝕜 := ℝ) i

private theorem zH {α} [NormedAddCommGroup α] [NormedSpace ℝ α] {a b : α → Matrix (Fin 3) (Fin 3) ℝ}
 (f : ContDiff ℝ 3 fun x => of.symm (a x)) (g : ContDiff ℝ 3 fun x => of.symm (b x)) :
 ContDiff ℝ 3 fun x => of.symm (a x * b x) := contDiff_pi.2 fun i => contDiff_pi.2 fun j =>
 .sum fun k (_ : k ∈ univ) => ((mP i k).contDiff.comp f).mul ((mP k j).contDiff.comp g)

private theorem cE : ContDiff ℝ 3 fun p : _ × _ => E (of p.1) p.2 :=
 (continuousLinearEquiv 2 ℝ _).symm.contDiff.comp (contDiff_pi.2 fun i =>
  .sum fun k (_ : k ∈ univ) => ((mP i k).contDiff.comp contDiff_fst).mul
   ((zG k).contDiff.comp contDiff_snd))

private theorem zI : Continuous fun p : _ × _ => zE p.1 p.2 := have := fun i => (zG i).continuous
 (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => by
  fin_cases j <;> dsimp [cross_apply] <;> fun_prop)

private theorem zJ p : D p = inner ℝ (p 3 - p 0) (zE (p 1 - p 0) (p 2 - p 0)) := by
 simp [zF,zE,D,det_fin_three,dotProduct,sum_univ_three,cross_apply]; ring

private theorem zK : Continuous D :=
 have c i : Continuous fun p : Fin 4 → EuclideanSpace ℝ (Fin 3) => p i := continuous_apply i
 funext zJ ▸ ((c 3).sub (c 0)).inner (zI.comp (((c 1).sub (c 0)).prodMk ((c 2).sub (c 0))))

private theorem dM a v p : D (fun i => E a (p i) + v) = a.det * D p := by
 simp [D,det_fin_three,E,mulVec,dotProduct,sum_univ_three]; ring

private theorem zL {u v w x} (a : inner ℝ x u = 0) (b : inner ℝ x v = 0) (c : inner ℝ x w = 0)
 (h : D ![0, u, v, w] ≠ 0) : x = 0 := ofLp_injective 2 (eq_zero_of_mulVec_eq_zero
 (M := of ![u.ofLp, v.ofLp, w.ofLp]) (by simpa [D] using h) (funext fun i => by
  fin_cases i <;> simpa [zF, dotProduct_comm, mulVec] using ‹_›))

private theorem dA {p} (h : D p ≠ 0) : AffineIndependent ℝ p :=
 (affineIndependent_iff_of_fintype ℝ p).2 fun c z s i => by
  have v := congrFun (eq_zero_of_mulVec_eq_zero (v := fun j : Fin 3 => c j.succ) (by rwa
   [det_transpose])
   (funext fun k => by
    rw [univ.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ z (p 0),
     weightedVSubOfPoint_apply] at s; simpa [zG, sum_univ_four, mulVec, dotProduct, sum_univ_three,
     mul_comm] using congrArg (zG k) s))
  have : c 1 = 0 ∧ c 2 = 0 ∧ c 3 = 0 := ⟨v 0, v 1, v 2⟩
  fin_cases i; exacts [by simpa [sum_univ_four, this] using z, this.1, this.2.1, this.2.2]

private theorem zM {α ι} {q : α → EuclideanSpace ℝ (Fin 3)} {k : ι → α}
 (f : AffineIndependent ℝ (q ∘ k)) {s : Set α} (h : ∀ x : s, ∃ i, k i = x.1) :
 AffineIndependent ℝ fun x : s => q x.1 := by
 choose g e using h; exact (funext fun x=>congrArg q (e x).symm)▸f.comp_embedding
  ⟨g,fun _ _ r=>Subtype.ext ((e _).symm.trans ((congrArg k r).trans (e _)))⟩

private theorem iL (g : EuclideanSpace ℝ (Fin 3) ≃ᵢ _) :
 ∃ f : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3), ∀ x, g x = f x + g 0 := by
 let f x:=g x - g 0; let k y:=g.symm (y+g 0); have r y : f (k y)=y:= by simp [f,k]
 have d x y : ‖f x - f y‖=‖x - y‖:= by simp [f,← dist_eq_norm,g.dist_eq]
 have n x : ‖f x‖=‖x‖:= by simpa [f] using d x 0
 have p x y : inner ℝ (f x) (f y)=inner ℝ x y:= by
  have:=congrArg (· ^ 2) (d x y); simp only [norm_sub_sq_real,n] at this; linarith
 have z {u v} (h : ∀ y,inner ℝ u (f y)=inner ℝ v (f y)) : u=v:=sub_eq_zero.1
  (inner_self_eq_zero.1 (by rw [inner_sub_left,← r (u - v),h,sub_self] : inner ℝ _ _=0))
 exact ⟨{
  toFun:=f,invFun:=k,left_inv _:= by simp [f,k],right_inv:=r,norm_map' := n,
  map_add' _ _:=z fun _=> by simp [p,inner_add_left],
  map_smul' _ _:=z fun _=> by simp [p,real_inner_smul_left] },by simp [f]⟩

private theorem nI {n F q} (g : EuclideanSpace ℝ (Fin 3) ≃ᵢ _) (h : @IsEuclideanNonsingular n F q) :
 IsEuclideanNonsingular F (g ∘ q) := have ⟨l, e⟩ := iL g
 let a := (l.toAffineIsometryEquiv.trans (.vaddConst ℝ (g 0))).toAffineEquiv
 (funext e : ⇑g = ⇑a) ▸ ⟨fun _ m => a.affineIndependent_iff.2 (h.1 _ m),
  fun _ m _ k c => a.affineIndependent_iff.2 (h.2 _ m _ k c)⟩

private theorem tS {a b c d} (h : D ![a, b, c, d] ≠ 0) {w x y : ℕ → _}
 (k : Tendsto x atTop (nhds d)) (l : Tendsto y atTop (nhds d)) (j : Tendsto w atTop (nhds c))
 (e : ∀ᶠ n in atTop, dist (x n) a = dist (y n) a ∧ dist (x n) b = dist (y n) b ∧
  dist (x n) (w n) = dist (y n) (w n)) : ∀ᶠ n in atTop, x n = y n :=
 ((((zK.tendsto _).comp (tendsto_pi_nhds.2 fun r => by
  fin_cases r; exacts [tendsto_const_nhds, tendsto_const_nhds, j,
   (by ext; simp; ring : (2 : ℝ)⁻¹ • (d + d) = d) ▸ (k.add l).const_smul _] :
  Tendsto (fun n => ![a, b, w n, (2 : ℝ)⁻¹ • (x n + y n)]) _ _)).eventually_ne h).and e).mono
 fun n ⟨m, f, g, r⟩ => by
  have s {z} (q : dist (x n) z = dist (y n) z) :
   inner ℝ (x n - y n) ((2 : ℝ)⁻¹ • (x n + y n) - z) = 0 := by
   have:=congrArg (· ^ 2) q; simp only [dist_eq_norm,norm_sub_sq_real,inner_sub_left,
    inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_comm (y n)] at this ⊢; linarith
  have p {z} (q : dist (x n) z=dist (y n) z) : inner ℝ (x n - y n) (z - a)=0:= by
   simpa [← inner_sub_right] using sub_eq_zero.2 ((s f).trans (s q).symm)
  exact sub_eq_zero.1 (zL (p g) (p r) (s f) (by simpa [D] using m))

private noncomputable def pF (a b c : EuclideanSpace ℝ (Fin 3)) :=
 ((IsometryEquiv.vaddConst (-a)).trans
  (span ℝ {zE (b - a) (c - a)})ᗮ.reflection.toIsometryEquiv).trans (.vaddConst a)

private theorem pA a b c x : pF a b c x =
 let n := zE (b - a) (c - a); x - (2 * inner ℝ (x - a) n / ‖n‖ ^ 2) • n := by
 ext; simp [pF,vadd_eq_add,← sub_eq_add_neg,reflection_orthogonal_apply,
  reflection_singleton_apply,real_inner_comm (zE _ _)]; ring

private theorem pR {a : Fin 3 → _} (h : zE (a 1 - a 0) (a 2 - a 0) ≠ 0)
 (f : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] _) {t} (g : ∀ j, f (a j) + t = a j) :
 (∀ x, f x + t = x) ∨ f.toLinearEquiv.toLinearMap.det = -1 ∧
 ∀ x, f x + t = pF (a 0) (a 1) (a 2) x := by
 let u:=a 1 - a 0; let v:=a 2 - a 0; let w:=zE u v
 have n : ‖w‖^2≠0:= by simp [w,u,v,h]
 have s j : f (a j - a 0)=a j - a 0:= by
  rw [map_sub,eq_sub_of_add_eq (g j),eq_sub_of_add_eq (g 0)]; abel
 have o : inner ℝ w u=0∧inner ℝ w v=0:= by
  simp [zF,w,zE,dotProduct_comm (crossProduct _ _),dot_self_cross,dot_cross_self]
 let c:=inner ℝ (f w) w/‖w‖^2
 have p {y} (e : f y=y) (d : inner ℝ w y=0) : inner ℝ (f w - c•w) y=0:= by
  rw [inner_sub_left,real_inner_smul_left,← e,f.inner_map_map,e,d]; ring
 have l : f w=c•w:=sub_eq_zero.1 (zL (p (s 1) o.1) (p (s 2) o.2)
  (by simp [c,inner_sub_left,real_inner_smul_left,div_mul_cancel₀ _ n] : inner ℝ _ w=0)
  (by simpa [zJ,w,u,v] using h))
 have e (k : _ ≃ₗᵢ[ℝ] _) (i : k u=u) (j : k v=v) (d : f w=k w) (z : c≠0) :
  (∀ x,f x=k x) ∧ ∀ x,f x+t=k (x - a 0)+a 0 :=
  have m x : f x=k x :=
   have q {y} (r : f y=k y) : inner ℝ (f x - k x) (k y)=0:= by
    rw [inner_sub_left,← r,f.inner_map_map,r,k.inner_map_map,sub_self]
   sub_eq_zero.1 (zL (i▸q ((s 1).trans i.symm)) (j▸q ((s 2).trans j.symm)) (q d)
    (by simpa [zJ,i,j,← d,l,real_inner_smul_left,w,u,v,z] using h))
  ⟨m,fun x=> by rw [eq_sub_of_add_eq' (g 0),add_sub_left_comm,← map_sub,m,add_comm]⟩
 rcases sq_eq_one_iff.1 (mul_right_cancel₀ n (by rw [one_mul,← sq_abs,← Real.norm_eq_abs,
  ← mul_pow,← norm_smul,← l,f.norm_map] : c^2*_=_)) with b | b
 · exact .inl fun x=> by simpa using (e (.refl ℝ _) rfl rfl (by simp [l,b]) (by simp [b])).2 x
 let k:=(span ℝ {w})ᗮ.reflection; have r {y} d : k y=y :=
  reflection_mem_subspace_eq_self (mem_orthogonal_singleton_iff_inner_right.2 d)
 obtain ⟨z,m⟩:=e k (r o.1) (r o.2)
  (by simp [l,b,k,reflection_orthogonalComplement_singleton_eq_neg]) (by simp [b])
 exact .inr ⟨by simpa [show f.toLinearEquiv=k.toLinearEquiv from LinearEquiv.ext z,k] using
  (by rw [orthogonal_orthogonal,finrank_span_singleton h]; norm_num :
   (-1 : ℝ)^Module.finrank ℝ (span ℝ {w})ᗮᗮ = -1),
  fun x=>(m x).trans (by simp [pF,k,w,vadd_eq_add]; abel)⟩

private theorem tP {n F p} {q : ℕ → @EuclideanRealizations n F p} {z}
 (h : Tendsto q atTop (nhds z)) (v) : Tendsto (fun m => (q m).1 v) atTop (nhds (z.1 v)) :=
 tendsto_pi_nhds.1 ((continuous_subtype_val.tendsto z).comp h) v

private theorem gS {n F p} {z : @EuclideanRealizations n F p}
 {i : Fin 3 → Fin n} (h : zE (z.1 (i 1) - z.1 (i 0)) (z.1 (i 2) - z.1 (i 0)) ≠ 0) {q : ℕ → _}
 (t : Tendsto q atTop (nhds z)) (d : ∀ m a, dist ((q m).1 (i a)) ((q m).1 (i (a + 1))) =
  dist (z.1 (i a)) (z.1 (i (a + 1)))) : ∃ g : ℕ → _, Tendsto g atTop (nhds z) ∧ ∀ m,
  (∀ a, (g m).1 (i a) = z.1 (i a)) ∧ (euclideanProperSetoid F p).r (q m) (g m) := by
 let r (u v : _) : Matrix _ (Fin 3) ℝ:=(of ![u.ofLp,v.ofLp,(zE u v).ofLp])ᵀ
 have e u v : ‖zE u v‖^2=(r u v).det∧(r u v).det=‖u‖^2*‖v‖^2 - inner ℝ u v^2 :=
  by constructor <;> (simp [r,norm_sq_eq_of_L2,zF,zE,det_fin_three,cross_apply,
      dotProduct,sum_univ_three]; ring)
 let u m:=(q m).1 (i 1) - (q m).1 (i 0); let v m:=(q m).1 (i 2) - (q m).1 (i 0)
 let a:=z.1 (i 1) - z.1 (i 0); let b:=z.1 (i 2) - z.1 (i 0)
 let s m:=r a b*(r (u m) (v m))⁻¹
 have o : IsUnit (r a b).det:=Ne.isUnit (by simp [← (e a b).1,a,b,h])
 have f m : O (s m)∧E (s m) (u m)=a∧E (s m) (v m)=b:= by
  have j : ‖u m‖=‖a‖:= by
   have:=d m 0; rwa [dist_comm,dist_comm (z.1 _),dist_eq_norm,dist_eq_norm] at this
  have k : ‖v m‖=‖b‖:= by simpa [v,b,dist_eq_norm] using d m 2
  have w:=congrArg (· ^ 2) (show ‖u m - v m‖=‖a - b‖ by
   simpa [u,v,a,b,dist_eq_norm] using d m 1)
  rw [norm_sub_sq_real (u m),norm_sub_sq_real a,j,k] at w
  have p : inner ℝ (u m) (v m)=inner ℝ a b:= by linarith
  have c : (r (u m) (v m)).det=(r a b).det:= by rw [(e _ _).2,(e _ _).2,j,k,p]
  have g : (r (u m) (v m))ᵀ * r (u m) (v m)=(r a b)ᵀ * r a b:= by
   have l x y d w : ((r x y)ᵀ * r x y) d w=inner ℝ (![x,y,zE x y] d) (![x,y,zE x y] w):= by
    fin_cases d <;> fin_cases w <;> simp [r,mul_apply,← sq,norm_sq_eq_of_L2,zF,dotProduct]
   have q {x y} : inner ℝ x (zE x y)=0∧inner ℝ y (zE x y)=0:= by
    simp [zF,zE,dot_self_cross,dot_cross_self]
   ext d w; fin_cases d <;> fin_cases w <;> (rw [l,l]; dsimp; first
    | simp only [real_inner_self_eq_norm_sq,(e _ _).1,c,j,k,p,q]
    | (rw [real_inner_comm,eq_comm,real_inner_comm]; simp only [p,q]))
  have y:=c▸o; have x:=congr_fun₂ (show s m*r (u m) (v m)=r a b by
   rw [Matrix.mul_assoc,nonsing_inv_mul _ y,mul_one])
  exact ⟨⟨mul_eq_one_comm.2 (by
    simp only [s,transpose_mul,transpose_nonsing_inv,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc _ (r a b),← g,← Matrix.mul_assoc,← Matrix.mul_assoc,
     nonsing_inv_mul _ (by simpa using y),one_mul,mul_nonsing_inv _ y]),
    by rw [det_mul,← c,mul_comm]; exact det_nonsing_inv_mul_det _ y⟩,
   by ext d; simpa [r,E,mul_apply,mulVec,dotProduct] using x d 0,
   by ext d; simpa [r,E,mul_apply,mulVec,dotProduct] using x d 1⟩
 have l:=tP t; have j:=(l (i 1)).sub (l (i 0)); have k:=(l (i 2)).sub (l (i 0))
 have c : Tendsto (fun m=>r (u m) (v m)) atTop (nhds (r a b)):=tendsto_pi_nhds.2 fun x =>
  have g {w} := (zG x).continuous.tendsto w; tendsto_pi_nhds.2 fun d=> by
   fin_cases d; exacts [g.comp j,g.comp k,g.comp ((zI.tendsto _).comp (j.prodMk_nhds k))]
 have w (x : Matrix (Fin 3) (Fin 3) ℝ) : x.det⁻¹ • x.adjugate=x⁻¹ := by
  simp [Matrix.inv_def,Ring.inverse_eq_inv']
 have g : Tendsto s atTop (nhds 1):=mul_nonsing_inv _ o▸((continuous_const.matrix_mul
  continuous_id).tendsto _).comp (w _▸((((continuous_id.matrix_det.tendsto _).comp c).inv₀
  o.ne_zero).smul ((continuous_id.matrix_adjugate.tendsto _).comp c)).congr fun _=>w _)
 let y m x:=E (s m) ((q m).1 x - (q m).1 (i 0))+z.1 (i 0)
 exact ⟨fun m=>⟨y m,fun _ e x c w d=> by
   rw [dist_eq_norm,show y m x - y m w=E (s m) ((q m).1 x - (q m).1 w) by
    ext; simp [y,E,mulVec_sub],(mI (f m).1 _).2.2,← dist_eq_norm]; exact (q m).2 _ e x c w d⟩,
  tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun x =>
   (by simp [E] : E 1 (z.1 x - z.1 (i 0))+z.1 (i 0)=z.1 x) ▸
   ((cE.continuous.tendsto _).comp (g.prodMk_nhds ((l x).sub (l (i 0))))).add_const _),
  fun m=>⟨fun x=> by
    fin_cases x; exacts [by simp [y,E],
    by dsimp [y]; rw [(f m).2.1]; simp [a],by dsimp [y]; rw [(f m).2.2]; simp [b]],
   mL (f m).1,z.1 (i 0) - E (s m) ((q m).1 (i 0)),(det_toLpLin 2 _).trans (f m).1.2,
   fun x=> by change E _ _+_=_; ext; simp [y,E,mulVec_sub]; ring⟩⟩

private def zN {n α} [TopologicalSpace α] F p o (f : α → @EuclideanRealizations n F p) :=
 Continuous f ∧ (f o).1 = p ∧
 (∀ z, IsEuclideanNonsingular F (f z).1) ∧ (∀ g : _ ≃ᵢ _, ∀ a b, (∀ v, g ((f a).1 v) = (f b).1 v) →
  a = b) ∧ ∀ z (q : ℕ → _), Tendsto q atTop (nhds (f z)) →
  ∀ᶠ m in atTop, ∃ w, (euclideanProperSetoid F p).r (q m) (f w)

private theorem cH {n α} [TopologicalSpace α] [FirstCountableTopology α] [CompactSpace α]
 (b : Bool) {F : Finset (Finset (Fin n))} {p} (C : 0 < n) {f : α → EuclideanRealizations F p}
 (B : Continuous f) {k : Set α} (J : IsClosed k) :
 IsClosed {x : EuclideanRealizations F p | ∃ z ∈ k, ∃ (l : _ ≃ₗᵢ[ℝ] _) (t : _),
  (b → l.toLinearEquiv.toLinearMap.det = 1) ∧ ∀ v, l (x.1 v) + t = (f z).1 v} :=
 isSeqClosed_iff_isClosed.1 fun _ x m l => by
  choose _ h using m; choose i _ d e using fun m => (h m).2
  obtain ⟨w, _, a, j, c⟩ := (isCompact_closedBall (0 : _ →L[ℝ] _) 1).tendsto_subseq fun m =>
   mem_closedBall_zero_iff.2 (i m).toLinearIsometry.norm_toContinuousLinearMap_le
  have t u : ‖w u‖ = ‖u‖ := tendsto_nhds_unique ((((apply ℝ _ u).continuous.tendsto w).comp
   c).norm.congr fun m => (i (a m)).norm_map u) tendsto_const_nhds
  have v : Injective w.toLinearMap := fun u z (k : w u = w z) =>
   sub_eq_zero.1 (norm_eq_zero.1 ((t (u - z)).symm.trans (by simp [map_sub, k])))
  obtain ⟨z, M, K, L, N⟩ := J.isCompact.tendsto_subseq fun m => (h (a m)).1
  have O := c.comp L.tendsto_atTop; let u : Fin n := ⟨0, C⟩; have p := tP ((B.tendsto z).comp N)
  have q9 q := ((continuous_fst.clm_apply continuous_snd).tendsto (w, x.1 q)).comp
   (O.prodMk_nhds (tP (l.comp (j.comp L).tendsto_atTop) q))
  exact ⟨z, M, { LinearEquiv.ofBijective _ ⟨v, injective_iff_surjective.1 v⟩ with norm_map' := t },
   (f z).1 u - w (x.1 u), fun o => tendsto_nhds_unique (((continuous_det.tendsto w).comp O).congr
    fun _ => d _ o) tendsto_const_nhds, fun q => tendsto_nhds_unique ((q9 q).add (((p u).sub
    (q9 u)).congr fun m => by simpa [Function.comp_apply] using (eq_sub_of_add_eq'
     (e (a (K m)) u)).symm)) ((p q).congr fun _ => (e _ q).symm)⟩

private theorem cp {n α} [TopologicalSpace α] [FirstCountableTopology α] [CompactSpace α]
 [PreconnectedSpace α] (b : Bool) {F p o}
 {f : α → @EuclideanRealizations n F p} (C : 0 < n) (qh : zN F p o f) (s : Setoid _)
 (z : s = if b then euclideanProperSetoid F p else euclideanIsomSetoid F p) :
 let c := connectedComponent (Quotient.mk s ⟨p, fun _ _ _ _ _ _ => rfl⟩)
 Nonempty (c ≃ₜ α) ∧ ∀ x ∈ c, ∀ q, Quotient.mk s q = x → IsEuclideanNonsingular F q.1 := by
 intro c; obtain ⟨B,D,E,G,I⟩:=qh
 let u:=interior {q | ∃ w,(euclideanProperSetoid F p).r q (f w)}
 let g (l : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) t :
  EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3) :=
  l.toIsometryEquiv.trans (.vaddConst t)
 have r {x y} : s.r x y ↔ ∃ (l : _ ≃ₗᵢ[ℝ] _) (t : _),
  (b → l.toLinearEquiv.toLinearMap.det=1) ∧ ∀ v,l (x.1 v)+t=y.1 v:= by
  subst z; cases b; exacts [⟨fun ⟨k,h⟩=>let ⟨l,e⟩:=iL k; ⟨l,k 0,nofun,fun v=>e _▸h v⟩,
   fun ⟨l,t,_,h⟩=>⟨g l t,fun v=> by simpa [g,add_comm] using h v⟩⟩,
   ⟨fun ⟨l,t,d,h⟩=>⟨l,t,fun _=>d,h⟩,fun ⟨l,t,d,h⟩=>⟨l,t,d rfl,h⟩⟩]
 obtain ⟨q,e⟩:=zf s u ⟨p,fun _ _ _ _ _ _=>rfl⟩ o f
  isOpen_interior B (Subtype.ext D) (fun w=>mem_interior_iff_mem_nhds.2 (by_contra fun h =>
   let ⟨x,l,k⟩:=ClusterPt.exists_seq_tendsto (frequently_iff_neBot.1 (not_eventually.1 h))
   let ⟨_,a,d⟩:=((I w x l).and (tendsto_principal.1 k)).exists; d a))
  (fun _ _ k=>let ⟨l,t,_,h⟩:=r.1 (@Quotient.exact _ s _ _ k)
   G (g l t) _ _ fun v=> by simpa [g,add_comm] using h v)
  (fun _ m=>let ⟨w,l,t,d,h⟩:=interior_subset m; ⟨w,r.2 ⟨l,t,fun _=>d,h⟩⟩)
  (fun a d k m=> by
   obtain ⟨l,t,j,h⟩:=r.1 k; let y (x : EuclideanRealizations F p) :
    EuclideanRealizations F p:=⟨fun v=>l.symm (x.1 v - t),fun _ i _ v _ w=> by
     simpa [dist_eq_norm,← map_sub] using x.2 _ i _ v _ w⟩
   have q9 : y d=a:=Subtype.ext (funext fun v=> by simp [y,← h v])
   exact ⟨y ⁻¹' u,isOpen_interior.preimage (Continuous.subtype_mk (continuous_pi fun i =>
    l.symm.continuous.comp (((continuous_apply i).comp continuous_subtype_val).sub
     continuous_const)) _),show y d∈u from q9.symm▸m,
    fun x w=>⟨y x,w,@Setoid.symm _ s _ _ (r.2 ⟨l,t,j,fun _=> by simp [y]⟩)⟩⟩)
  (fun _ J=> by convert cH b C B J using 1; ext; simp only [r])
 refine ⟨e,fun _ m x w => ?_⟩; obtain ⟨y,d⟩:=q.subset m
 obtain ⟨l,t,_,h⟩:=r.1 (@Quotient.exact _ s _ _ (d.trans w.symm))
 have q9 : x.1=g l t∘(f y).1:=funext fun v=> by simpa [g,add_comm] using (h v).symm
 exact q9▸nI (g l t) (E y)

private theorem zO {ι} [Fintype ι] {f : ι → ℝ → ℝ} {g : ι → ℝ} {x}
 (h : ∀ i, HasDerivAt (f i) (g i) x) : HasDerivAt (fun s => ∑ i, f i s) (∑ i, g i) x :=
 .fun_sum fun i _ => h i

private theorem zP {f : ℝ → ℝ} (h : ContDiff ℝ 3 f) :
 (∀ t, HasDerivAt f (deriv f t) t) ∧ HasDerivAt (deriv f) (deriv (deriv f) 0) 0 :=
 ⟨fun t => (h.differentiable (by norm_num) t).hasDerivAt, (((apply ℝ ℝ (1 : ℝ)).contDiff.comp
   (h.fderiv_right (m := 2) (by norm_num))).differentiable (by norm_num) 0).hasDerivAt⟩

private theorem fD {α β} [NormedAddCommGroup α] [NormedSpace ℝ α] [NormedAddCommGroup β]
 [NormedSpace ℝ β] {f : α → β} {x} (h : DifferentiableAt ℝ f x) (v) :
 fderiv ℝ f x v = deriv (fun t : ℝ => f (x + t • v)) 0 :=
 (((by simpa using h.hasFDerivAt : HasFDerivAt f _ (x + (0 : ℝ) • v)).comp_hasDerivAt 0
  (((hasDerivAt_id' 0).smul_const v).const_add x)).congr_deriv (by simp)).deriv.symm

private def sk (w : Fin 3 → ℝ) := of ![![0, -w 2, w 1], ![w 2, 0, -w 0], ![-w 1, w 0, 0]]

private noncomputable def C (w : Fin 3 → ℝ) := of fun i j =>
 2 * (w i * w j + sk w i j + if i = j then 1 else 0) / (1 + ∑ k, w k ^ 2) - if i = j then 1 else 0

private theorem zQ w : O (C w) ∧ ∀ x y, y - x = zE (toLp 2 w) (x + y) → E (C w) x = y := by
 set d : ℝ := 1 + ∑ k, w k ^ 2
 have hd : d ≠ 0 := (add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => sq_nonneg _)).ne'
 have hd1 : (1 - sk w).det ≠ 0 := by
  simp [sk, det_fin_three]; nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
 let N : Matrix (Fin 3) (Fin 3) ℝ := of fun i j =>
  2 * (w i * w j + sk w i j + if i = j then 1 else 0) - (if i = j then 1 else 0) * d
 have hc : C w = d⁻¹ • N := ext fun i j => by
  change _ / d - _ = d⁻¹ * N i j; dsimp only [N, of_apply]; field_simp
 have m : (1 - sk w) * C w = 1 + sk w := by
  rw [hc, Matrix.mul_smul, inv_smul_eq_iff₀ hd]
  ext i j; fin_cases i <;> fin_cases j <;> (simp [mul_apply, sum_univ_three, N, sk, d]; ring)
 have o : C w * (C w)ᵀ = 1 := by
  have m2 : (1 - sk w) * (C w * (C w)ᵀ) = 1 - sk w := by
   rw [← Matrix.mul_assoc, m, hc, transpose_smul, Matrix.mul_smul, inv_smul_eq_iff₀ hd]
   ext i j; fin_cases i <;> fin_cases j <;> (simp [mul_apply, sum_univ_three, N, sk, d]; ring)
  have mz : (1 - sk w) * (C w * (C w)ᵀ - 1) = 0 := by
   rw [Matrix.mul_sub, m2, Matrix.mul_one, sub_self]
  exact sub_eq_zero.1 (ext fun i j => congrFun (eq_zero_of_mulVec_eq_zero hd1
   (funext fun k => congr_fun₂ mz k j : (1 - sk w) *ᵥ (fun l => (C w * (C w)ᵀ - 1) l j) = 0)) i)
 exact ⟨⟨o, mul_left_cancel₀ hd1 (by rw [← det_mul, m, mul_one]; simp [sk, det_fin_three]; ring)⟩,
  fun x y e=>ofLp_injective 2 (sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero (M:=1 - sk w)
   (by simp [sk,det_fin_three]; nlinarith [sq_nonneg (w 0),sq_nonneg (w 1),sq_nonneg (w 2)]) (by
    dsimp [E]; rw [mulVec_sub,mulVec_mulVec,m]; ext i; have q:=congrArg (zG i) e
    fin_cases i <;>
     (simp [zG,sk,zE,cross_apply,mulVec,dotProduct,sum_univ_three] at q ⊢; linarith))))⟩

private noncomputable def zS (t : ℝ) : Fin 3 → ℝ := let d := 5 * (5 + 33 * t ^ 2)
 ![4 * t * (1 - 36 * t ^ 2) / d, 2 * t * (21 * t ^ 2 - 11) / d, -80 * t ^ 2 / d]

private noncomputable def zT (t : ℝ) := ((1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2))

private noncomputable def zU (t : ℝ) : Fin 6 → EuclideanSpace ℝ (Fin 3)
 | 0 => 0 | 1 => zD 3 0 0 | 2 => zD 0 4 0
 | 3 => zD (-32/15 * (zT t).1) (4 - 8/5 * (zT t).1) (8/3 * (zT t).2)
 | 4 => zD (-5/3 * (zT (2 * t)).1) 4 (5/3 * (zT (2 * t)).2)
 | 5 => zD (96/7) (40/7 * (zT (3 * t)).1) (40/7 * (zT (3 * t)).2)

private noncomputable def S :=
 of ![![(-166/275 : ℝ), 63/275, -42/55], ![-63/275, -266/275, -6/55], ![-42/55, 6/55, 7/11]]

private theorem zV : O S := ⟨by ext i j; fin_cases i <;> fin_cases j <;>
 norm_num [S, mul_apply, sum_univ_three, cons_val_two],
 by norm_num [S, det_fin_three, cons_val_two]⟩

private noncomputable def zW := zD 0 (-8604/3025) (804/605)

private noncomputable def F (s : ℝ) := 1/3 + 65/66 * s

private noncomputable def B k := E S (zU (1/3) k) - zW

private noncomputable def G s := S * C (zS (F s)) * (S * C (zS (1/3)))ᵀ

private noncomputable def zX s := E S (zU (F s) 3) - zW - E (G s) (B 3)

private noncomputable def zY s (k : Fin 6) := if k.1 < 3 then B k else E (G s) (B k) + zX s

private def J := of ![![(0 : ℝ), 0, 0], ![0, 0, -1], ![0, 1, 0]]

private theorem zZ k : B k = match k with
 | 0 => zD 0 (8604/3025) (-804/605) | 1 => zD (-498/275) (261/121) (-438/121)
 | 2 => zD (252/275) (-124/121) (-108/121) | 3 => zD (356/825) (52/121) (156/121)
 | 4 => zD (106/825) (-1645/1573) (906/1573) | 5 => zD (-24336/1925) (-780/847) (-988/121) := by
 fin_cases k <;> ext i <;> fin_cases i <;>
  norm_num [B,S,zW,zU,zT,E,zD,mulVec,dotProduct,sum_univ_three,cons_val_two]

private theorem q5 x (k : Fin 6) (h : 3 ≤ k.1) :
 E (C (zS x)) (zU 0 k - zU 0 3) = zU x k - zU x 3 := (zQ _).2 _ _ (by
 fin_cases k <;> (dsimp at h; first | omega | (ext; simp [zE, cross_apply]; done) |
  (ext i; fin_cases i <;>
   (dsimp [zS, zU, zT, zE, cross_apply, zD]; field_simp; first | rfl | ring))))

private theorem q6 s {k : Fin 6} (h : 3 ≤ k.1) :
 E (G s) (B k - B 3) = E S (zU (F s) k - zU (F s) 3) := by
 have u x : E (S*C (zS x)) (zU 0 k - zU 0 3)=E S (zU x k - zU x 3):= by
  rw [← q5 x k h]; ext; simp [E,mulVec_mulVec]
 rw [show B k - B 3=E S (zU (1/3) k - zU (1/3) 3) by ext; simp [B,E,mulVec_sub],← u,← u]; ext
 simp only [G,E,ofLp_toLp,mulVec_mulVec]
 rw [Matrix.mul_assoc (_*_),mul_eq_one_comm.2 (sM zV (zQ _).1).1,mul_one]

private theorem q7 : ContDiff ℝ 3 (fun s => of.symm (G s)) ∧ ContDiff ℝ 3 zX ∧ G 0 = 1 ∧ zX 0 = 0 ∧
 (∀ s, O (G s)) ∧ (∀ i j, HasDerivAt (fun s => G s i j) (2 * J i j) 0) ∧
 ∀ i, HasDerivAt (fun s => (zX s).ofLp i) ((zD (-468/121) 0 0).ofLp i) 0 := by
 have t : F 0=1/3:= by norm_num [F]
 have o s : O (G s):=sM (sM zV (zQ _).1) (sT (sM zV (zQ _).1))
 have z : G 0=1:= by simpa [G,t] using (sM zV (zQ (zS (1/3))).1).1
 have w i : ContDiff ℝ 3 fun s=>zS (F s) i:= by
  fin_cases i <;> (dsimp [zS,F]; fun_prop (disch:=intro _; positivity))
 have r : ContDiff ℝ 3 fun s=>of.symm (G s):=zH (zH contDiff_const (contDiff_pi.2 fun i =>
  contDiff_pi.2 fun j=>((contDiff_const.mul ((((w i).mul (w j)).add (by
   fin_cases i <;> fin_cases j <;> simp only [sk,of_apply,isValue,zero_eta,mk_one,reduceFinMk,
    cons_val_zero,cons_val_one,cons_val_two,tail_cons,head_cons] <;>
    first | exact contDiff_const | exact w _ | exact (w _).neg)).add contDiff_const)).div
   (contDiff_const.add (.sum fun l _=>(w l).pow 2)) fun _=> by positivity).sub contDiff_const))
  contDiff_const
 have d i j : HasDerivAt (fun s=>G s i j) (deriv (fun s=>G s i j) 0) 0 :=
  (zP ((mP i j).contDiff.comp r)).1 0
 have k i j : deriv (fun s=>G s i j) 0+deriv (fun s=>G s j i) 0=0:= by
  simpa [z,one_apply,sum_add_distrib] using (zO fun l=>(d i l).fun_mul (d j l)).unique
   ((funext fun s=> by simpa [mul_apply] using (congr_fun₂ (o s).1 i j).symm) ▸
    hasDerivAt_const (0 : ℝ) ((1 : Matrix _ _ ℝ) i j))
 have c (a b : ℝ) : let v:=b*(65/33*a)/(1+(a/3)^2)^2
  HasDerivAt (fun s=>b*(zT (a*F s)).1) (-2/3*a*v) 0 ∧
  HasDerivAt (fun s=>b*(zT (a*F s)).2) ((1 - (a/3)^2)*v) 0:= by
  have p : HasDerivAt (a*F ·) _ 0:=(((hasDerivAt_id' 0).const_mul _).const_add _).const_mul a
  have q:=p.pow 2; have n : 1+(a*F 0)^2≠0:= by positivity
  exact ⟨(((q.const_sub 1).div (q.const_add 1) n).const_mul b).congr_deriv (by dsimp [F]; ring),
   (((p.const_mul 2).div (q.const_add 1) n).const_mul b).congr_deriv (by dsimp [F]; ring)⟩
 let y : Fin 3 → Fin 3 → ℝ :=
  ![![624/275,468/275,208/55],![600/143,0,250/143],![0,-1300/77,0]]
 have u (a i : Fin 3) : HasDerivAt (fun s=>(zU (F s) ⟨a.1+3,by omega⟩).ofLp i) (y a i) 0:= by
  have m:=c 1; simp only [one_mul] at m
  have q {f : ℝ → ℝ} {r s} (h : HasDerivAt f r 0) (e : r=s:= by norm_num [y]):=h.congr_deriv e
  fin_cases a <;> fin_cases i; exacts [q (m _).1,q ((m _).1.const_sub 4),q (m _).2,q (c 2 _).1,
   q (hasDerivAt_const 0 4),q (c 2 _).2,q (hasDerivAt_const 0 _),q (c 3 _).1,q (c 3 _).2]
 have l (a : Fin 2) i : ∑ j,deriv (fun s=>G s i j) 0*(B ⟨a.1+4,by omega⟩ - B 3).ofLp j =
  ∑ j,S i j*(y a.succ j - y 0 j):=(zO fun j=>(d i j).mul_const _).unique
  ((funext fun s=>congrArg (zG i) (q6 s (k:=⟨a.1+4,by omega⟩) (by dsimp; omega))) ▸
   zO fun j=>((u a.succ j).fun_sub (u 0 j)).const_mul (S i j))
 have x:=l 0 0; have q9:=l 1 0; have C:=l 0 1
 simp only [zZ,S,y,zD,of_apply,sum_univ_three,Fin.succ,cons_val_zero,cons_val_one,
  cons_val_two,tail_cons,head_cons,isValue] at x q9 C
 norm_num [cons_val_two] at x q9 C
 have g i j : HasDerivAt (fun s=>G s i j) (2*J i j) 0:=(d i j).congr_deriv (by
  have:=k i j; have:=k 0 0; have:=k 1 1; have:=k 0 1
  fin_cases i <;> fin_cases j <;> (dsimp at *; norm_num [J,cons_val_two]; linarith))
 exact ⟨r,((cE.comp (contDiff_const.prodMk
  ((continuousLinearEquiv 2 ℝ fun _ : Fin 3=>ℝ).symm.contDiff.comp
  (contDiff_pi.2 fun i=> by fin_cases i <;> dsimp [zU,zT,F,zD] <;>
   fun_prop (disch:=intro _; positivity))))).sub contDiff_const).sub
  (cE.comp (r.prodMk contDiff_const)),z,by simp [zX,z,t,B,E],o,g,fun i =>
  (((zO fun j=>(u 0 j).const_mul (S i j)).sub_const _).sub
   (zO fun j=>(g i j).mul_const ((B 3).ofLp j))).congr_deriv (by
    rw [zZ 3]; dsimp; fin_cases i <;>
     norm_num [S,y,J,zD,ofLp_toLp,sum_univ_three,cons_val_two])⟩

private theorem q8 : let p (a b : Fin 6) := a.1 ≠ b.1 ∧ a.1 + 3 ≠ b.1 ∧ b.1 + 3 ≠ a.1
 (∀ s a b, p a b → dist (zY s a) (zY s b) = dist (B a) (B b)) ∧ (∀ a b, zY a 5 = zY b 5 → a = b) ∧
 ∀ o > -1/3, ∀ q : ℕ → _, Tendsto q atTop (nhds (zY o)) → (∀ᶠ n in atTop,
  (∀ k : Fin 6, k.1 < 3 → q n k = B k) ∧ ∀ a b, p a b → dist (q n a) (q n b) = dist (B a) (B b)) →
 ∃ s, Tendsto s atTop (nhds o) ∧ ∀ᶠ n in atTop, q n = zY (s n) := by
 intro p; obtain ⟨c,t,z,w,_⟩:=q7; let y x:=E Sᵀ (x+zW)
 have e s k : zY s k=E S (zU (F s) k) - zW:= by
  by_cases h : k.1<3
  · rw [zY,if_pos h]; fin_cases k <;> (dsimp at h; first | omega | simp [B,zU])
  ext i; have:=congrArg (zG i) (q6 s (k:=k) (by omega))
  simp [zG,zY,h,zX,E,mulVec_sub] at this ⊢; linarith
 have q9 k : zY 0 k=B k:= by by_cases h : k.1<3 <;> simp [zY,h,z,w,E]
 have a s k : y (zY s k)=zU (F s) k:= by simp only [y,e,sub_add_cancel,(mI zV _).1]
 have d u v : dist (y u) (y v)=dist u v:= by
  simpa [y,dist_eq_norm,E,mulVec_add,mulVec_sub] using (mI (sT zV) (u - v)).2.2
 have g x i j (h : p i j) : dist (zY x i) (zY x j)=dist (zU 0 i) (zU 0 j):= by
  rw [← d,a,a]; by_cases l : 3 ≤ i.1∧3 ≤ j.1
  · rw [dist_eq_norm,← sub_sub_sub_cancel_right _ _ (zU (F x) 3),← q5 _ i l.1,← q5 _ j l.2,
     show ∀ u v,E _ u - E _ v=E (C (zS (F x))) (u - v) by intros; ext; simp [E,mulVec_sub],
     (mI (zQ _).1 _).2.2,sub_sub_sub_cancel_right,dist_eq_norm]
  have ts u : (zT u).1 ^ 2 + (zT u).2 ^ 2 = 1 := by dsimp [zT]; field_simp; ring
  have tz : zT 0 = (1, 0) := by norm_num [zT]
  have gs x (i : Fin 3) (j : Fin 6) (h : p ⟨i.1, by omega⟩ j) :
    dist (zU (F x) ⟨i.1, by omega⟩) (zU (F x) j) = dist (zU 0 ⟨i.1, by omega⟩) (zU 0 j) := by
   rw [← sq_eq_sq₀ dist_nonneg dist_nonneg]
   have t1 := ts (F x); have t2 := ts (2 * F x); have t3 := ts (3 * F x)
   fin_cases i <;> fin_cases j <;> (dsimp [p] at h; first | omega | rfl |
    (simp only [dist_eq_norm,norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs,sum_univ_three]
     dsimp [zU,zD]; simp only [mul_zero,tz,sub_sq,mul_pow]; linarith))
  rcases lt_or_ge i.1 3 with hi | hi
  · exact gs x ⟨i.1, hi⟩ j h
  · have hj : j.1 < 3 := by omega
    rw [dist_comm, dist_comm (zU 0 i)]
    exact gs x ⟨j.1, hj⟩ i ⟨h.1.symm, h.2.2, h.2.1⟩
 have b s i j (h : p i j) : dist (zY s i) (zY s j)=dist (B i) (B j):= by
  rw [← q9,← q9,g s _ _ h,g 0 _ _ h]
 let i x:=22/65*((y x).ofLp 2/((y x).ofLp 1+40/7) - 1)
 have v s : i (zY s 5)=s:= by simp [i,a,zU,zT,F,zD]; field_simp; ring
 refine ⟨b,fun j k h=> by rw [← v j,h,v k],fun o w q M G => ?_⟩
 have O : 0<F o:= by dsimp [F]; linarith
 have n : (y (zY o 5)).ofLp 1+40/7≠0:= by rw [a]; dsimp [zU,zT,zD]; field_simp; linarith
 have : Continuous y:=cE.continuous.comp (continuous_const.prodMk (by fun_prop))
 have f:=tendsto_pi_nhds.1 M; let s k:=i (q k 5); have qh : Tendsto s atTop (nhds o) :=
  v o▸(by dsimp [i]; fun_prop (disch:=exact n) : ContinuousAt i _).tendsto.comp (f 5)
 have I : ∀ᶠ k in atTop,q k 5=zY (s k) 5:=(G.and ((((by fun_prop : Continuous fun x =>
  (y x).ofLp 1+40/7).tendsto _).comp (f 5)).eventually_ne n)).mono fun k ⟨⟨l,h⟩,L⟩=> by
   let u:=y (q k 5); let m:=u.ofLp 2/(u.ofLp 1+40/7)
   have x (j : Fin 6) (r : j.1<2) : ‖u - zU 0 j‖^2=‖zU 0 5 - zU 0 j‖^2:=congrArg (· ^ 2) (by
    have o : p 5 j:= by dsimp [p]; omega
    rw [← dist_eq_norm,← dist_eq_norm,← g 0 5 j o,q9,q9,← h 5 j o,l j (by omega),← d (q k 5),
     ← show zU 0 j=y (B j) by fin_cases j <;> (dsimp at r; first | omega | simp [← q9,a,zU])])
   have j:=x 0 (by simp); have r:=x 1 (by simp)
   norm_num [zU,zT,zD,norm_sq_eq_of_L2,sum_univ_three,ofLp_toLp,cons_val_two] at j r
   have J : u.ofLp 0=96/7:= by linarith
   have K : u.ofLp 2=m*(u.ofLp 1+40/7):=(div_mul_cancel₀ _ L).symm; rw [J,K] at j
   have : u.ofLp 1*(1+m^2)=40/7*(1 - m^2):=mul_left_cancel₀ L
    (by nlinarith : (u.ofLp 1+40/7)*_=(u.ofLp 1+40/7)*_)
   suffices u=y (zY (s k) 5) by simpa [u,y,(mI zV _).2.1] using congrArg (E S · - zW) this
   rw [a,show F (s k)=m/3 by dsimp [F,s,i,m,u]; ring]; ext v; fin_cases v
   exacts [J,by dsimp [zU,zT,zD]; rw [← mul_div_assoc,eq_div_iff (by positivity)]; linarith,
    by dsimp [zU,zT,zD]; rw [← mul_div_assoc,eq_div_iff (by positivity),K]
       linear_combination m*this]
 have k (m : Bool) : ∀ᶠ k in atTop,q k (if m then 3 else 4)=zY (s k) (if m then 3 else 4):= by
  let j : Fin 6:=if m then 1 else 0; let l : Fin 6:=if m then 3 else 4; refine tS (by
    rw [show ![B j,B 2,zY o 5,zY o l]=fun p=>E S (zU (F o) (![j,2,5,l] p)) + -zW by
     ext p; cases m <;> fin_cases p <;> simp [j,l,B,e,zU,sub_eq_add_neg],dM,zV.2,one_mul]
    cases m <;> (
     intro x; dsimp [j,l,D,zU,zT,zD] at x; rw [det_fin_three] at x
     simp only [of_apply,Pi.sub_apply,Pi.zero_apply,
      cons_val_zero,cons_val_one,cons_val_two,tail_cons,head_cons,isValue] at x
     field_simp at x; linarith [O,pow_pos O 3]))
   (f l) (show Tendsto (fun k=>zY (s k) l) _ _ by
    simp only [zY,show ¬l.1<3 by cases m <;> simp [l],↓reduceIte]
    exact (((cE.comp (c.prodMk contDiff_const)).add t).continuous.tendsto _).comp qh) (f 5)
   ((I.and G).mono fun k ⟨r,x,y⟩ => ?_)
  have w a (v : p l a:= by dsimp [p,j,l]; omega):=(y l a v).trans (b (s k) l a v).symm
  have o (a : Fin 6) (u : a.1<3:= by simp [j]) (v : p l a:= by dsimp [p,j,l]; omega) :=
   x a u▸(w a v).trans (congrArg _ (if_pos u))
  cases m <;> exact ⟨o j,o 2,r.symm▸w 5⟩
 exact ⟨s,qh,(G.and (I.and ((k true).and (k false)))).mono fun _ ⟨⟨x,_⟩,r,j,l⟩ =>
  funext fun d=> by fin_cases d <;> first | exact x _ (by simp) | assumption⟩

private noncomputable def q9 (g : _ × _) x := E g.1 x + g.2

private noncomputable def I (g : Matrix (Fin 3) (Fin 3) ℝ × _) := (g.1ᵀ, -E g.1ᵀ g.2)

private theorem sV {g : _ × _} (h : O g.1) x y :
 q9 (I g) (q9 g x) = x ∧ q9 g (q9 (I g) x) = x ∧ dist (q9 g x) (q9 g y) = dist x y :=
 ⟨by ext; simp [q9, I, E, mulVec_add, mulVec_mulVec, mul_eq_one_comm.2 h.1],
  by ext; simp [q9, I, E, mulVec_add, mulVec_neg, mulVec_mulVec, h.1],
  by simpa [q9, dist_eq_norm, E, mulVec_sub] using (mI h (x - y)).2.2⟩

private def qc : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ
 | 0 => 1 | 1 => of ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]]
 | 2 => of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]

private def L a := qc a * J * (qc a)ᵀ

private theorem qd a : O (qc a) := by fin_cases a <;> exact
 ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [qc, mul_apply, sum_univ_three],
  by simp [qc, det_fin_three]⟩

private noncomputable def M a t s := let r := qc a * G s * (qc a)ᵀ; (r, t - E r t + E (qc a) (zX s))

private noncomputable def qf a t := E (qc a) (zD (-468/121) 0 0) - (2 : ℝ) • E (L a) t

private def pX (m j : ℕ) : Fin 3 :=
 if j ≤ m then 0 else if j = m + 1 ∨ j = m + 3 then 1 else if j = m + 2 then 0 else 2

private noncomputable def qg (m j : ℕ) : ℝ :=
 if j < m then j + 1 else if j ≤ m + 1 then m + 1 else if j ≤ m + 3 then -(m + 1 : ℝ) else 0

private noncomputable def pP (m : ℕ) S j := let c : ℝ := 40 * (m + 1)
 zD (if j < m then 40 * (j + 1) else if j = m then c else if j = m + 2 then -c else 0)
  (if j = m + 1 then c else if j = m + 3 then -c else 0) (qg m j * S)

private noncomputable def lE {m} : ((Fin m → ℝ) × (Fin 5 → ℝ)) ≃L[ℝ] (Fin (m + 5) → ℝ) :=
 ((LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).symm.trans
  (.piCongrLeft' ℝ _ finSumFinEquiv)).toContinuousLinearEquiv

private noncomputable def P (m : ℕ) (S : ℝ) (s : Fin (m + 5) → ℝ) :
 ℕ → Matrix (Fin 3) (Fin 3) ℝ × EuclideanSpace ℝ (Fin 3)
 | 0 => (1, 0)
 | k + 1 => if h : k < m + 5 then let g := P m S s k; let c := M (pX m k) (pP m S k) (s ⟨k, h⟩)
    (g.1 * c.1, q9 g c.2) else (1, 0)

private noncomputable def qh m S p :=
 ((P m S (lE p) (m + 5)).2).ofLp 2 + 234/121 * (P m S (lE p) (m + 5)).1 1 0

private noncomputable def N m S p :=
 let g := P m S (lE p) (m + 5); ![g.1 2 1, g.1 0 2, g.1 1 0, g.2.ofLp 0, g.2.ofLp 1]

private theorem pO m S {k} (h : k ≤ m + 5 := by omega) : P m S 0 k = (1, 0) ∧
 (∀ s, O (P m S s k).1) ∧ ContDiff ℝ 3 (fun s => (of.symm (P m S s k).1, (P m S s k).2)) ∧ ∀ s,
 (∀ i j, HasDerivAt (fun t : ℝ => (P m S (t • s) k).1 i j)
  (∑ r : Fin k, s ⟨r.1, by omega⟩ * (2 * L (pX m r.1) i j)) 0) ∧ ∀ i,
 HasDerivAt (fun t : ℝ => (P m S (t • s) k).2.ofLp i)
  (∑ r : Fin k, s ⟨r.1, by omega⟩ * (qf (pX m r.1) (pP m S r.1)).ofLp i) 0 := by
 induction k with
 | zero=>exact ⟨rfl,fun _=> by simp [O,P],
    contDiff_const (c:=(of.symm 1,(0 : EuclideanSpace ℝ (Fin 3)))),fun _ =>
    ⟨fun i j=>(hasDerivAt_const (0 : ℝ) ((1 : Matrix _ _ ℝ) i j)).congr_deriv (by simp),
     fun _=>(hasDerivAt_const (0 : ℝ) 0).congr_deriv (by simp)⟩⟩
 | succ k i =>
   have l : k<m+5:= by omega
   obtain ⟨z,o,p,d⟩:=i l.le; obtain ⟨y,B,n,C,D,F,G⟩:=q7
   let a:=pX m k; let u:=pP m S k; have h:=qd a
   have w : M a u 0=(1,0):=Prod.ext (by simp [M,n,h.1]) (by ext; simp [M,n,C,h.1,E])
   have e : ContDiff ℝ 3 fun x=>of.symm (M a u x).1:=zH (zH contDiff_const y) contDiff_const
   have f:=(e.prodMk (((contDiff_const (c:=u)).sub
    (cE.comp (e.prodMk (contDiff_const (c:=u))))).add
    (cE.comp ((contDiff_const (c:=of.symm (qc a))).prodMk B)))).comp
    (contDiff_apply ℝ ℝ (⟨k,l⟩ : Fin (m+5)))
   have r i j : HasDerivAt (fun x=>(M a u x).1 i j) (2*L a i j) 0:=(zO fun b=>(zO fun c =>
    (F c b).const_mul (qc a i c)).mul_const (qc a j b)).congr_deriv
    (by simp [L,mul_apply,sum_univ_three]; ring)
   have v i : HasDerivAt (fun x=>(M a u x).2.ofLp i) ((qf a u).ofLp i) 0 :=
    (((hasDerivAt_const _ _).sub (zO fun j=>(r i j).mul_const _)).add (zO fun j =>
     (G j).const_mul _)).congr_deriv (by simp [qf,E,mulVec,dotProduct,sum_univ_three]; ring)
   have x {g b} (s : Fin (m+5) → ℝ) (q : HasDerivAt g b 0) : HasDerivAt (fun t : ℝ=>g (t *
    s ⟨k,l⟩)) (s ⟨k,l⟩*b) 0:=(((zero_mul (s ⟨k,l⟩)).symm▸q).comp (0 : ℝ)
    ((hasDerivAt_id' 0).mul_const _)).congr_deriv (by ring)
   exact ⟨by simp [P,l,z,a,u,w,q9,E],
    fun s=> by simpa [P,l,M] using sM (o s) (sM (sM h (D _)) (sT h)),
    (funext fun _=> by simp only [P,l,↓reduceDIte]; rfl :
     (fun s=>(of.symm (P m S s (k+1)).1,(P m S s (k+1)).2))=_) ▸
     (zH p.fst f.fst).prodMk ((cE.comp (p.fst.prodMk f.snd)).add p.snd),
    fun s=>⟨fun i j=> by
      simp only [P,l,↓reduceDIte,mul_apply,Pi.smul_apply,smul_eq_mul]; exact (zO fun b =>
       ((d s).1 i b).fun_mul (x s (r b j))).congr_deriv
       (by simp [z,a,u,w,one_apply,sum_add_distrib,sum_univ_castSucc]),fun i=> by
      simp only [P,l,↓reduceDIte,q9,E,mulVec,dotProduct,PiLp.add_apply,Pi.smul_apply,smul_eq_mul]
      exact ((zO fun b=>((d s).1 i b).fun_mul (x s (v b))).fun_add ((d s).2 i)).congr_deriv
       (by simp [z,a,u,w,one_apply,sum_univ_castSucc,add_comm])⟩⟩

private noncomputable def qi (m : ℕ) S (y : Fin 5 → ℝ) := let a := 2 * ((m : ℝ) + 1) * S
 let b := (-468/121 : ℝ); ![2 * (y 0 + y 2), 2 * (y 1 + y 3),
  2 * y 4, b * (y 0 + y 2) + a * (y 3 - y 1), b * (y 1 + y 3) + a * (y 0 - y 2)]

private noncomputable def lD (m : ℕ) {S : ℝ} (h : 0 < S) : (Fin 5 → ℝ) ≃L[ℝ] (Fin 5 → ℝ) :=
 have j : Injective (qi m S) := fun u v e => funext fun i => by
  let a := 2 * ((m : ℝ) + 1) * S; have o : a ≠ 0 := by positivity
  have q := congrFun e; have := q 0; have := q 1; have := q 2; have := q 3; have := q 4
  dsimp [qi] at *; have := mul_left_cancel₀ o (by linarith : a * (u 3 - u 1) = a * (v 3 - v 1))
  have := mul_left_cancel₀ o (by linarith : a * (u 0 - u 2) = a * (v 0 - v 2))
  fin_cases i <;> (dsimp; linarith)
 (LinearEquiv.ofBijective
  { toFun := qi m S, map_add' _ _ := by ext i; fin_cases i <;> simp [qi] <;> ring
    map_smul' _ _ := by ext i; fin_cases i <;> simp [qi] <;> ring }
  ⟨j, injective_iff_surjective.1 j⟩).toContinuousLinearEquiv

private noncomputable def lY {m} (g : ℝ) : (Fin m → ℝ) →L[ℝ] ℝ :=
 -∑ a, (((m : ℝ) + 1 + g * (a.1 + 1)) / (2 * (m + 1))) • proj a

private theorem l1 m S : ContDiff ℝ 3 (qh m S) ∧ ContDiff ℝ 3 (N m S) ∧ qh m S (0, 0) = 0
 ∧ N m S (0, 0) = 0 ∧ fderiv ℝ (qh m S) (0, 0) = 0 ∧ ∀ h : 0 < S,
 fderiv ℝ (fun y => N m S (0, y)) 0 = (lD m h).toContinuousLinearMap ∧ ∀ u,
 -(lD m h).symm (fderiv ℝ (fun x => N m S (x, 0)) 0 u) = ![lY 1 u, 0, lY (-1) u, 0, 0] := by
 obtain ⟨z,_,s,d⟩:=pO m S le_rfl; have c:=s.comp lE.contDiff
 have n k : ¬m+k<m:= by omega
 have f : ContDiff ℝ 3 (qh m S) :=
  ((zG 2).contDiff.comp c.snd).add (contDiff_const.mul ((mP 1 0).contDiff.comp c.fst))
 have g : ContDiff ℝ 3 (N m S):=contDiff_pi.2 fun i=> by
  have p a j:=(mP a j).contDiff.comp c.fst; fin_cases i
  exacts [p 2 1,p 0 2,p 1 0,(zG 0).contDiff.comp c.snd,(zG 1).contDiff.comp c.snd]
 let w (r : Fin (m+5)) : Fin 5 → ℝ:=let a:=pX m r.1; ![2*L a 2 1,2*L a 0 2,2*L a 1 0,
  (qf a (pP m S r.1)).ofLp 0,(qf a (pP m S r.1)).ofLp 1]
 have l {α} [NormedAddCommGroup α] [NormedSpace ℝ α] (k : α →L[ℝ] _) v i :
  fderiv ℝ (fun x=>N m S (k x)) 0 v i = ∑ r,lE (k v) r*w r i:= by
  have p:=(proj i).hasFDerivAt.comp (0 : α)
   ((g.comp k.contDiff).differentiable (by norm_num) 0).hasFDerivAt
  refine (congrArg (· v) p.fderiv).symm.trans ((fD p.differentiableAt v).trans ?_)
  change deriv (fun t : ℝ=>N m S (k (0+t•v)) i) 0=_
  simp only [zero_add,map_smul,N]; have o:=d (lE (k v)); fin_cases i
  exacts [(o.1 2 1).deriv,(o.1 0 2).deriv,(o.1 1 0).deriv,(o.2 0).deriv,(o.2 1).deriv]
 have e (a : Fin m) : pX m a.1=0∧pP m S a.1=zD (40*(a.1+1)) 0 ((a.1+1)*S) :=
  ⟨by simp [pX,a.2.le],by simp [pP,qg,a.2,show a.1≠m+1∧a.1≠m+3 by omega]⟩
 have t : lE (0,0)=(0 : Fin (m+5) → ℝ):=map_zero _
 exact ⟨f,g,by simp [qh,t,z],by ext i; fin_cases i <;> simp [N,t,z],
  ContinuousLinearMap.ext fun p=>(fD (f.differentiable (by norm_num) _) p).trans (by
   simp only [Prod.mk_zero_zero,zero_add,qh,map_smul,(((d _).2 2).fun_add
    (((d _).1 1 0).const_mul _)).deriv,mul_sum,← sum_add_distrib]
   rw [sum_univ_add,sum_eq_zero fun a _=> by simp [(e a).1,(e a).2,qf,L,qc,J,E,zD],zero_add]
   exact sum_eq_zero fun k _=> by
    fin_cases k <;> (simp [pX,pP,qg,n,qf,L,qc,J,E,mul_apply,vecMul_transpose,vecHead,
     vecTail,Function.comp_apply,sum_univ_three,zD,cons_val_two] <;> ring)),
  fun h=>⟨ContinuousLinearMap.ext fun y=> by
   ext i; refine (l (inr ℝ _ _) y i).trans ?_; rw [sum_univ_add]; change _=qi m S y i
   simp only [show ∀ a,lE (inr ℝ _ _ y) (castAdd 5 a)=0 by simp [lE],
    show ∀ k,lE (inr ℝ _ _ y) (natAdd m k)=y k by simp [lE],zero_mul,sum_const_zero,zero_add]
   fin_cases i <;> (
    simp [w,qi,sum_univ_five,pX,pP,qg,n,qf,L,qc,J,E,mul_apply,vecMul_transpose,vecHead,
     vecTail,Function.comp_apply,sum_univ_three,zD,cons_val_two]; ring),
   fun u=> by
   rw [neg_eq_iff_eq_neg,(lD m h).symm_apply_eq,map_neg]; ext i
   refine (l (inl ℝ _ _) u i).trans ?_; rw [sum_univ_add]; change _ = -(qi m S _ i)
   simp only [show ∀ a,lE (inl ℝ _ _ u) (castAdd 5 a)=u a by simp [lE],
    show ∀ a,lE (inl ℝ _ _ u) (natAdd m a)=0 by simp [lE],zero_mul,sum_const_zero,add_zero,
    show ∀ a,w (castAdd 5 a) i=(![2,0,0,-468/121,2*S*(a.1+1)] : Fin 5 → _) i from
     fun a=> by fin_cases i <;> (simp [w,(e a).1,(e a).2,qf,L,qc,J,E,mulVec,dotProduct,
      sum_univ_three,zD,cons_val_two] <;> ring)]
   have q g : lY g u = -∑ a,((m : ℝ)+1+g*(a.1+1))/(2*(m+1))*u a:= by simp [lY]
   have p (v : Fin 5 → ℝ) : v 3=v (Fin.succ 2)∧v 4=v (Fin.succ (Fin.succ 2)):=⟨rfl,rfl⟩
   fin_cases i <;> simp only [qi,q,(p _).1,(p _).2,isValue,zero_eta,mk_one,reduceFinMk,
    cons_val_succ,cons_val_zero,cons_val_one,cons_val_two,tail_cons,head_cons,add_zero,
    zero_add,sub_zero,mul_zero,neg_zero,sum_const_zero,mul_add,mul_sub,mul_neg,mul_sum,
    ← sum_add_distrib,← sum_sub_distrib,← sum_neg_distrib] <;>
    first|rfl | exact sum_congr rfl fun _ _=> by field_simp; ring⟩⟩

private def mN (m : ℕ) (S : ℝ) := ∀ (h : 0 < S) u, u ≠ 0 →
 let v := (u, -(lD m h).symm (fderiv ℝ (fun x => N m S (x, 0)) 0 u))
 fderiv ℝ (fun p => fderiv ℝ (qh m S) p v) (0, 0) v < 0

private theorem lC (m : ℕ) : ∃ S ≥ 500, mN m S := by
 have d2 {a b : ℝ → ℝ} {d} (f : ∀ t,HasDerivAt a (b t) t) (g : HasDerivAt b d 0) :=
  (congrArg (deriv · 0) (funext fun t=>(f t).deriv)).trans g.deriv
 let c : ℝ:=m+1; let z (a : Fin m) : ℝ:=a.1+1; have : 0<c:= by positivity
 obtain ⟨w,_,zU⟩:=zg c z this (fun a=> by
  linarith [show 0<z a by positivity])
  (fun a=> by dsimp [c,z]; norm_cast; omega) (fun _ _ h=> by dsimp [z]; norm_cast; omega)
 let l:=((ContinuousLinearMap.id ℝ _).prod (.pi ![lY 1,0,lY (-1),0,0])).comp
  (continuousLinearEquiv 2 ℝ fun _ : Fin m=>ℝ).toContinuousLinearMap
 let q:=fderiv ℝ (fderiv ℝ (qh m 0)) (0,0); let S:=max 500 ((‖q‖*‖l‖^2+1)/(4*w))
 refine ⟨S,le_max_left _ _,fun o u e => ?_⟩
 let v:=(u,-(lD m o).symm (fderiv ℝ (fun x=>N m S (x,0)) 0 u)); let s:=lE v
 have D:=((l1 m S).2.2.2.2.2 o).2 u
 have O : v=l (toLp 2 u):=Prod.ext rfl (D.trans (funext fun i=> by fin_cases i <;> rfl))
 have d a : s (natAdd m a) = ![lY 1 u,0,lY (-1) u,0,0] a:= by simp [s,v,lE,D]
 have n k (h : k<5:= by omega) : s ⟨m+k,by omega⟩ = ![lY 1 u,0,lY (-1) u,0,0] ⟨k,h⟩ :=
  (congrArg s (Fin.ext rfl)).trans (d ⟨k,h⟩)
 have F r : s r=0∨pX m r.1=0:=addCases (fun a => .inr (by simp [pX,a.2.le]))
  (fun k=> by fin_cases k <;> simp [show s (natAdd m _)=_ from n _,pX]) r
 let g k (t : ℝ):=(P m 0 (t•s) k).1 2 2
 let f k (h : k ≤ m+5:= by omega) := ∑ i : Fin k,s ⟨i.1,by omega⟩
 have zY t k (h : k ≤ m+5:= by omega) : (P m S (t•s) k).1=(P m 0 (t•s) k).1 ∧
  ((P m S (t•s) k).2).ofLp 2=((P m 0 (t•s) k).2).ofLp 2 +
   S * ∑ r : Fin k,qg m r.1*(g r.1 t - g (r.1+1) t):= by
  induction k with | zero=>simp [P] | succ k i =>
  have a : k<m+5:= by omega
  have ⟨d,e⟩:=i a.le; refine ⟨by simp [P,a,M,d],?_⟩
  have p : pP m S k=pP m 0 k+zD 0 0 (qg m k*S):= by ext j; fin_cases j <;> simp [pP,zD]
  simp only [P,a,↓reduceDIte,q9,M,p,d,PiLp.add_apply,e,sum_univ_castSucc,mul_add]
  rcases F ⟨k,a⟩ with h | h
  · simp [g,P,a,M,h,q7.2.2.1,q7.2.2.2.1,(qd _).1,E,zD]
  simp [g,h,P,a,M,qc,E,zD,vecHead,vecTail,mul_apply,mulVec,dotProduct,sum_univ_three]
  ring
 have b k (l : k ≤ m+5:= by omega) :
  ContDiff ℝ 3 (g k)∧deriv (deriv (g k)) 0 = -4*f k^2:= by
  obtain ⟨e,a,d,c⟩:=pO m 0 l; have x j : ContDiff ℝ 3 fun t : ℝ=>(P m 0 (t•s) k).1 2 j :=
   (mP 2 j).contDiff.comp (d.comp (by fun_prop)).fst
  have p j:=zP (x j)
  have h:=(show 0=deriv (deriv fun t : ℝ => ∑ j,(P m 0 (t•s) k).1 2 j^2) 0 by
   rw [show (fun t : ℝ => ∑ j,(P m 0 (t•s) k).1 2 j^2)=fun _=>1 from funext
    fun t=> by simpa [mul_apply,sq] using congr_fun₂ (a (t•s)).1 2 2]; simp).trans
   (d2 (fun t=>zO fun j=> by simpa [mul_assoc] using ((p j).1 t).fun_pow 2)
    (zO fun j=>(((p j).1 0).fun_mul (p j).2).const_mul 2))
  have y j : deriv (fun t : ℝ=>(P m 0 (t•s) k).1 2 j) 0=2*J 2 j*f k:= by
   rw [((c s).1 2 j).deriv,mul_sum]; exact sum_congr rfl fun i _ =>
    (F ⟨i.1,by omega⟩).elim (by simp +contextual) fun o=> by simp [o,L,qc,J]; ring
  simp [sum_univ_three,y,e,J] at h; exact ⟨x 2,by dsimp [g]; linarith⟩
 have B a : let d:=fderiv ℝ (fderiv ℝ (qh m a) · v) (0,0) v
  d=fderiv ℝ (fderiv ℝ (qh m a)) (0,0) v v∧d=deriv (deriv fun t : ℝ=>qh m a (t•v)) 0:= by
  have c:=(l1 m a).1; have d:=(apply ℝ ℝ v).hasFDerivAt.comp (0,0)
   ((c.fderiv_right (m:=2) (by norm_num)).differentiable (by norm_num) _).hasFDerivAt
  exact ⟨by simpa [comp_def] using congrArg (· v) d.fderiv,(fD d.differentiableAt v).trans
   (congrArg (deriv · 0) (funext fun t=> by simpa [Prod.mk_zero_zero,zero_add,comp_def] using
    ((c.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t
     ((hasDerivAt_id' t).smul_const v)).deriv.symm))⟩
 have R : ∑ r : Fin (m+5),(f (r.1+1)^2 - f r.1^2)*qg m r.1 =
  -∑ a,∑ d,((c - z (max a d))*(c+z (min a d))/(2*c))*u a*u d:= by
  have zX k (h : k ≤ m) : ∑ r : Fin k,(f (r.1+1)^2 - f r.1^2)*(r.1+1) =
   (k+1 : ℝ)*f k^2 - ∑ r : Fin k,f (r.1+1)^2:= by
   induction k with | zero=>simp [f] | succ k i=>simp [sum_univ_castSucc,i (by omega)]; ring
  have C k (h : k<m+5:= by omega) : f (k+1)=f k+s ⟨k,h⟩:=sum_univ_castSucc _
  have L a : s (castAdd 5 a)=u a:= by simp [s,v,lE]
  have G : f m = ∑ a,u a:=sum_congr rfl fun a _=>L a
  have J g : lY g u = -∑ a,(c+g*z a)/(2*c)*u a:= by simp [lY,c,z]
  have zS : f (m+1) = ∑ a,(c - z a)/(2*c)*u a:= by
   simp only [C m,G,show s ⟨m,_⟩=_ from n 0,zero_eta,cons_val_zero,J,← sub_eq_add_neg,
    ← sum_sub_distrib]; exact sum_congr rfl fun _ _=> by field_simp; ring
  have I : f (m+3)=0:= by
   simp only [C (m+2),C (m+1),zS,n 1,n 2,mk_one,reduceFinMk,isValue,cons_val_zero,
    cons_val_one,cons_val_two,tail_cons,head_cons,add_zero,J,← sub_eq_add_neg,
    ← sum_sub_distrib]
   exact sum_eq_zero fun _ _=> by field_simp; ring
  have E : ∑ k : Fin m,f (k.1+1)^2 = ∑ a,∑ d,(c - z (max a d))*u a*u d:= by
   have zE (k : Fin m) : f (k.1+1) = ∑ a,if a ≤ k then u a else 0:= by
    let p (i : Fin (k.1+1)) : Fin m:=⟨i.1,Nat.lt_of_le_of_lt (Nat.lt_succ_iff.1 i.2) k.2⟩
    refine (sum_bij (fun i _=>p i) (fun i _ => ?_) (fun _ _ _ _=>Fin.ext∘Fin.mk.inj)
     (fun a h=>⟨⟨a.1,Nat.lt_succ_of_le (mem_filter.1 h).2⟩,mem_univ _,rfl⟩)
     fun i _=>L (p i)).trans (sum_filter (· ≤ k) u)
    exact mem_filter.2 ⟨mem_univ _,Fin.le_def.2 (Nat.lt_succ_iff.1 i.2)⟩
   simp_rw [zE,sq,sum_mul,mul_sum]; rw [sum_comm]
   refine sum_congr rfl fun a _=>sum_comm.trans (sum_congr rfl fun d _ => ?_)
   rw [show c - z (max a d) = ∑ k : Fin m,if max a d ≤ k then 1 else 0 by
    rw [sum_boole,show univ.filter (max a d ≤ ·)=Ici (max a d) by ext; simp,Fin.card_Ici,
     Nat.cast_sub (max a d).2.le]; dsimp [c,z]; ring,sum_mul,sum_mul]
   exact sum_congr rfl fun k _=> by by_cases p : a ≤ k <;> by_cases r : d ≤ k <;> simp [p,r]
  rw [sum_univ_add,(sum_congr rfl fun a _=> by simp [qg,a.2]).trans (zX m le_rfl),
   sum_univ_five]; dsimp; simp only [add_assoc,show (m : ℝ)+1=c from rfl,E,
   show f (m+2)=f (m+1) by simp [C (m+1),n 1],I,
   show f (m+4)=0 by simp [C (m+3),I,n 3],show qg m m=c∧qg m (m+1)=c ∧
    qg m (m+2) = -c∧qg m (m+3) = -c∧qg m (m+4)=0 by simp [qg,c]]
  refine (by ring : _=2*c*f (m+1)^2 - ∑ a,∑ d,(c - z (max a d))*u a*u d).trans (by
   rw [zS,sq,sum_mul]; simp only [mul_sum,← sum_sub_distrib,← sum_neg_distrib]
   exact sum_congr rfl fun a _=>sum_congr rfl fun d _=>(le_total a d).elim
    (fun h=> by rw [max_eq_right h,min_eq_left h]; field_simp; ring)
    fun h=> by rw [max_eq_left h,min_eq_right h]; field_simp; ring)
 have C:=zP (f:=fun t : ℝ=>qh m 0 (t•v)) ((l1 m 0).1.comp (by fun_prop)); have K k (h : k ≤ m
  + 5:= by omega):=zP (b k h).1
 dsimp only; rw [(B S).2,show (fun t : ℝ=>qh m S (t•v))=fun t=>qh m 0 (t•v) +
   S * ∑ r : Fin (m+5),qg m r.1*(g r.1 t - g (r.1+1) t) from funext fun t=> by
   have ⟨p,e⟩:=zY t (m+5); simp only [qh,map_smul,s,p,e]; exact add_right_comm _ _ _,
  d2 (fun t=>(C.1 t).fun_add ((zO fun r : Fin (m+5)=>(((K r.1).1 t).fun_sub
   ((K (r.1+1)).1 t)).const_mul (qg m r.1)).const_mul S)) (C.2.fun_add ((zO fun r : Fin (m+5) =>
   ((K r.1).2.fun_sub (K (r.1+1)).2).const_mul (qg m r.1)).const_mul S)),← (B 0).2,(B 0).1,
  show ∑ r : Fin (m+5),_=4 * ∑ r : Fin (m+5),(f (r.1+1)^2 - f r.1^2)*qg m r.1 by
   rw [mul_sum]; exact sum_congr rfl fun r _=> by rw [(b r.1).2,(b (r.1+1)).2]; ring,R]
 let y:=toLp 2 u; have : 0<‖y‖^2:= by simp [show y≠0 from fun a=>e (congrArg ofLp a)]
 have : q v v ≤ ‖q‖*‖l‖^2*‖y‖^2:=(le_abs_self _).trans ((q.le_opNorm₂ v v).trans (by
  rw [mul_assoc,← sq,mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg v) (O▸l.le_opNorm y) 2)
   (norm_nonneg q))); have P:=mul_le_mul_of_nonneg_left (zU u) o.le
 rw [show ∑ a,u a^2=‖y‖^2 by simp [y,norm_sq_eq_of_L2]] at P
 change q v v+_<0; linarith [P,mul_le_mul_of_nonneg_right
  ((div_le_iff₀ (by positivity : 0<4*w)).1 (le_max_right 500 _ : _ ≤ S)) (sq_nonneg ‖y‖)]

private noncomputable def K m S s j := ((P m S s j).1 * qc (pX m j), q9 (P m S s j) (pP m S j))

private noncomputable def R m S s (v : Fin (6 * (m + 5))) :=
 q9 (K m S s (v.1 / 6)) (zY (s ⟨v.1 / 6, by omega⟩) ⟨v.1 % 6, by omega⟩)

private theorem rV {m S} s {j r} (h : j < m + 5) (g : r < 6 := by omega) :
 R m S s (zh (m + 5) j r (by omega)) = q9 (K m S s j) (zY (s ⟨j, h⟩) ⟨r, g⟩) := by
 simp only [R,zh,Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt g,show (6*j+r)/6=j by omega]
 exact congrArg (fun y=>q9 _ (zY (s _) y)) (Fin.ext (by dsimp; omega))

private theorem rB {m S j r} (h : j < m + 5) (g : r < 6 := by omega) :
 R m S 0 (zh (m + 5) j r (by omega)) = E (qc (pX m j)) (B ⟨r, g⟩) + pP m S j := by
 rw [rV 0 h g]; by_cases l : r<3 <;> simp [K,(pO m S h.le).1,zY,l,q7.2.2.1,q7.2.2.2.1,q9,E]

private theorem rH {m S} s {j r} (h : j < m + 5) (f : 3 ≤ r := by omega)
 (g : r < 6 := by omega) : R m S s (zh (m + 5) j r (by omega)) =
 q9 (P m S s (j + 1)) (R m S 0 (zh (m + 5) j r (by omega))) := by
 rw [rV s h g,rB h g]; ext; simp [P,h,K,M,zY,show ¬r<3 by omega,q9,E,mulVec_add,
  mulVec_sub,← mulVec_mulVec,show ∀ x,(qc (pX m j))ᵀ *ᵥ (qc (pX m j) *ᵥ x)=x from
   fun _=> by rw [mulVec_mulVec,mul_eq_one_comm.2 (qd _).1,one_mulVec]]; ring

private def cA {α} (u w : Fin 6 → α) : Fin 12 → Fin 4 → α
 | 0 => ![u 4, u 3, u 5, w 0] | 1 => ![u 4, u 3, w 2, w 0] | 2 => ![w 0, u 3, u 5, w 2]
 | 3 => ![u 4, u 5, w 0, w 1] | 4 => ![u 3, u 5, w 2, w 1] | 5 => ![w 0, w 2, u 5, w 1]
 | 6 => ![u 4, u 3, u 2, w 0] | 7 => ![u 3, u 5, u 1, w 2] | 8 => ![u 5, u 4, u 0, w 0]
 | 9 => ![w 0, w 2, w 4, u 3] | 10 => ![w 2, w 1, w 3, u 5] | 11 => ![w 1, w 0, w 5, u 5]

private noncomputable def qj (c S : ℝ) : Fin 6 → Fin 3 × Fin 3 × EuclideanSpace ℝ (Fin 3)
 | 0 => (0, 0, zD 40 0 S) | 1 => (0, 1, zD (-40 * c) (40 * c) 0)
 | 2 => (1, 0, zD (-40 * c) (-40 * c) (-2 * c * S)) | 3 => (0, 1, zD (40 * c) (-40 * c) 0)
 | 4 => (1, 2, zD 0 (40 * c) (c * S)) | 5 => (2, 0, zD 40 0 S)

private theorem ql : (3 : Fin 4) = Fin.succ 2 := rfl

private theorem qo g (i k : Fin 4) (o : i ≠ k) : D (g ∘ Equiv.swap i k) = -D g := by
 fin_cases i <;> fin_cases k <;> first | exact (o rfl).elim |
  (dsimp only [D,Function.comp_apply]; rw [ql,det_fin_three,det_fin_three]
   simp [Equiv.swap_apply_def]; ring)

private theorem qp d x : E (qc d) x = match d with
 | 0 => x | 1 => zD (x.ofLp 2) (x.ofLp 0) (x.ofLp 1) | 2 =>
   zD (x.ofLp 1) (x.ofLp 2) (x.ofLp 0) := by
 fin_cases d <;> ext i <;> fin_cases i <;> simp [qc,E,zD,dotProduct,sum_univ_three]

private def lF (c S : ℝ) k i := let t := qj c S k
 D (cA (E (qc t.1) ∘ B) (fun a => E (qc t.2.1) (B a) + t.2.2) i) ≠ 0

private def d3v (a b c d : Fin 3 → ℝ) : ℝ :=
 (b 0 - a 0) * ((c 1 - a 1) * (d 2 - a 2) - (c 2 - a 2) * (d 1 - a 1)) -
 (b 1 - a 1) * ((c 0 - a 0) * (d 2 - a 2) - (c 2 - a 2) * (d 0 - a 0)) +
 (b 2 - a 2) * ((c 0 - a 0) * (d 1 - a 1) - (c 1 - a 1) * (d 0 - a 0))

private theorem dE (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
  D p = d3v (p 0).ofLp (p 1).ofLp (p 2).ofLp (p (Fin.succ 2)).ofLp := by
 rw [D, ql, det_fin_three, d3v]; simp; ring

private theorem lF_iff {S} (k : Fin 6) (i : Fin 12) : lF 3 S k i ↔
  (let t := qj 3 S k
   let f := cA (fun a j => (E (qc t.1) (B a)).ofLp j)
    (fun a j => (E (qc t.2.1) (B a)).ofLp j + t.2.2.ofLp j) i
   d3v (f 0) (f 1) (f 2) (f (Fin.succ 2)) ≠ 0) := by
 let t := qj 3 S k
 have h (r : Fin 4) : (cA (E (qc t.1) ∘ B) (fun a => E (qc t.2.1) (B a) + t.2.2) i r).ofLp =
   cA (fun a j => (E (qc t.1) (B a)).ofLp j)
    (fun a j => (E (qc t.2.1) (B a)).ofLp j + t.2.2.ofLp j) i r := by
  ext j; fin_cases i <;> fin_cases r <;> rfl
 dsimp only [lF]; rw [dE, h 0, h 1, h 2, h (Fin.succ 2)]

private theorem lP0 {S} (u : 500 ≤ S) (k : Fin 3) i : lF 3 S (castAdd 3 k) i := by
 fin_cases k <;> fin_cases i <;> (
  rw [lF_iff]; dsimp only [qj, cA, d3v, castAdd, Fin.castLE]
  simp only [cons_val_succ, cons_val_zero, cons_val_one, cons_val_two, tail_cons, head_cons, qp,
   zZ, zD, isValue]
  norm_num only; first | done | linarith)

private theorem lP1 {S} (u : 500 ≤ S) (k : Fin 3) i : lF 3 S (natAdd 3 k) i := by
 fin_cases k <;> fin_cases i <;> (
  rw [lF_iff]; dsimp only [qj, cA, d3v, natAdd]
  simp only [cons_val_succ, cons_val_zero, cons_val_one, cons_val_two, tail_cons, head_cons, qp,
   zZ, zD, isValue]
  norm_num only; first | done | linarith)

private theorem lP {S} (u : 500 ≤ S) (k : Fin 6) i : lF 3 S k i := by
 fin_cases k; exacts [lP0 u 0 i, lP0 u 1 i, lP0 u 2 i, lP1 u 0 i, lP1 u 1 i, lP1 u 2 i]

private theorem lN {m} (o : m = 2) {S} (u : 500 ≤ S) : ∃ r > 0, ∀ q,
 (∀ v, dist (q v) (R m S 0 v) < r) → IsEuclideanNonsingular (zm (m + 5) (by omega)) q ∧
 ∀ j < m + 5, let c a b := q (zh (m + 5) a b (by omega)); let u := c j; let w := c (j + 1)
  D ![u 4, u 3, u 5, w 0] ≠ 0 ∧ D ![w 0, u 3, u 5, w 2] ≠ 0 ∧ D ![w 0, w 2, u 5, w 1] ≠ 0 := by
 let p:=R m S 0; let c : ℝ:=m+1; have v:=(m+4).succ_pos; let n j r:=zh _ j r v
 let l : Fin 6 → Fin 4 → Fin 6
  | 0 => ![1,3,2,5] | 1 => ![3,2,1,4] | 2 => ![4,2,3,0]
  | 3 => ![0,4,2,5] | 4 => ![0,5,1,4] | 5 => ![1,5,0,3]
 have C f (h : D (p∘f)≠0) :=
  ((zK.comp (by fun_prop) : Continuous fun q=>D (q∘f)).tendsto p).eventually_ne h
 obtain ⟨r,G,b⟩:=Metric.eventually_nhds_iff.1 (eventually_all.2 fun j : Fin (m+5) =>
  (eventually_all.2 fun i=>C (fun k=>n j.1 (l i k).1) (by
   rw [show p∘_=fun k=>E (qc (pX m j.1)) (B (l i k))+pP m S j.1 from
    funext fun k=>rB j.2 (l i k).2,dM,(qd _).2,one_mul]
   fin_cases i <;> (
    dsimp only [l,D]; rw [ql,det_fin_three]; simp only [cons_val_succ,zZ,zD,of_apply,isValue,
     PiLp.sub_apply,cons_val_zero,cons_val_one,cons_val_two,tail_cons,head_cons]
    norm_num [cons_val_two]))).and
  (eventually_all.2 fun i=>C (cA (fun a=>n j.1 a.1) (fun a=>n (j.1+1) a.1) i) (by
   let y:=(j.1+1)%(m+5)
   obtain ⟨k,⟨d,f⟩,g⟩ : ∃ k,(pX m j.1=(qj c S k).1∧pX m y=(qj c S k).2.1) ∧
    pP m S y - pP m S j.1=(qj c S k).2.2:= by
    by_cases h : j.1<m
    · have F : y=j.1+1:=Nat.mod_eq_of_lt (by omega)
      refine ⟨0,⟨by simp [qj,pX,h.le],by simp [qj,pX,F,Nat.succ_le_of_lt h]⟩,?_⟩
      ext a; fin_cases a <;> (
       dsimp [qj,pP,qg,zD,c]; rw [F]; split_ifs <;> first
        | omega | (push_cast; ring; done)
        | (rw [show (m : ℝ)=j.1+1 by exact_mod_cast (by omega : m=j.1+1)]; ring))
    have:=j.2; obtain ⟨a,e⟩ : ∃ a : Fin 5,j.1=m+a.1:=⟨⟨j.1 - m,by omega⟩,by
     dsimp; omega⟩
    refine ⟨a.succ,?_⟩; rw [show y=(m+(a.1+1))%_ from congrArg (· % _) (by omega),e]
    fin_cases a <;> (
     dsimp; rw [show (m+_)%_=_ by
      first | exact Nat.mod_eq_of_lt (by omega) | exact Nat.mod_self _]
     exact ⟨by dsimp [qj,pX]; constructor <;> first|rfl | (split_ifs <;> first|rfl | omega),by
      ext u; fin_cases u <;> (
       dsimp [qj,pP,qg,zD,c]; split_ifs <;> first | omega | (push_cast; first|rfl | ring))⟩)
   have x (a : Fin 6) : p (n j.1 a.1)=E (qc (qj c S k).1) (B a)+pP m S j.1:=d▸rB j.2 a.2
   have w (a : Fin 6) :
    p (n (j.1+1) a.1)=E (qc (qj c S k).2.1) (B a)+(qj c S k).2.2+pP m S j.1:= by
    rw [show n (j.1+1) a.1=n y a.1 by ext; simp [n,zh,y]]
    exact (rB (j:=y) (Nat.mod_lt _ v) a.2).trans (by rw [f,← g]; abel)
   have q : c = 3 := by subst o; norm_num [c]
   rw [show D (p∘_)=D (cA (E (qc (qj c S k).1)∘B)
    (fun a=>E (qc (qj c S k).2.1) (B a)+(qj c S k).2.2) i) by
    fin_cases i <;> (dsimp only [cA,comp_def,D]; rw [ql]; simp only [cons_val_succ,cons_val_zero,
     cons_val_one,cons_val_two,tail_cons,head_cons,x,w,add_sub_add_right_eq_sub]), q]
   exact lP u k i)))
 refine ⟨r,G,fun q I => ?_⟩; have w j (h : j<m+5):=b ((dist_pi_lt_iff G).2 I) ⟨j,h⟩
 have a x (J : x∈zm (m+5) v) y (K : y∈zm (m+5) v)
  (L : (x ∩ y).card=2) : AffineIndependent ℝ fun z : (x ∪ y : Finset _)=>q z.1:= by
  obtain ⟨f,_,qh,h⟩:=zr (by omega) v (D · ≠ 0) (fun g s =>
   Equiv.Perm.swap_induction_on' s id fun t i k o a h e=>a h (neg_eq_zero.1
    ((qo (g∘t) i k o).symm.trans e))) q (fun j h=>let d:=(w j h).1
    ⟨d 0,d 1,d 2,d 3,d 4,d 5⟩) (fun j h=>let d:=(w j h).2
    ⟨d 0,d 1,d 2,d 3,d 4,d 5,d 6,d 7,d 8,d 9,d 10,d 11⟩) x J y K L
  exact zM (dA h) fun z=> by simpa [← qh] using z.2
 exact ⟨⟨fun t m =>
  let ⟨s,k,d⟩:=zq (zo _ (by omega) v) m
  zM (a t m s k d) fun x=>⟨⟨x.1,mem_union_left s x.2⟩,rfl⟩,a⟩,
  fun j h=>⟨(w j h).2 0,(w j h).2 2,(w j h).2 5⟩⟩

private theorem rC m S (z : 0 < m + 5) : let v r := R m S 0 (zh (m + 5) 0 r z)
 (∀ {w : Fin 3 → _} {g u}, O g.1 → (∀ a, q9 (I g) (w a) = w a + u) → zE (w 1 - w 0) (w 2 -
   w 0) ≠ 0 →
  g = (1, -u)) ∧ (∀ g, O g → (∀ a, 0 < g a a) → g 2 1 = 0 ∧ g 0 2 = 0 ∧ g 1 0 = 0 → g = 1) ∧
  D ![v 0, v 1, v 2, v 5] ≠ 0 ∧ Continuous (R m S) ∧ ∀ {a b} l (_ : l ≤ m + 5),
   (∀ j (_ : j < l), a ⟨j, by omega⟩ = b ⟨j, by omega⟩) → P m S a l = P m S b l := by
 refine ⟨fun {w g u} b h n => ?_,fun g o d c => ?_,?_,continuous_pi fun v => ?_,fun l c h => ?_⟩
 · have e x : mL b x=E g.1 x:=rfl; have l:=(pR n (mL b) (t:=mL b u+g.2) fun a=> by
    simpa [e,q9,E,mulVec_add,add_assoc] using (congrArg (q9 g) (h a)).symm.trans (sV b _ 0).2.1)
   have f:=l.resolve_right fun q=> by linarith [((det_toLpLin 2 _).trans b.2).symm.trans q.1]
   have d : E g.1 u+g.2=0:= by simpa [e,E] using f 0
   have k a : E g.1 a=a:= by simpa [d,e] using f a
   refine Prod.ext ?_ (eq_neg_of_add_eq_zero_right (k u▸d)); ext i j; simpa [E,
    mulVec,dotProduct,one_apply,PiLp.single_apply] using congrArg (·.ofLp i) (k (.single j 1))
 · have r i j : ∑ k,g i k*g j k=if i=j then 1 else 0:= by
    simpa [mul_apply,one_apply] using congr_fun₂ o.1 i j
   have u : g 0 1=0∧g 1 2=0∧g 2 0=0 :=
    ⟨(show _∨_ by simpa [sum_univ_three,c] using r 0 1).resolve_right (d 1).ne',
     (by simpa [sum_univ_three,c] using r 1 2 : _∨_).resolve_right (d 2).ne',
     (by simpa [sum_univ_three,c] using r 0 2 : _∨_).resolve_left (d 0).ne'⟩
   ext a j; have:=r a a; have p:=d a; fin_cases a <;> fin_cases j <;>
    simp [sum_univ_three,c,u] at this p ⊢ <;> nlinarith
 · have a r (g : r<6:= by omega) : R m S 0 (zh _ 0 r z)=B ⟨r,g⟩+pP m S 0 :=
    (rB z g).trans (by simp [pX,qc,E])
   dsimp only [D]; rw [ql,det_fin_three]; simp only [cons_val_succ,cons_val_zero,cons_val_one,
    cons_val_two,tail_cons,head_cons,a 0,a 1,a 2,a 5,zZ,zD,of_apply,
    add_sub_add_right_eq_sub,PiLp.sub_apply,isValue]; norm_num [cons_val_two]
 · have p:=(pO m S (k:=v.1/6) (by omega)).2.2.1.continuous
   have c : Continuous fun s : Fin (m+5) → ℝ=>s ⟨v.1/6,by omega⟩:=continuous_apply _
   refine (cE.continuous.comp ((p.fst.matrix_mul continuous_const).prodMk ?_)).add
    ((cE.continuous.comp (p.fst.prodMk continuous_const)).add p.snd)
   by_cases r : v.1%6<3; · exact (funext fun _=>(if_pos r).symm)▸continuous_const
   exact (funext fun _=>(if_neg r).symm)▸(cE.continuous.comp ((q7.1.continuous.comp c).prodMk
    continuous_const)).add (q7.2.1.continuous.comp c)
 · induction l with | zero=>rfl | succ l i =>
   simp [P,show l<m+5 by omega,i (by omega) fun j _=>h j (by omega),h l (by omega)]

private theorem qq {m S} (qg : 0 < m + 5) {y z : Fin (m + 5) → ℝ} (n : ∀ k, -1 / 3 < z k) {qh}
 {q : ℕ → EuclideanRealizations qh (R m S y)} {zX : ℕ → Fin 3 → _} (o : qh = zm _ qg)
 (i : ∀ v, Tendsto (fun n => (q n).1 v) atTop (nhds (R m S z v)))
 (f : ∀ n (a : Fin 3), (q n).1 (zh _ 0 a qg) = R m S 0 (zh _ 0 a qg))
 (u : ∀ k ≤ m + 5, ∀ a, R m S y (zh _ k a.1 qg) = q9 (P m S y k) (zX k a))
 (v : ∀ k ≤ m + 5, ∀ a, R m S z (zh _ k a.1 qg) = q9 (P m S z k) (zX k a))
 (t : ∀ k < m + 5, ∀ a, zX k a = R m S 0 (zh _ k a.1 qg))
 (j : ∀ k < m + 5, let c a b := R m S y (zh _ a b qg); let u := c k; let w := c (k + 1)
  D ![u 4, u 3, u 5, w 0] ≠ 0 ∧ D ![w 0, u 3, u 5, w 2] ≠ 0 ∧ D ![w 0, w 2, u 5, w 1] ≠ 0)
 (k) (e : k ≤ m + 5) : ∃ s, Tendsto s atTop (nhds z) ∧ ∀ᶠ n in atTop,
  (∀ j < k, ∀ r < 6, (q n).1 (zh _ j r qg) = R m S (s n) (zh _ j r qg)) ∧
  ∀ a, q9 (I (P m S (s n) k)) ((q n).1 (zh _ k a.1 qg)) = zX k a := by
 let C j r:=zh (m+5) j r qg; let p:=R m S y; let O s j:=q9 (I (P m S s j))
 have ⟨b,_,h⟩:=q8; have M s j (h : j ≤ m+5:= by omega):=(pO m S h).2.1 s
 have ko s j (h : j ≤ m+5:= by omega):=sM (M s j) (qd (pX m j))
 have pc j (h : j ≤ m+5:= by omega) : Continuous (P m S · j):=(pO m S h).2.2.1.continuous
 have iv {g : _ → Matrix _ _ ℝ×_} (d : Continuous g) {s : ℕ → _} {x u} (b : Tendsto s atTop
  (nhds z)) (a : Tendsto x atTop (nhds u)) : Tendsto (fun n=>q9 (I (g (s n))) (x n)) atTop
  (nhds (q9 (I (g z)) u)):= by
  have f : Continuous fun p : (_×_)×_=>q9 (I p.1) p.2 := .congr (cE.continuous.comp
   (continuous_fst.fst.matrix_transpose.prodMk (continuous_snd.sub continuous_fst.snd))) fun _ =>
   by change E _ _=_; simp [q9,I,E,sub_eq_add_neg,mulVec_add,mulVec_neg]; rfl
  exact ((f.tendsto (g z,u)).comp (((d.tendsto z).comp b).prodMk_nhds a)).congr fun _=>rfl
 have rk n:=(zs (by omega) qg dist dist_self dist_comm p (q n).1).1
  (o▸(q n).2); induction k with | zero=>exact ⟨fun _=>z,tendsto_const_nhds,.of_forall
  fun n=>⟨by omega,fun a=> by simp [t 0 qg,P,q9,I,E,f n a]⟩⟩ | succ k c =>
 have g:=pc k; obtain ⟨s,G,r⟩:=c (by omega); have l : k<m+5:= by omega
 have c : Continuous (K m S · k):=(g.fst.matrix_mul continuous_const).prodMk
  ((cE.continuous.comp (g.fst.prodMk continuous_const)).add g.snd)
 let J n (r : Fin 6):=q9 (I (K m S (s n) k)) ((q n).1 (C k r.1))
 obtain ⟨a,zY,d⟩:=h _ (n ⟨k,l⟩) J (tendsto_pi_nhds.2 fun r=> by
   simpa only [C,rV z l r.2,(sV (g:=K _ _ _ _) (ko _ k) _ 0).1] using iv c G (i (C k r.1)))
  (r.mono fun n ⟨_,h⟩=>⟨fun r c=> by
    dsimp only [J]; rw [← (sV (g:=K _ _ _ _) (ko (s n) k) (B r) 0).1]; congr 1
    simpa [t k l,C,rB l r.2,K,q9,E,mulVec_add,add_assoc] using
     (sV (g:=P m S _ k) (M _ k) _ 0).2.1.symm.trans (congrArg (q9 (P m S _ k)) (h ⟨r.1,c⟩)),
   fun a c h=> by
    simpa only [J,(sV (g:=I (K _ _ _ _)) (sT (ko _ k)) _ _).2.2,p,C,rV y l a.2,rV y l c.2,
     (sV (g:=K _ _ _ _) (ko y k) _ _).2.2,b _ a c h]
     using (rk n k l).1 a c (Fin.ne_of_val_ne h.1) h.2.1 h.2.2⟩)
 let g n:=update (s n) ⟨k,l⟩ (a n); have zD : Tendsto g _ (nhds z):=tendsto_pi_nhds.2 fun j =>
  if o : j=⟨k,l⟩ then by simpa [o,g] using zY else by simpa [g,o] using tendsto_pi_nhds.1 G j
 have zS n c (h : c ≤ k:= by omega) : K m S (g n) c=K m S (s n) c:= by simp only [K]; rw [(rC m S
  qg).2.2.2.2 c (by omega) fun j x=>update_of_ne (Fin.ne_of_val_ne (by dsimp; omega)) _ _]
 have zE : ∀ᶠ n in atTop,∀ j<k+1,∀ r<6,(q n).1 (C j r)=R m S (g n) (C j r) :=
  (r.and d).mono fun n ⟨⟨c,_⟩,b⟩ j _ r f=> by
   rcases lt_or_eq_of_le (by omega : j ≤ k) with h|rfl
   · dsimp only [C,g]; rw [c j h r f,rV _ (h.trans l) f,rV _ (h.trans l) f,zS n j,
      update_of_ne (Fin.ne_of_val_ne h.ne)]
   rw [rV _ l f,zS n j]; simp [g,← b,J,(sV (g:=K _ _ _ _) (ko _ j) _ 0).2.1]
 let x n v:=O (g n) (k+1) ((q n).1 v); let w:=O y (k+1)∘p; let F:=C (k+1)
 have qc s a:=(sV (g:=P m S s (k+1)) (M s _) a 0).1; let L u := ∀ᶠ n in atTop,x n u=w u
 have zU a : w (F a.1)=zX (k+1) a:= by simp [w,p,O,F,C,u _ e a,qc]
 have t r (f : 3 ≤ r:= by omega) (a : r<6:= by omega) : L (C k r):=zE.mono fun n b=> by
  simp only [x,w,O,p,comp_def,C,b k (by omega) r a]; rw [rH (g n) l f a,qc,rH y l f a,qc]
 have N {a : Fin 3} {u : Fin 3 → _} (c : D ![p (u 0),p (u 1),p (u 2),p (F a)]≠0) (j : L (u 0))
  (B : L (u 1)) (G : L (u 2)) (d : ∀ n,let e b:=(dist ((q n).1 (F a)) ((q n).1 (u b)) =
   dist (p (F a)) (p (u b))); e 0∧e 1∧e 2) : L (F a):= by
  have h:=iv (pc (k+1)) zD (i (F a)); rw [v _ e a,qc,← zU a] at h
  refine tS (a:=w (u 0)) (b:=w (u 1)) (c:=w (u 2)) (by
    rw [show ![_,_,_,_]=fun i=>q9 (I (P m S y (k+1))) (![p (u 0),p (u 1),p (u 2),p (F a)]
     i) from funext fun i=> by fin_cases i <;> rfl]; dsimp only [q9,I]
    rwa [dM,det_transpose,(M y _).2,one_mul]) h tendsto_const_nhds tendsto_const_nhds
   ((j.and (B.and G)).mono fun n ⟨j,B,G⟩=> by
    have f s u r:=(sV (g:=I (P m S s (k+1))) (sT (M s _)) u r).2.2
    have o {b} (i : x n b=w b) r : dist (x n (F a)) (w b)=dist (w (F a)) (w b) :=
     (congrArg (dist _) i.symm).trans ((f (g n) _ _).trans (Eq.trans r (f y _ _).symm))
    exact ⟨o j (d n).1,o B (d n).2.1,o G (d n).2.2⟩)
 have ⟨j,f,h⟩:=j k l; have qh n:=(rk n k l).2
 have o:=N (a:=0) (u := ![_,_,_]) j (t 4) (t 3) (t 5) fun n =>
  ⟨(qh n).1,(qh n).2.1,(qh n).2.2.1⟩
 have B:=N (a:=2) (u := ![_,_,_]) f o (t 3) (t 5) fun n =>
  let c:=(qh n).2.2.2; ⟨c.1,c.2.1,c.2.2.1⟩
 exact ⟨g,zD,(zE.and (o.and ((N (a:=1) (u := ![_,_,_]) h o B (t 5) fun n =>
  (qh n).2.2.2.2.2.2).and B))).mono fun _ ⟨a,e,d,b⟩ =>
   ⟨a,fun j=>(by fin_cases j; exacts [e,d,b] : x _ _=_).trans (zU j)⟩⟩

private theorem sP d (h : d = 1) {S} (t : 500 ≤ S) (k : mN (d + 1) S) {e} (o : 0 < e) :
  let D := zm (d + 6) (by omega); ∃ u : UnitSphere d, ∃ p f, zN D p u f ∧ (∀ z v,
   dist ((f z).1 v) (R (d + 1) S 0 v) < e) ∧
   ∀ z (v : Fin (6 * (d + 6))), v.1 < 3 ∨ 6 * (d + 5) + 3 ≤ v.1 → (f z).1 v = p v := by
 intro D; let m:=d+1; let F:=m+5; have ⟨bd,bi,_⟩:=q8; have qg : 0<F:= by omega
 have ⟨gt,go,c,rc,pq⟩:=rC m S qg; have qc := @rV m S; have i : 0<S:= by linarith
 have M s k (h : k ≤ F:= by omega):=(pO m S h).2.1 s; have hh := @rH m S; have su := @qq m S qg
 have ko s j (h : j ≤ F:= by omega) : O (K m S s j).1:=sM (M s j) (qd (pX m j))
 have e s (a : Fin 3) : R m S s (zh F 0 a qg)=R m S 0 (zh F 0 a qg):= by
  rw [rV _ qg,rB qg]; simp [K,P,q9,E,zY,a.2]
 have ck s k (h : k<F) (a : Fin 3) : R m S s (zh F k a qg) =
  q9 (P m S s k) (R m S 0 (zh F k a qg)):= by
  rw [rV _ h,rB h]; ext; simp [K,zY,a.2,q9,E,mulVec_add,add_assoc]
 have vk (a : Fin 3) : zh F F a qg=zh F 0 a qg:= by ext; simp [zh]
 have vm (v : Fin (6*F)) : zh F (v.1/6) (v.1%6) qg=v:= by
  ext; simp [zh,Nat.mod_eq_of_lt (by omega : v.1/6<F)]; omega
 obtain ⟨n,u,w⟩:=lN (m:=m) (by omega) t; have rk {p x : _ → EuclideanSpace ℝ (Fin 3)} :=
  zs (by omega) qg dist dist_self dist_comm p x
 rw [show D=zm F qg from rfl]; generalize hT : zm F qg=O at rk w ⊢
 generalize R m S=R at c rc qc hh e ck su w ⊢
 generalize zh F=D at c qc hh e ck su vk vm w rk
 let C j r:=D j r qg; let J (a : Fin 3):=C 0 a.1; let G:=R 0; let zU:=C 0 5
 let s:=pF (G (J 0)) (G (J 1)) (G (J 2))
 have y : zE (G (J 1) - G (J 0)) (G (J 2) - G (J 0))≠0:=fun z=>c ((zJ _).trans (by
  dsimp only [G,J,C,val_zero,val_one,val_two] at z; simp [z]))
 have q : 0<dist (s (G zU)) (G zU)/2:=half_pos (dist_pos.2 fun a=>c ((zJ _).trans (by
  rw [pA,sub_eq_self,smul_eq_zero,div_eq_zero_iff,mul_eq_zero] at a
  exact ((a.resolve_right y).resolve_right (by simp [y])).resolve_left two_ne_zero)))
 obtain ⟨a,b,B⟩:=Metric.eventually_nhds_iff.1 ((((rc.tendsto 0).comp
  (lE.map_zero▸lE.continuous.tendsto 0)).eventually (ball_mem_nhds G
   (lt_min o (lt_min u q)))).and (eventually_all.2 fun j =>
  (((mP j j).continuous.comp (((pO m S le_rfl).2.2.1.continuous).fst.comp lE.continuous)).tendsto
   0).eventually (Ioi_mem_nhds (a:=0) (by simp [comp_def,map_zero,(pO m S le_rfl).1,mP]))))
 let z:=min a (1/3); obtain ⟨c,g,j,l,q,r⟩:=l1 m S
 obtain ⟨_,_,a,_,_,b,zY,v⟩:=ze (by omega) (qh m S) (N m S) z
  (lt_min b (by norm_num)) c.contDiffOn g.contDiffOn j l q (lD m i) (r i).1 (k i)
 let x:=a/2; let t : Matrix (Fin 3) (Fin 3) ℝ×_:=(1,zD 0 0 (-(x^2)))
 obtain ⟨_,⟨zS⟩⟩:=v x (half_pos b) (half_lt_self b); have k {q} (f : q∈ball (0,0) z) :
  P m S (lE q) F=t↔qh m S q = -(x^2)∧N m S q=0 :=
  ⟨fun h=>⟨by simp [qh,F,m,h,t,zD],by ext i; fin_cases i <;> simp [N,F,m,h,t,zD]⟩,
   fun ⟨a,b⟩=> by have w:=congrFun b; have e:=go _ (M _ F) (B (f.trans_le
    (min_le_left _ _))).2 ⟨w 0,w 1,w 2⟩; exact Prod.ext e (by
     ext i; fin_cases i; exacts [w 3,w 4,by simpa [qh,F,m,e,t,zD] using a])⟩
 let u : UnitSphere d:=⟨.single 0 1,by simp [UnitSphere]⟩; let L z:=lE (zS.symm z).1
 let p:=R (L u); let zX k (a : Fin 3):=if k<F then G (C k a.1) else G (J a)+zD 0 0 (x^2)
 have j b : (zS.symm b).1∈ball (0,0) z:=zY _ _ (zS.symm b).2.1.le (zS.symm b).2.2.1.le
 have l z : P m S (L z) F=t:=(k (j z)).2 (zS.symm z).2.2.2
 have c z k (h : k ≤ F) a : R (L z) (C k a.1)=q9 (P m S (L z) k) (zX k a):= by
  by_cases o : k<F; · simpa only [zX,if_pos o] using ck (L z) k o a
  obtain rfl : k=F:= by omega
  ext b; fin_cases b <;> simp [zX,J,C,vk a,e (L z) a,l z,t,q9,E,zD,vecHead,vecTail,G]
 let f (z : UnitSphere d) : EuclideanRealizations O p:=⟨R (L z),rk.2 fun j h =>
   ⟨fun a b e n v=>let g w:=((congrArg₂ dist (qc (L w) h a.2) (qc (L w) h b.2)).trans
      ((sV (g:=K m S (L w) j) (ko (L w) j) _ _).2.2)).trans (bd _ a b ⟨Fin.val_ne_of_ne e,n,v⟩)
     (g z).trans (g u).symm,by
    have b {x v a r} (k : ∀ w,R (L w) x=q9 (P m S (L w) (j+1)) a) (n : ∀ w,R (L w) v =
     q9 (P m S (L w) (j+1)) r) : dist (R (L z) x) (R (L z) v)=dist (p x) (p v) :=
     let o w:=(congrArg₂ dist (k w) (n w)).trans
      (sV (g:=P m S (L w) (j+1)) (M (L w) (j+1)) a r).2.2; (o z).trans (o u).symm
    have l a:=(c · (j+1) h a); have q r (k : 3 ≤ r:= by omega) (v : r<6:= by omega) w :=
     hh (L w) (r:=r) h k v
    exact ⟨b (l 0) (q 4),b (l 0) (q 3),b (l 0) (q 5),b (l 2) (l 0),b (l 2) (q 3),
     b (l 2) (q 5),b (l 1) (l 0),b (l 1) (l 2),b (l 1) (q 5)⟩⟩⟩
 have B z v:=(dist_le_pi_dist (f z).1 G v).trans_lt (B ((j z).trans_le (min_le_left _ _))).1
 have w z:=w _ fun v=>(B z v).trans_le ((min_le_right _ _).trans (min_le_left _ _))
 refine ⟨u,p,f,⟨(rc.comp (lE.continuous.comp (by fun_prop))).subtype_mk _,rfl,
  fun z=>(w z).1,fun g a b d=> by
   obtain ⟨l,o⟩:=iL g; have d v:=(o _).symm.trans (d v)
   have n:=(pR (a:=G∘J) (t:=g 0) y l fun c=> by
    simpa only [comp_def,f,J,C,e (L a) c,e (L b) c] using d (J c)).resolve_right
    fun ⟨_,o⟩=> by
     have c w:=(B w zU).trans_le ((min_le_right _ _).trans (min_le_right _ _))
     have e : dist ((f b).1 zU) (s (G zU))=dist ((f a).1 zU) (G zU):= by
      rw [← d,o]; exact s.dist_eq _ _
     linarith [c a,c b,e,dist_triangle_left (s (G zU)) (G zU) ((f b).1 zU)]
   exact zS.symm.injective (Subtype.ext (lE.injective (funext fun ⟨j,h⟩=> by
    induction j using Nat.strong_induction_on with | h j k=>exact bi _ _ (by
     have q:=congrArg (q9 (I (K m S (L b) j))) ((n _).symm.trans (d (C j 5))); dsimp only [f] at q
     rwa [qc _ h,qc _ h,show K m S (L a) j=K m S (L b) j by dsimp [K]; rw [pq j h.le fun i c =>
      k i c (by omega)],(sV (g:=K _ _ _ _) (ko _ j) _ 0).1,(sV (g:=K _ _ _ _) (ko _ j) _ 0).1]
      at q)))),fun z a b => ?_⟩,fun z v=>(B z v).trans_le (min_le_left _ _),fun z v h=> by
   rw [← vm v]; dsimp only [f,p]; rcases h with h | h
   · rw [show v.1/6=0 by omega]; exact (e _ ⟨_,by omega⟩).trans (e _ ⟨_,by omega⟩).symm
   rw [show v.1/6=d+5 by omega,hh (L z) (by omega),hh (L u) (by omega),l,l]⟩
 obtain ⟨q,a,r⟩:=gS (i:=J) (by simpa only [f,J,C,e (L z)] using y) b fun n c=> by
  simpa only [f,p,J,C,e (L z),e (L u)] using (rk.1 (a n).2 0 qg).1 ⟨c.1,by omega⟩
   ⟨(c+1).1,by omega⟩ (by fin_cases c <;> simp) (by dsimp; omega) (by dsimp; omega)
 have qc:=max_lt_iff.1 (Prod.dist_eq.symm.trans_lt ((j z).trans_le (min_le_right _ _)))
 have g n c:=((r n).1 c).trans (e (L z) c); obtain ⟨s,o,a⟩:=su (fun k=> by
   rw [neg_div]; refine neg_lt_of_abs_lt (show |Sum.elim _ _ (finSumFinEquiv.symm k)| < _ from ?_)
   rcases finSumFinEquiv.symm k with a | a
   · exact (Real.dist_0_eq_abs _).symm.trans_lt ((dist_le_pi_dist _ 0 a).trans_lt qc.1)
   exact (Real.dist_0_eq_abs _).symm.trans_lt ((dist_le_pi_dist _ 0 a).trans_lt qc.2))
  hT.symm (tP a) g (c u) (c z) (fun _ h _=>if_pos h) (w u).2 F le_rfl
 have c:=lE.symm_apply_apply _▸(lE.symm.continuous.tendsto _).comp o
 filter_upwards [a,c.fst_nhds.norm.eventually (gt_mem_nhds (zS.symm z).2.1),
  c.snd_nhds.norm.eventually (gt_mem_nhds (zS.symm z).2.2.1)] with n ⟨p,u⟩ h e
 have d:=gt (w:=G∘J) (M (s n) F) (fun a=> by simpa [zX,vk a,J,C,g n a] using u a) y
 refine ⟨zS ⟨_,h,e,(k (zY _ _ h.le e.le)).1 (by
  rw [Prod.mk.eta,Function.comp_apply,lE.apply_symm_apply,d]
  exact Prod.ext rfl (by ext i; fin_cases i <;> simp [zD,t]))⟩,?_⟩
 exact let ⟨g,d,b,r⟩:=(r n).2; ⟨g,d,b,fun v=>(r v).trans (by
  rw [← vm v,p _ (by omega) _ (by omega)]; exact congrFun (congrArg R (by simp [L])) _)⟩

theorem euclidean_nonsingular_loop_polyhedron :
    ∃ (faces : Finset (Finset (Fin 42))) (p : Fin 42 → EuclideanSpace ℝ (Fin 3)),
      IsClosedSimplicialSurface faces ∧
      Nonempty (EuclideanFlexSpace faces p ≃ₜ Circle) ∧
      PathConnectedSpace (EuclideanFlexSpace faces p) ∧
      Nontrivial (EuclideanFlexSpace faces p) ∧
      ¬ SimplyConnectedSpace (EuclideanFlexSpace faces p) ∧
      (∀ x ∈ EuclideanFlexSpace faces p, ∀ q : EuclideanRealizations faces p,
        Quotient.mk (euclideanIsomSetoid faces p) q = x → IsEuclideanNonsingular faces q.1) := by
 obtain ⟨S,e,c⟩:=lC 2; have:=z9 1; have:=(z8 1 le_rfl).connectedSpace
 obtain ⟨_,p,_,h,_⟩:=sP 1 rfl e c one_pos; obtain ⟨⟨i⟩,a⟩:=cp false (by omega) h _ rfl
 obtain ⟨c⟩:=z7; have:=za 1; have:=z8 1 le_rfl
 exact ⟨_,p,zo 7 (by omega) (by omega),⟨i.trans c⟩,
  i.symm.surjective.pathConnectedSpace i.symm.continuous,i.toEquiv.nontrivial,z5 (i.trans c) z4,a⟩

end

end Mathoverflow320420

/-- Affirmative solution to MathOverflow 320420: there exists a closed orientable triangulated
flexible polyhedron in Euclidean 3-space (a 42-vertex, 126-edge, 84-face genus-1 torus of seven
coupled rational Bricard bellows) whose configuration space modulo all Euclidean isometries is
homeomorphic to the circle `S^1` (hence path-connected, nontrivial, and not simply connected)
and contains no singular realizations. -/
theorem OMA.solution : type_of% @OMA.S_mo_320420.main :=
  let ⟨faces, p, hs, _, hpc, hnt, hnsc, hns⟩ :=
    Mathoverflow320420.euclidean_nonsingular_loop_polyhedron
  Or.inr ⟨42, faces, p, hs, hpc, hnt, hnsc, hns⟩
