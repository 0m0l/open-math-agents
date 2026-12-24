import OMAReductions.R_mo_362233_R1_H2_R1
import Mathlib
noncomputable section
namespace MGa
open OMA.S_mo_362233 Function Set
open scoped Manifold ContDiff
abbrev CS (X: Type) [TopologicalSpace X] (n: ℕ):={s: Simplex X n // Continuous s}
abbrev Ch (X: Type) [TopologicalSpace X] (n: ℕ):=CS X n →₀ ℚ
variable {X Y: Type} [TopologicalSpace X] [TopologicalSpace Y] {n: ℕ}
def sx (s: CS X n): Ch X n:=Finsupp.single s 1
def face (s: CS X (n+1)) (i: Fin (n+2)): CS X n:=
  ⟨s.1 ∘ stdSimplex.map i.succAbove,s.2.comp (stdSimplex.continuous_map _)⟩
def bd: Ch X (n+1) →ₗ[ℚ] Ch X n:=
  Finsupp.linearCombination ℚ fun s ↦
    ∑ i: Fin (n+2),(-1: ℚ) ^ i.val • sx (face s i)
def ev (c: Cochain X n): Ch X n →ₗ[ℚ] ℝ:=
  Finsupp.linearCombination ℚ fun s ↦ c s.1
def push (g: C(X,Y)): Ch X n →ₗ[ℚ] Ch Y n:=
  Finsupp.linearCombination ℚ fun s ↦ sx ⟨g ∘ s.1,g.continuous.comp s.2⟩
def pre (g: C(X,Y)) (c: Cochain Y n): Cochain X n:=fun s ↦ c (g ∘ s)
def ExactC (c: Cochain X (n+1)): Prop:=
  ∃ b: Cochain X n,∀ s,Continuous s → c s = delta b s
lemma sx_ext {V: Type*} [AddCommGroup V] [Module ℚ V] {f g: Ch X n →ₗ[ℚ] V}
    (h: ∀ s,f (sx s) = g (sx s)): f = g:=by
  refine Finsupp.lhom_ext fun s a ↦ ?_
  have e: Finsupp.single s a = a • sx s:=by simp [sx]
  rw [e,map_smul,map_smul,h]
@[simp] lemma bd_sx (s: CS X (n+1)):
    bd (sx s) = ∑ i: Fin (n+2),(-1: ℚ) ^ i.val • sx (face s i):=by
  unfold bd
  rw [show sx s = Finsupp.single s 1 from rfl,Finsupp.linearCombination_single,one_smul]
@[simp] lemma ev_sx (c: Cochain X n) (s: CS X n): ev c (sx s) = c s.1:=by
  simp [ev,sx]
@[simp] lemma push_sx (g: C(X,Y)) (s: CS X n):
    push g (sx s) = sx ⟨g ∘ s.1,g.continuous.comp s.2⟩:=by
  simp [push,sx]
lemma bd_push (g: C(X,Y)) (z: Ch X (n+1)): bd (push g z) = push g (bd z):=by
  suffices bd ∘ₗ push g = push g ∘ₗ (bd: Ch X (n+1) →ₗ[ℚ] Ch X n) from
    LinearMap.congr_fun this z
  apply sx_ext
  intro s
  simp only [LinearMap.comp_apply,bd_sx,push_sx,map_sum,map_smul]
  rfl
lemma ev_push (g: C(X,Y)) (c: Cochain Y n) (z: Ch X n):
    ev c (push g z) = ev (pre g c) z:=by
  suffices ev c ∘ₗ push g = ev (pre g c) from LinearMap.congr_fun this z
  apply sx_ext
  intro s
  rw [LinearMap.comp_apply,push_sx,ev_sx,ev_sx]
  rfl
lemma ev_bd (b: Cochain X n) (z: Ch X (n+1)): ev b (bd z) = ev (delta b) z:=by
  suffices ev b ∘ₗ bd = ev (delta b) from LinearMap.congr_fun this z
  apply sx_ext
  intro s
  simp [Rat.smul_def,delta,face]
lemma ev_onto (f: Ch X n →ₗ[ℚ] ℝ): ∃ c,ev c = f:=by
  classical
  refine ⟨fun s ↦ if hs: Continuous s then f (sx ⟨s,hs⟩) else 0,sx_ext fun s ↦ ?_⟩
  rw [ev_sx,dif_pos s.2]
lemma exact_iff (c: Cochain X (n+1)):
    ExactC c ↔ ∀ z,bd z = 0 → ev c z = 0:=by
  constructor
  · rintro ⟨b,hb⟩ z hz
    have e: ev c = ev (delta b):=sx_ext fun s ↦ by rw [ev_sx,ev_sx,hb _ s.2]
    rw [e,← ev_bd,hz,map_zero]
  · intro h
    let g:=bd (X:=X) (n:=n)
    obtain ⟨s,hs⟩:=g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict
    obtain ⟨t,ht⟩:=(ev c ∘ₗ s).exists_extend
    obtain ⟨b,hb⟩:=ev_onto t
    refine ⟨b,fun σ hσ ↦ ?_⟩
    let z:=sx (n:=n+1) (X:=X) ⟨σ,hσ⟩
    have h₁: t (g z) = ev c (s (g.rangeRestrict z)):=
      LinearMap.congr_fun ht (g.rangeRestrict z)
    have h₂: g (s (g.rangeRestrict z)) = g z:=
      congrArg Subtype.val (LinearMap.congr_fun hs (g.rangeRestrict z))
    have h₃:=h (s (g.rangeRestrict z) - z) (by rw [map_sub]; exact sub_eq_zero.mpr h₂)
    rw [map_sub,sub_eq_zero] at h₃
    have h₄: ev c z = ev b (bd z):=h₃.symm.trans (h₁.symm.trans (by rw [hb]))
    rw [ev_bd] at h₄
    unfold z at h₄
    rwa [ev_sx,ev_sx] at h₄
lemma cocycle_iff (c: Cochain X n):
    Cocycle c ↔ ∀ z,ev c (bd z) = 0:=by
  constructor
  · intro h z
    have e: ev (delta c) = 0:=sx_ext fun s ↦ by
      rw [ev_sx]; exact h _ s.2
    rw [ev_bd,e]; rfl
  · intro h s hs
    have hn:=h (sx ⟨s,hs⟩)
    rwa [ev_bd,ev_sx] at hn
lemma cocycle_pre (g: C(X,Y)) (c: Cochain Y n) (hc: Cocycle c):
    Cocycle (pre g c):=by
  rw [cocycle_iff] at hc ⊢
  intro z
  rw [← ev_push,← bd_push,hc]
lemma sep {V: Type*} [AddCommGroup V] [Module ℚ V] (p: Submodule ℚ V) {v: V}
    (hv: v ∉ p): ∃ f: V →ₗ[ℚ] ℝ,f v ≠ 0 ∧ ∀ w ∈ p,f w = 0:=by
  obtain ⟨a,ha,hb⟩:=Submodule.exists_le_ker_of_notMem hv
  let f: V →ₗ[ℚ] ℝ:=(Algebra.linearMap ℚ ℝ) ∘ₗ a
  refine ⟨f,?_,fun w hw ↦ ?_⟩
  · change (a v: ℝ) ≠ 0
    exact_mod_cast ha
  · have h: a w = 0:=hb hw
    simp [f,h]
theorem span_detection (T: Set (Ch X n)) (v: Ch X n):
    v ∈ LinearMap.range bd ⊔ Submodule.span ℚ T ↔
      ∀ c,Cocycle c → (∀ z ∈ T,ev c z = 0) → ev c v = 0:=by
  constructor
  · intro hv c hc h
    have le: LinearMap.range bd ⊔ Submodule.span ℚ T ≤ (ev c).ker:=
      sup_le (by rintro _ ⟨w,rfl⟩; exact (cocycle_iff c).1 hc w)
        (Submodule.span_le.2 fun z hz ↦ h z hz)
    exact le hv
  · intro h
    by_contra hv
    obtain ⟨f,hf,hp⟩:=sep _ hv
    obtain ⟨c,rfl⟩:=ev_onto f
    exact hf (h c ((cocycle_iff c).2 fun z ↦ hp _ (Submodule.mem_sup_left ⟨z,rfl⟩))
      fun z hz ↦ hp _ (Submodule.mem_sup_right (Submodule.subset_span hz)))
theorem bd_detection (v: Ch X n):
    (∃ w,bd w = v) ↔ ∀ c,Cocycle c → ev c v = 0:=by
  have h:=span_detection ∅ v
  simpa [LinearMap.mem_range] using h
lemma clear_rat {V: Type*} [AddCommGroup V] [Module ℚ V] {T: Set V} {v: V}
    (h: v ∈ Submodule.span ℚ T): ∃ m: ℕ,0 < m ∧ m • v ∈ AddSubgroup.closure T:=by
  induction h using Submodule.span_induction with
  | mem x hx => exact ⟨1,one_pos,by simpa using AddSubgroup.subset_closure hx⟩
  | zero => exact ⟨1,one_pos,by simp⟩
  | add x y _ _ h₁ h₂ =>
    obtain ⟨a,ha,hx⟩:=h₁
    obtain ⟨b,hb,hy⟩:=h₂
    refine ⟨a*b,Nat.mul_pos ha hb,?_⟩
    rw [smul_add,mul_comm,mul_smul,mul_comm b a,mul_smul]
    exact add_mem ((AddSubgroup.closure T).nsmul_mem hx b)
      ((AddSubgroup.closure T).nsmul_mem hy a)
  | smul q x _ h =>
    obtain ⟨a,ha,hx⟩:=h
    refine ⟨a*q.den,Nat.mul_pos ha q.den_pos,?_⟩
    have e: q.den • (q • x) = q.num • x:=by
      rw [← Nat.cast_smul_eq_nsmul ℚ,← mul_smul,Rat.den_mul_eq_num,Int.cast_smul_eq_zsmul]
    rw [mul_smul,e,smul_comm]
    exact (AddSubgroup.closure T).zsmul_mem hx _
theorem integer_detection (T: Set (Ch X n)) (v: Ch X n)
    (h: ∀ c,Cocycle c → (∀ z ∈ T,ev c z = 0) → ev c v = 0):
    ∃ m: ℕ,0 < m ∧ ∃ w,m • v - bd w ∈ AddSubgroup.closure T:=by
  obtain ⟨_,⟨u,rfl⟩,z,hz,rfl⟩:=Submodule.mem_sup.1 ((span_detection T v).2 h)
  obtain ⟨m,hm,he⟩:=clear_rat hz
  exact ⟨m,hm,m • u,by rwa [smul_add,map_nsmul,add_sub_cancel_left]⟩
end MGa
end
namespace MTo
open OMA.S_mo_362233
variable {X: Type}
noncomputable def pl {m n: ℕ} (s: Simplex X n) (f: Fin (m+1) → Fin (n+1)): Simplex X m:=
  s ∘ stdSimplex.map f
lemma pl_pl {l m n: ℕ} (s: Simplex X n) (f: Fin (m+1) → Fin (n+1))
    (e: Fin (l+1) → Fin (m+1)): pl (pl s f) e = pl s (f ∘ e):=by
  funext x
  simp only [pl,Function.comp_apply]
  rw [← stdSimplex.map_comp_apply]
def fr (p q: ℕ) (i: Fin (p+1)): Fin (p + q+1):=⟨i,by omega⟩
def bk (p q: ℕ) (i: Fin (q+1)): Fin (p + q+1):=⟨p + i,by omega⟩
noncomputable def cup {p q: ℕ} (u: Cochain X p) (v: Cochain X q): Cochain X (p + q):=
  fun s => u (pl s (fr p q)) * v (pl s (bk p q))
lemma sum_split (p q: ℕ) (F: ℕ → ℝ):
    ∑ i: Fin (p + q+1 + 1),F i = ∑ i: Fin (p+1),F i + ∑ j: Fin (q+1),F (p+1 + j):=by
  rw [Fin.sum_univ_eq_sum_range,Fin.sum_univ_eq_sum_range,
    Fin.sum_univ_eq_sum_range (fun j => F (p+1 + j)),← Finset.sum_range_add]
  congr 2; omega
theorem delta_cup {p q: ℕ} (u: Cochain X p) (v: Cochain X q) (s: Simplex X (p + q+1)):
    delta (cup u v) s =
      delta u (pl s fun i: Fin (p+1 + 1) => ⟨i,by omega⟩) *
          v (pl s fun i: Fin (q+1) => ⟨p+1 + i,by omega⟩) +
        (-1) ^ p * (u (pl s fun i: Fin (p+1) => ⟨i,by omega⟩) *
          delta v (pl s fun i: Fin (q+1 + 1) => ⟨p + i,by omega⟩)):=by
  have key: ∀ i: Fin (p + q+1 + 1),(-1: ℝ) ^ i.val * cup u v (s ∘ stdSimplex.map i.succAbove)
      = if i.val < p+1 then (-1) ^ i.val *
          (u (pl s fun j: Fin (p+1) => i.succAbove (fr p q j)) *
            v (pl s fun j: Fin (q+1) => ⟨p+1 + j,by omega⟩))
        else (-1) ^ i.val * (u (pl s fun j: Fin (p+1) => ⟨j,by omega⟩) *
            v (pl s fun j: Fin (q+1) => i.succAbove (bk p q j))):=by
    intro i
    change _ * (u (pl (pl s i.succAbove) _) * v (pl (pl s i.succAbove) _)) = _
    rw [pl_pl,pl_pl]
    split_ifs with h
    · congr 4
      funext j
      apply Fin.ext
      simp only [Function.comp_apply,Fin.succAbove,bk,Fin.lt_def,Fin.val_castSucc]
      split_ifs with h1
      · omega
      · simp only [Fin.val_succ]; omega
    · congr 4
      funext j
      apply Fin.ext
      simp only [Function.comp_apply,Fin.succAbove,fr,Fin.lt_def,Fin.val_castSucc]
      split_ifs with h1
      · rfl
      · omega
  let T: ℕ → ℝ:=fun i => if h: i < p + q+1 + 1 then
    (-1: ℝ) ^ i * cup u v (s ∘ stdSimplex.map (Fin.succAbove ⟨i,h⟩)) else 0
  have e1: delta (cup u v) s = ∑ i: Fin (p + q+1 + 1),T i:=by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [T,dif_pos i.2]
  have e2: delta u (pl s fun i: Fin (p+1 + 1) => ⟨i,by omega⟩) = ∑ i: Fin (p+1),
      (-1: ℝ) ^ i.val * u (pl s fun j: Fin (p+1) =>
        Fin.succAbove (⟨i,by omega⟩: Fin (p + q+1 + 1)) (fr p q j)) +
      (-1) ^ (p+1) * u (pl s fun j: Fin (p+1) => ⟨j,by omega⟩):=by
    rw [delta,Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      change _ * u (pl (pl s _) _) = _
      rw [pl_pl]
      refine congrArg (fun f => _ * u (pl s f)) (funext fun j => Fin.ext ?_)
      simp only [Function.comp_apply,Fin.succAbove,fr,Fin.lt_def,Fin.val_castSucc]
      split_ifs <;> simp
    · change _ * u (pl (pl s _) _) = _
      rw [pl_pl]
      refine congrArg (fun f => _ * u (pl s f)) (funext fun j => Fin.ext ?_)
      simp
  have e3: delta v (pl s fun i: Fin (q+1 + 1) => ⟨p + i,by omega⟩) =
      v (pl s fun j: Fin (q+1) => ⟨p+1 + j,by omega⟩) + ∑ i: Fin (q+1),
      (-1: ℝ) ^ (i.val+1) * v (pl s fun j: Fin (q+1) =>
        Fin.succAbove (⟨p+1 + i,by omega⟩: Fin (p + q+1 + 1)) (bk p q j)):=by
    rw [delta,Fin.sum_univ_succ]
    congr 1
    · change _ * v (pl (pl s _) _) = _
      rw [pl_pl]
      simp only [Fin.val_zero,pow_zero,one_mul]
      congr 2
      funext j
      apply Fin.ext
      simp only [Function.comp_apply,Fin.succAbove_zero,Fin.val_succ]
      omega
    · refine Finset.sum_congr rfl fun i _ => ?_
      change _ * v (pl (pl s _) _) = _
      rw [pl_pl]
      congr 3
      funext j
      apply Fin.ext
      simp only [Function.comp_apply,Fin.succAbove,bk,Fin.lt_def,Fin.val_castSucc,Fin.val_succ]
      split_ifs <;> simp <;> omega
  rw [e1,sum_split,e2,e3,add_mul,mul_add,mul_add,Finset.sum_mul,Finset.mul_sum,
    Finset.mul_sum]
  have h1: ∑ i: Fin (p+1),T i = ∑ i: Fin (p+1),(-1: ℝ) ^ i.val *
      u (pl s fun j: Fin (p+1) =>
        Fin.succAbove (⟨i,by omega⟩: Fin (p + q+1 + 1)) (fr p q j)) *
      v (pl s fun j: Fin (q+1) => ⟨p+1 + j,by omega⟩):=by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi: i.val < p + q+1 + 1:=by omega
    simp only [T,dif_pos hi]
    rw [key ⟨i,hi⟩,if_pos i.2,mul_assoc]
  have h2: ∑ i: Fin (q+1),T (p+1 + i) = ∑ i: Fin (q+1),(-1: ℝ) ^ p *
      (u (pl s fun j: Fin (p+1) => ⟨j,by omega⟩) * ((-1: ℝ) ^ (i.val+1) *
        v (pl s fun j: Fin (q+1) =>
          Fin.succAbove (⟨p+1 + i,by omega⟩: Fin (p + q+1 + 1)) (bk p q j)))):=by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi: p+1 + i.val < p + q+1 + 1:=by omega
    simp only [T,dif_pos hi]
    rw [key ⟨p+1 + i,hi⟩,if_neg (by simp only; omega)]
    ring
  rw [h1,h2]
  ring
section CupOne
noncomputable def ps {m n: ℕ} (s: Simplex X n) (f: ℕ → ℕ): Simplex X m:=
  pl s fun i => ⟨min (f i) n,by omega⟩
lemma continuous_ps [TopologicalSpace X] {m n: ℕ} {s: Simplex X n} (hs: Continuous s)
    (f: ℕ → ℕ): Continuous (ps s f: Simplex X m):=
  hs.comp (stdSimplex.continuous_map _)
end CupOne
end MTo
namespace MSm
open OMA.S_mo_362233
abbrev D (n: ℕ):=stdSimplex ℝ (Fin n)
abbrev Ch (n p: ℕ):=(Fin p → D n) →₀ ℝ
variable {n p m: ℕ}
noncomputable def aff (v: Fin p → D n) (w: D p): D n:=
  ⟨∑ i,w.1 i • (v i).1,(convex_stdSimplex ℝ (Fin n)).sum_mem (fun i _ => w.2.1 i) w.2.2
    fun i _ => (v i).2⟩
lemma aff_aff (w: Fin p → D n) (v: Fin m → D p) (x: D m):
    aff (fun i => aff w (v i)) x = aff w (aff v x):=by
  apply Subtype.ext
  simp only [aff,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,Finset.sum_smul,
    smul_smul]
  exact Finset.sum_comm
lemma continuous_aff (v: Fin p → D n): Continuous (aff v):=by
  refine Continuous.subtype_mk (continuous_finsetSum _ fun i _ => ?_) _
  exact ((continuous_apply i).comp continuous_subtype_val).smul continuous_const
noncomputable def ctr (p: ℕ): D (p+1):=
  ⟨fun _ => 1 / (p+1),fun _ => by positivity,by simp; field_simp⟩
noncomputable def vtx (i: Fin p): D p:=⟨Pi.single i 1,single_mem_stdSimplex ℝ i⟩
lemma aff_vtx (v: Fin p → D n) (i: Fin p): aff v (vtx i) = v i:=by
  apply Subtype.ext
  simp [aff,vtx,Pi.single_apply]
lemma aff_id (x: D p): aff vtx x = x:=by
  apply Subtype.ext
  funext j
  simp [aff,vtx,Pi.single_apply]
noncomputable def bd: Ch n (p+1) →ₗ[ℝ] Ch n p:=
  Finsupp.linearCombination ℝ fun v => ∑ i: Fin (p+1),
    (-1: ℝ) ^ (i: ℕ) • Finsupp.single (v ∘ i.succAbove) 1
noncomputable def cone (b: D n): Ch n p →ₗ[ℝ] Ch n (p+1):=
  Finsupp.linearCombination ℝ fun v => Finsupp.single (Fin.cons b v: Fin (p+1) → D n) 1
lemma ch_ext {M: Type*} [AddCommMonoid M] [Module ℝ M] {f g: Ch n p →ₗ[ℝ] M}
    (h: ∀ v,f (Finsupp.single v 1) = g (Finsupp.single v 1)) (c: Ch n p): f c = g c:=
  LinearMap.congr_fun (Finsupp.lhom_ext' fun v => LinearMap.ext_ring (h v)) c
lemma bd_single (v: Fin (p+1) → D n): bd (Finsupp.single v 1) = ∑ i: Fin (p+1),
    (-1: ℝ) ^ (i: ℕ) • Finsupp.single (v ∘ i.succAbove) 1:=by simp [bd]
lemma cone_single (b: D n) (v: Fin p → D n):
    cone b (Finsupp.single v 1) = Finsupp.single (Fin.cons b v: Fin (p+1) → D n) 1:=by
  simp [cone]
lemma bd_cone0 (b: D n) (c: Ch n 0): bd (cone b c) = c:=by
  refine ch_ext (f:=bd ∘ₗ cone b) (g:=LinearMap.id) (fun v => ?_) c
  simp only [LinearMap.comp_apply,cone_single,bd_single,LinearMap.id_apply]
  simp
lemma bd_cone (b: D n) (c: Ch n (p+1)): bd (cone b c) = c - cone b (bd c):=by
  refine ch_ext (f:=bd ∘ₗ cone b) (g:=LinearMap.id - cone b ∘ₗ bd) (fun v => ?_) c
  simp only [LinearMap.comp_apply,LinearMap.sub_apply,cone_single,bd_single,LinearMap.id_apply,
    map_sum,map_smul]
  rw [Fin.sum_univ_succ,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  · simp only [Fin.val_zero,pow_zero,one_smul]
    congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have: (Fin.cons b v: Fin (p+1 + 1) → D n) ∘ i.succ.succAbove =
        Fin.cons b (v ∘ i.succAbove):=by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j <;> simp
    rw [this,Fin.val_succ,pow_succ,mul_neg_one,neg_smul]
lemma bd_bd: ∀ {p: ℕ} (c: Ch n (p+1 + 1)),bd (bd c) = 0:=by
  intro p
  induction p with
  | zero =>
    refine ch_ext (f:=bd ∘ₗ bd) (g:=0) fun v => ?_
    have: Finsupp.single v (1: ℝ) = cone (v 0) (Finsupp.single (Fin.tail v) 1):=by
      rw [cone_single,Fin.cons_self_tail]
    rw [LinearMap.comp_apply,this,bd_cone,map_sub,bd_cone0,sub_self,LinearMap.zero_apply]
  | succ p ih =>
    refine ch_ext (f:=bd ∘ₗ bd) (g:=0) fun v => ?_
    have: Finsupp.single v (1: ℝ) = cone (v 0) (Finsupp.single (Fin.tail v) 1):=by
      rw [cone_single,Fin.cons_self_tail]
    rw [LinearMap.comp_apply,this,bd_cone,map_sub,bd_cone,ih,map_zero,sub_zero,sub_self,
      LinearMap.zero_apply]
noncomputable def bar (v: Fin (p+1) → D n): D n:=aff v (ctr p)
noncomputable def sd: ∀ p,Ch n p →ₗ[ℝ] Ch n p
  | 0 => LinearMap.id
  | p+1 => Finsupp.linearCombination ℝ fun v => cone (bar v) (sd p (bd (Finsupp.single v 1)))
noncomputable def T: ∀ p,Ch n p →ₗ[ℝ] Ch n (p+1)
  | 0 => 0
  | p+1 => Finsupp.linearCombination ℝ fun v => cone (bar v)
      (Finsupp.single v 1 - sd (p+1) (Finsupp.single v 1) - T p (bd (Finsupp.single v 1)))
lemma sd_single (v: Fin (p+1) → D n): sd (p+1) (Finsupp.single v 1) =
    cone (bar v) (sd p (bd (Finsupp.single v 1))):=by simp [sd]
lemma T_single (v: Fin (p+1) → D n): T (p+1) (Finsupp.single v 1) = cone (bar v)
      (Finsupp.single v 1 - sd (p+1) (Finsupp.single v 1) - T p (bd (Finsupp.single v 1))):=by
  simp [T]
lemma bd_sd: ∀ {p: ℕ} (c: Ch n (p+1)),bd (sd (p+1) c) = sd p (bd c):=by
  intro p
  induction p with
  | zero =>
    refine ch_ext (f:=bd ∘ₗ sd _) (g:=sd _ ∘ₗ bd) fun v => ?_
    rw [LinearMap.comp_apply,sd_single,bd_cone0]; rfl
  | succ p ih =>
    refine ch_ext (f:=bd ∘ₗ sd _) (g:=sd _ ∘ₗ bd) fun v => ?_
    rw [LinearMap.comp_apply,sd_single,bd_cone,ih,bd_bd,map_zero,map_zero,sub_zero]; rfl
lemma bd_T: ∀ {p: ℕ} (c: Ch n (p+1)),bd (T (p+1) c) = c - sd (p+1) c - T p (bd c):=by
  intro p
  induction p with
  | zero =>
    refine ch_ext (f:=bd ∘ₗ T _) (g:=LinearMap.id - sd _ - T _ ∘ₗ bd) fun v => ?_
    rw [LinearMap.comp_apply,T_single,bd_cone]
    simp only [map_sub,bd_sd]
    simp [T,sd]
  | succ p ih =>
    refine ch_ext (f:=bd ∘ₗ T _) (g:=LinearMap.id - sd _ - T _ ∘ₗ bd) fun v => ?_
    rw [LinearMap.comp_apply,T_single,bd_cone]
    simp only [map_sub,bd_sd,ih,bd_bd,map_zero,sub_zero,sub_self,LinearMap.sub_apply,
      LinearMap.id_apply,LinearMap.comp_apply]
noncomputable def push (w: Fin m → D n): Ch m p →ₗ[ℝ] Ch n p:=
  Finsupp.linearCombination ℝ fun v => Finsupp.single (fun i => aff w (v i)) 1
lemma push_single (w: Fin m → D n) (v: Fin p → D m):
    push w (Finsupp.single v 1) = Finsupp.single (fun i => aff w (v i)) 1:=by simp [push]
lemma push_bd (w: Fin m → D n) (c: Ch m (p+1)): push w (bd c) = bd (push w c):=by
  refine ch_ext (f:=push w ∘ₗ bd) (g:=bd ∘ₗ push w) (fun v => ?_) c
  simp only [LinearMap.comp_apply,push_single,bd_single,map_sum,map_smul]
  rfl
lemma push_cone (w: Fin m → D n) (b: D m) (c: Ch m p):
    push w (cone b c) = cone (aff w b) (push w c):=by
  refine ch_ext (f:=push w ∘ₗ cone b) (g:=cone (aff w b) ∘ₗ push w) (fun v => ?_) c
  simp only [LinearMap.comp_apply,push_single,cone_single]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp
lemma push_sd (w: Fin m → D n): ∀ {p: ℕ} (c: Ch m p),push w (sd p c) = sd p (push w c):=by
  intro p
  induction p with
  | zero => intro c; rfl
  | succ p ih =>
    refine ch_ext (f:=push w ∘ₗ sd _) (g:=sd _ ∘ₗ push w) fun v => ?_
    simp only [LinearMap.comp_apply,push_single,sd_single,push_cone,ih,push_bd]
    rw [bar,← aff_aff]; rfl
lemma push_T (w: Fin m → D n): ∀ {p: ℕ} (c: Ch m p),push w (T p c) = T p (push w c):=by
  intro p
  induction p with
  | zero => intro c; simp [T]
  | succ p ih =>
    refine ch_ext (f:=push w ∘ₗ T _) (g:=T _ ∘ₗ push w) fun v => ?_
    simp only [LinearMap.comp_apply,push_single,T_single,push_cone,ih,push_bd,map_sub,push_sd]
    rw [bar,← aff_aff]; rfl
abbrev Hull (v: Fin p → D n): Set (Fin m → D n):={w | ∀ i,w i ∈ Set.range (aff v)}
abbrev Fine (r: ℝ): Set (Fin p → D n):={w | ∀ i j,dist (w i) (w j) ≤ r}
lemma hull_face (v: Fin (p+1) → D n) (i: Fin (p+1)) (x: D p):
    aff (v ∘ i.succAbove) x ∈ Set.range (aff v):=by
  refine ⟨aff (fun j => vtx (i.succAbove j)) x,?_⟩
  rw [← aff_aff]
  simp only [aff_vtx]
  rfl
lemma dist_aff {v: Fin p → D n} {y: D n} {r: ℝ} (h: ∀ i,dist (v i) y ≤ r) (x: D p):
    dist (aff v x) y ≤ r:=by
  have:=(convex_closedBall (y: Fin n → ℝ) r).sum_mem (t:=Finset.univ) (w:=x.1)
    (z:=fun i => (v i).1) (fun i _ => x.2.1 i) x.2.2 fun i _ => h i
  exact this
lemma dist_bar {v: Fin (p+1) → D n} {r: ℝ} (h: v ∈ Fine r) (x: D (p+1)):
    dist (aff v x) (bar v) ≤ p / (p+1) * r:=by
  refine dist_aff (fun i => ?_) x
  change dist (v i).1 (bar v).1 ≤ _
  have h1: (v i).1 - (bar v).1 = (1 / (p+1): ℝ) • ∑ j,((v i).1 - (v j).1):=by
    simp only [bar,aff,ctr,Finset.sum_sub_distrib,smul_sub,Finset.smul_sum]
    congr 1
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul]
    push_cast
    rw [one_div,mul_comm,inv_mul_cancel₀ (by positivity),one_smul]
  rw [dist_eq_norm,h1,norm_smul,Fin.sum_univ_succAbove _ i,sub_self,zero_add,
    Real.norm_of_nonneg (by positivity),div_mul_eq_mul_div,div_mul_eq_mul_div,one_mul]
  gcongr
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ r fun j _ => ?_).trans ?_)
  · rw [← dist_eq_norm]; exact h _ _
  · simp
lemma supp_bd {v: Fin (p+1) → D n} {f: Ch n p →ₗ[ℝ] Ch n m}
    {B: Set (Fin m → D n)}
    (h: ∀ i: Fin (p+1),f (Finsupp.single (v ∘ i.succAbove) 1) ∈ Finsupp.supported ℝ ℝ B):
    f (bd (Finsupp.single v 1)) ∈ Finsupp.supported ℝ ℝ B:=by
  rw [bd_single,map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (h i)
lemma supp_map {A: Set (Fin p → D n)} {f: Ch n p →ₗ[ℝ] Ch n m} {B: Set (Fin m → D n)}
    (h: ∀ v ∈ A,f (Finsupp.single v 1) ∈ Finsupp.supported ℝ ℝ B) {c: Ch n p}
    (hc: c ∈ Finsupp.supported ℝ ℝ A): f c ∈ Finsupp.supported ℝ ℝ B:=by
  rw [Finsupp.supported_eq_span_single] at hc
  induction hc using Submodule.span_induction with
  | mem x hx => obtain ⟨v,hv,rfl⟩:=hx; exact h v hv
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
lemma supp_cone {b: D n} {A: Set (Fin p → D n)} {B: Set (Fin (p+1) → D n)}
    (h: ∀ v ∈ A,(Fin.cons b v: Fin (p+1) → D n) ∈ B) {c: Ch n p}
    (hc: c ∈ Finsupp.supported ℝ ℝ A): cone b c ∈ Finsupp.supported ℝ ℝ B:=
  supp_map (fun v hv => by rw [cone_single]; exact Finsupp.single_mem_supported ℝ _ (h v hv)) hc
lemma supp_sd {r: ℝ} (hr: 0 ≤ r): ∀ {p: ℕ} (v: Fin p → D n),v ∈ Fine r →
    sd p (Finsupp.single v 1) ∈ Finsupp.supported ℝ ℝ (Hull v ∩ Fine ((p - 1: ℝ) / p * r)):=by
  intro p
  induction p with
  | zero =>
    intro v _
    exact Finsupp.single_mem_supported ℝ _ ⟨fun i => i.elim0,fun i => i.elim0⟩
  | succ p ih =>
    intro v hv
    rw [sd_single]
    have h1: ((p: ℝ) - 1) / p * r ≤ p / (p+1) * r:=by
      refine mul_le_mul_of_nonneg_right ?_ hr
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · simp
      · rw [div_le_div_iff₀ (by exact_mod_cast hp) (by positivity)]; nlinarith
    refine supp_cone (A:=Hull v ∩ Fine (((p: ℝ) - 1) / p * r)) (fun w hw => ?_)
      (supp_bd fun i => ?_)
    · have h2: ∀ i,dist (w i) (bar v) ≤ p / (p+1) * r:=fun i => by
        obtain ⟨x,hx⟩:=hw.1 i
        rw [← hx]; exact dist_bar hv x
      have h3: (((p+1: ℕ): ℝ) - 1) / (p+1: ℕ) = p / (p+1):=by push_cast; ring
      rw [h3]
      refine ⟨fun i => ?_,fun i j => ?_⟩
      · refine Fin.cases ⟨_,rfl⟩ (fun i => ?_) i
        simpa using hw.1 i
      · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
        · simp only [dist_self]; positivity
        · rw [dist_comm]; simpa using h2 j
        · simpa using h2 i
        · simpa using (hw.2 i j).trans h1
    · refine Finsupp.supported_mono ?_ (ih (v ∘ i.succAbove) fun a b => hv _ _)
      rintro w ⟨hw,hw'⟩
      refine ⟨fun j => ?_,hw'⟩
      obtain ⟨x,hx⟩:=hw j
      rw [← hx]; exact hull_face v i x
lemma fine_ex (v: Fin p → D n): ∃ r: ℝ,0 ≤ r ∧ v ∈ Fine r:=
  ⟨∑ i,∑ j,dist (v i) (v j),by positivity,fun i j =>
    (Finset.single_le_sum (f:=fun j => dist (v i) (v j)) (fun _ _ => dist_nonneg)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f:=fun i => ∑ j,dist (v i) (v j))
      (fun _ _ => by positivity) (Finset.mem_univ i))⟩
lemma supp_T: ∀ {p: ℕ} (v: Fin p → D n),
    T p (Finsupp.single v 1) ∈ Finsupp.supported ℝ ℝ (Hull v):=by
  intro p
  induction p with
  | zero => intro v; simp [T]
  | succ p ih =>
    intro v
    rw [T_single]
    refine supp_cone (A:=Hull v) (fun w hw i => ?_)
      (Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) (supp_bd fun i => ?_))
    · refine Fin.cases ⟨_,rfl⟩ (fun i => ?_) i
      simpa using hw i
    · exact Finsupp.single_mem_supported ℝ _ fun i => ⟨vtx i,aff_vtx v i⟩
    · obtain ⟨r,hr,hv⟩:=fine_ex v
      exact Finsupp.supported_mono Set.inter_subset_left (supp_sd hr v hv)
    · refine Finsupp.supported_mono ?_ (ih (v ∘ i.succAbove))
      intro w hw j
      obtain ⟨x,hx⟩:=hw j
      rw [← hx]; exact hull_face v i x
variable {X: Type}
lemma map_eq (f: Fin p → Fin n): (stdSimplex.map f: D p → D n) = aff fun i => vtx (f i):=by
  funext x
  apply Subtype.ext
  funext j
  change FunOnFinite.linearMap ℝ ℝ f x.1 j = _
  simp [aff,vtx,FunOnFinite.linearMap_apply_apply,Pi.single_apply,Finset.sum_filter,eq_comm]
noncomputable def ev (c: (D p → X) → ℝ) (s: D n → X): Ch n p →ₗ[ℝ] ℝ:=
  Finsupp.linearCombination ℝ fun w => c (s ∘ aff w)
lemma ev_single (c: (D p → X) → ℝ) (s: D n → X) (w: Fin p → D n):
    ev c s (Finsupp.single w 1) = c (s ∘ aff w):=by simp [ev]
lemma ev_push (c: (D p → X) → ℝ) (s: D n → X) (w: Fin m → D n) (z: Ch m p):
    ev c (s ∘ aff w) z = ev c s (push w z):=by
  refine ch_ext (f:=ev c _) (g:=ev c s ∘ₗ push w) (fun v => ?_) z
  rw [LinearMap.comp_apply,push_single,ev_single,ev_single]
  exact congrArg c (funext fun x => congrArg s (aff_aff w v x).symm)
lemma ev_zero {c: (D p → X) → ℝ} {s: D n → X} {A: Set (Fin p → D n)}
    (h: ∀ w ∈ A,c (s ∘ aff w) = 0) {z: Ch n p} (hz: z ∈ Finsupp.supported ℝ ℝ A):
    ev c s z = 0:=by
  rw [ev,Finsupp.linearCombination_apply]
  exact Finset.sum_eq_zero fun w hw => by simp only [h w (hz hw),smul_zero]
lemma ev_bd [TopologicalSpace X] {k: ℕ} {c: Cochain X k} (hc: Cocycle c) {s: D n → X}
    (hs: Continuous s) (z: Ch n (k+1 + 1)): ev c s (bd z) = 0:=by
  refine ch_ext (f:=ev c s ∘ₗ bd) (g:=0) (fun v => ?_) z
  rw [LinearMap.comp_apply,bd_single,map_sum,LinearMap.zero_apply,
    ← hc (s ∘ aff v) (hs.comp (continuous_aff v))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,ev_single,smul_eq_mul,map_eq]
  refine congrArg (fun g => _ * c g) (funext fun x => congrArg s ?_)
  rw [← aff_aff]
  simp only [aff_vtx]
  rfl
noncomputable def sdi (N: ℕ): Ch n p → Ch n p:=(sd p)^[N]
lemma sdi_succ (N: ℕ) (c: Ch n p): sdi (N+1) c = sd p (sdi N c):=
  Function.iterate_succ_apply' _ _ _
noncomputable def dm: ℕ → Ch n p → Ch n (p+1)
  | 0,_ => 0
  | N+1,c => dm N c + T p (sdi N c)
lemma sdi_lin (N: ℕ): ∃ f: Ch n p →ₗ[ℝ] Ch n p,∀ c,sdi N c = f c:=by
  induction N with
  | zero => exact ⟨LinearMap.id,fun c => rfl⟩
  | succ N ih => obtain ⟨f,hf⟩:=ih; exact ⟨sd p ∘ₗ f,fun c => by rw [sdi_succ,hf]; rfl⟩
lemma dm_lin (N: ℕ): ∃ f: Ch n p →ₗ[ℝ] Ch n (p+1),∀ c,dm N c = f c:=by
  induction N with
  | zero => exact ⟨0,fun c => rfl⟩
  | succ N ih =>
    obtain ⟨f,hf⟩:=ih
    obtain ⟨g,hg⟩:=sdi_lin (n:=n) (p:=p) N
    exact ⟨f + T p ∘ₗ g,fun c => by rw [dm,hf,hg]; rfl⟩
lemma bd_sdi (N: ℕ) (c: Ch n (p+1)): bd (sdi N c) = sdi N (bd c):=by
  induction N with
  | zero => rfl
  | succ N ih => rw [sdi_succ,sdi_succ,bd_sd,ih]
lemma bd_dm (N: ℕ) (c: Ch n (p+1)): bd (dm N c) = c - sdi N c - dm N (bd c):=by
  induction N with
  | zero => simp [dm,sdi]
  | succ N ih => rw [dm,dm,map_add,ih,bd_T,sdi_succ,bd_sdi]; abel
lemma push_sdi (w: Fin m → D n) (N: ℕ) (c: Ch m p): push w (sdi N c) = sdi N (push w c):=by
  induction N with
  | zero => rfl
  | succ N ih => rw [sdi_succ,sdi_succ,push_sd,ih]
lemma push_dm (w: Fin m → D n) (N: ℕ) (c: Ch m p): push w (dm N c) = dm N (push w c):=by
  induction N with
  | zero => simp [dm]
  | succ N ih => rw [dm,dm,map_add,ih,push_T,push_sdi]
def Small (𝒰: Set (Set X)) (s: D p → X): Prop:=∃ U ∈ 𝒰,∀ x,s x ∈ U
lemma supp_sdi {r: ℝ} (hr: 0 ≤ r) {v: Fin (p+1) → D n} (hv: v ∈ Fine r) (N: ℕ):
    sdi N (Finsupp.single v 1) ∈ Finsupp.supported ℝ ℝ (Fine (((p: ℝ) / (p+1)) ^ N * r)):=by
  induction N with
  | zero => exact Finsupp.single_mem_supported ℝ _ (by simpa using hv)
  | succ N ih =>
    rw [sdi_succ]
    refine supp_map (fun w hw => ?_) ih
    refine Finsupp.supported_mono ?_ (supp_sd (by positivity) w hw)
    rintro u ⟨-,hu⟩ i j
    refine (hu i j).trans (le_of_eq ?_)
    push_cast
    ring
lemma small_of_fine [TopologicalSpace X] {𝒰: Set (Set X)} (ho: ∀ U ∈ 𝒰,IsOpen U)
    (hc: ∀ x,∃ U ∈ 𝒰,x ∈ U) {s: D n → X} (hs: Continuous s) (v: Fin (p+1) → D n):
    ∃ m,∀ N ≥ m,
      sdi N (Finsupp.single v 1) ∈ Finsupp.supported ℝ ℝ {w | Small 𝒰 (s ∘ aff w)} ∧
      T _ (sdi N (Finsupp.single v 1)) ∈ Finsupp.supported ℝ ℝ {w | Small 𝒰 (s ∘ aff w)}:=by
  obtain ⟨δ,hδ,h1⟩:=lebesgue_number_lemma_of_metric_sUnion (s:=(Set.univ: Set (D n)))
    (c:=(s ⁻¹' ·) '' 𝒰) isCompact_univ
    (by rintro _ ⟨U,hU,rfl⟩; exact (ho U hU).preimage hs)
    (fun x _ => by obtain ⟨U,hU,hx⟩:=hc (s x); exact ⟨_,⟨U,hU,rfl⟩,hx⟩)
  obtain ⟨r,hr,hv⟩:=fine_ex v
  have h2: Filter.Tendsto (fun N: ℕ => ((p: ℝ) / (p+1)) ^ N * r) Filter.atTop (nhds (0 * r)):=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one (by positivity)).2 (by linarith))).mul_const r
  rw [zero_mul] at h2
  obtain ⟨m,hm⟩:=Filter.eventually_atTop.1 (h2.eventually_lt_const hδ)
  have h3: ∀ N ≥ m,∀ w ∈ (Fine (((p: ℝ) / (p+1)) ^ N * r): Set (Fin (p+1) → D n)),
      ∀ {q: ℕ} (w': Fin q → D n),(∀ i,w' i ∈ Set.range (aff w)) → Small 𝒰 (s ∘ aff w'):=by
    intro N hN w hw q w' hw'
    obtain ⟨_,⟨U,hU,rfl⟩,h4⟩:=h1 (w 0) trivial
    refine ⟨U,hU,fun x => h4 (lt_of_le_of_lt (dist_aff (fun i => ?_) x) (hm N hN))⟩
    obtain ⟨y,hy⟩:=hw' i
    rw [← hy]
    exact dist_aff (fun j => hw j 0) y
  refine ⟨m,fun N hN => ⟨Finsupp.supported_mono (fun w hw => ?_) (supp_sdi hr hv N),
    supp_map (fun w hw => Finsupp.supported_mono (fun w' hw' => ?_) (supp_T w)) (supp_sdi hr hv N)⟩⟩
  · exact h3 N hN w hw w fun i => ⟨vtx i,aff_vtx w i⟩
  · exact h3 N hN w hw w' hw'
theorem small_acyclic [TopologicalSpace X] {𝒰: Set (Set X)} (ho: ∀ U ∈ 𝒰,IsOpen U)
    (hc: ∀ x,∃ U ∈ 𝒰,x ∈ U) {k: ℕ} {c: Cochain X (k+1)} (hd: Cocycle c)
    (h0: ∀ s,Continuous s → Small 𝒰 s → c s = 0):
    ∃ b: Cochain X k,(∀ s,Continuous s → Small 𝒰 s → b s = 0) ∧
      ∀ s,Continuous s → delta b s = c s:=by
  have hz: ∀ {n: ℕ} {s: D n → X},Continuous s → ∀ {z},
      z ∈ Finsupp.supported ℝ ℝ {w | Small 𝒰 (s ∘ aff w)} → ev c s z = 0:=fun hs _ h =>
    ev_zero (fun w hw => h0 _ (hs.comp (continuous_aff w)) hw) h
  have h1: ∀ s: Simplex X k,∃ m,Continuous s → ∀ N ≥ m,
      ev c s (dm N (Finsupp.single vtx 1)) = ev c s (dm m (Finsupp.single vtx 1)):=by
    intro s
    by_cases hs: Continuous s
    · obtain ⟨m,hm⟩:=small_of_fine ho hc hs (vtx: Fin (k+1) → D (k+1))
      refine ⟨m,fun _ N hN => ?_⟩
      induction N,hN using Nat.le_induction with
      | base => rfl
      | succ N hN ih => rw [dm,map_add,ih,hz hs (hm N hN).2,add_zero]
    · exact ⟨0,fun h => absurd h hs⟩
  choose m hm using h1
  refine ⟨fun s => ev c s (dm (m s) (Finsupp.single vtx 1)),fun s hs hsm => ?_,fun s hs => ?_⟩
  · refine ev_zero (A:=Set.univ) (fun w _ => h0 _ (hs.comp (continuous_aff w)) ?_)
      (by simp [Finsupp.supported_univ])
    obtain ⟨U,hU,h⟩:=hsm
    exact ⟨U,hU,fun x => h _⟩
  · obtain ⟨M,hM⟩:=small_of_fine ho hc hs (vtx: Fin (k+1 + 1) → D (k+1 + 1))
    let N:=M + ∑ i: Fin (k + 2),m (s ∘ stdSimplex.map i.succAbove)
    have hN: ∀ i: Fin (k + 2),m (s ∘ stdSimplex.map i.succAbove) ≤ N:=fun i =>
      (Finset.single_le_sum (f:=fun i: Fin (k + 2) => m (s ∘ stdSimplex.map i.succAbove))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_left _ _)
    obtain ⟨f,hf⟩:=dm_lin (n:=k+1 + 1) (p:=k+1) N
    have h2: delta (fun s => ev c s (dm (m s) (Finsupp.single vtx 1))) s =
        ev c s (dm N (bd (Finsupp.single vtx 1))):=by
      rw [hf,bd_single,map_sum,map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h3: Continuous (s ∘ stdSimplex.map i.succAbove: Simplex X k):=by
        rw [map_eq]; exact hs.comp (continuous_aff _)
      beta_reduce
      rw [← hm _ h3 N (hN i),map_smul,map_smul,smul_eq_mul,← hf]
      congr 1
      rw [map_eq,ev_push,push_dm,push_single]
      simp only [aff_vtx]
      rfl
    have h4:=bd_dm N (Finsupp.single (vtx: Fin (k+1 + 1) → D (k+1 + 1)) (1: ℝ))
    have h5: dm N (bd (Finsupp.single (vtx: Fin (k+1 + 1) → D (k+1 + 1)) (1: ℝ))) =
        Finsupp.single vtx 1 - sdi N (Finsupp.single vtx 1) - bd (dm N (Finsupp.single vtx 1)):=by
      rw [h4]; abel
    rw [h2,h5,map_sub,map_sub,ev_bd hd hs,hz hs (hM N (Nat.le_add_right _ _)).1,ev_single]
    simp only [sub_zero]
    exact congrArg c (funext fun x => congrArg s (aff_id x))
end MSm
namespace MGe
open OMA.S_mo_362233 MTo MSm Topology Set
variable {X Y: Type} {p q r m n l: ℕ}
noncomputable def δ: Cochain X p →ₗ[ℝ] Cochain X (p+1) where
  toFun:=delta
  map_add' u v:=by
    funext s; simp only [delta,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a u:=by
    funext s
    simp only [delta,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
    exact Finset.sum_congr rfl fun i _ => by ring
lemma delta_ev (c: Cochain X p) (s: D n → X) (w: Fin (p+1 + 1) → D n):
    delta c (s ∘ aff w) = ev c s (bd (Finsupp.single w 1)):=by
  rw [bd_single,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,ev_single,smul_eq_mul,map_eq]
  refine congrArg (fun g => _ * c g) (funext fun x => congrArg s ?_)
  rw [← aff_aff]
  simp only [aff_vtx]
  rfl
lemma δ_apply (c: Cochain X p) (s: Simplex X (p+1)):
    δ c s = ∑ i: Fin (p + 2),(-1: ℝ) ^ i.val * c (s ∘ stdSimplex.map i.succAbove):=rfl
lemma ev_delta (c: Cochain X p) (s: D n → X) (z: Ch n (p+1 + 1)):
    ev (delta c) s z = ev c s (bd z):=
  ch_ext (f:=ev (delta c) s) (g:=ev c s ∘ₗ bd) (fun w => by
    rw [ev_single,delta_ev]; rfl) z
@[simp] lemma δδ (c: Cochain X p): δ (δ c) = 0:=by
  funext s
  have h: s = s ∘ aff vtx:=funext fun x => congrArg s (aff_id x).symm
  change delta (delta c) s = 0
  rw [h,delta_ev,ev_delta,bd_bd,map_zero]
noncomputable def cu (n: ℕ): Cochain X p →ₗ[ℝ] Cochain X q →ₗ[ℝ] Cochain X n:=
  LinearMap.mk₂ ℝ (fun u v s => u (ps s fun t => t) * v (ps s fun t => p + t))
    (fun _ _ _ => funext fun _ => add_mul _ _ _) (fun _ _ _ => funext fun _ => mul_assoc _ _ _)
    (fun _ _ _ => funext fun _ => mul_add _ _ _) (fun _ _ _ => funext fun _ => mul_left_comm _ _ _)
lemma cu_apply (u: Cochain X p) (v: Cochain X q) (s: Simplex X n):
    cu n u v s = u (ps s fun t => t) * v (ps s fun t => p + t):=rfl
lemma ps_ps (s: Simplex X n) (f g: ℕ → ℕ) (h: ∀ t ≤ l,g t ≤ m):
    (ps (ps s f: Simplex X m) g: Simplex X l) = ps s fun t => f (g t):=by
  refine (pl_pl _ _ _).trans (congrArg (pl s) (funext fun i => Fin.ext ?_))
  simp only [Function.comp_apply,min_eq_left (h i (by omega))]
lemma ps_id (s: Simplex X n): ps s (fun t => t) = s:=by
  funext x
  have: (fun i: Fin (n+1) => (⟨min (i: ℕ) n,by omega⟩: Fin (n+1))) = id:=
    funext fun i => Fin.ext (min_eq_left (by omega))
  simp only [ps,pl,this,Function.comp_apply,stdSimplex.map_id_apply]
lemma cu_assoc (u: Cochain X p) (v: Cochain X q) (w: Cochain X r) (hm: m = p + q)
    (hl: l = q + r) (hn: n = p + q + r): cu n (cu m u v) w = cu n u (cu l v w):=by
  funext s
  simp only [cu_apply]
  rw [ps_ps _ _ _ (by omega),ps_ps _ _ _ (by omega),ps_ps _ _ _ (by omega),ps_ps _ _ _ (by omega),
    mul_assoc,hm]
  simp only [add_assoc]
lemma δ_cu (hn: n = p + q) (u: Cochain X p) (v: Cochain X q):
    δ (cu n u v) = cu (n+1) (δ u) v + (-1: ℝ) ^ p • cu (n+1) u (δ v):=by
  subst hn
  funext s
  have h: ∀ {m: ℕ} (f: ℕ → ℕ) (hf: ∀ t ≤ m,f t ≤ p + q+1),
      (ps s f: Simplex X m) = pl s fun i => ⟨f i,by have:=hf i (by omega); omega⟩:=fun f hf =>
    congrArg (pl s) (funext fun i => Fin.ext (min_eq_left (hf i (by omega))))
  have h1:=delta_cup u v s
  have h2: cup u v = cu (p + q) u v:=by
    funext s
    have h: ∀ {m: ℕ} (f: ℕ → ℕ) (hf: ∀ t ≤ m,f t ≤ p + q),
        (ps s f: Simplex X m) = pl s fun i => ⟨f i,by have:=hf i (by omega); omega⟩:=fun f hf =>
      congrArg (pl s) (funext fun i => Fin.ext (min_eq_left (hf i (by omega))))
    rw [cu_apply,h _ (by omega),h _ (by omega)]
    rfl
  rw [h2] at h1
  refine h1.trans ?_
  simp only [Pi.add_apply,Pi.smul_apply,cu_apply,smul_eq_mul]
  rw [h _ (by omega),h _ (by omega),h _ (by omega),h _ (by omega)]
  rfl
noncomputable def cut (A: Set X): Cochain X p →ₗ[ℝ] Cochain X p where
  toFun c s:=A.indicator 1 (s (vtx 0)) * c s
  map_add' _ _:=funext fun _ => mul_add _ _ _
  map_smul' _ _:=funext fun _ => mul_left_comm _ _ _
lemma cut_apply (A: Set X) (c: Cochain X p) (s: Simplex X p):
    cut A c s = A.indicator 1 (s (vtx 0)) * c s:=rfl
lemma cut_compl (A: Set X) (c: Cochain X p): cut A c + cut Aᶜ c = c:=by
  funext s
  simp only [Pi.add_apply,cut_apply,← add_mul]
  by_cases h: s (vtx 0) ∈ A <;> simp [h]
noncomputable def chi (A: Set X): Cochain X 0:=cut A fun _ => 1
lemma ps_vtx (s: Simplex X n) (f: ℕ → ℕ): (ps s f: Simplex X m) (vtx 0) =
    s (vtx ⟨min (f 0) n,by omega⟩):=by
  change s (stdSimplex.map _ _) = _
  rw [map_eq,aff_vtx]; rfl
lemma cu_chi (A: Set X) (c: Cochain X p): cu p (chi A) c = cut A c:=by
  funext s
  simp only [chi,cut_apply,cu_apply,ps_vtx,mul_one,zero_add,ps_id]
  congr 3
lemma δ_cut (A: Set X) (c: Cochain X p):
    δ (cut A c) = cu (p+1) (δ (chi A)) c + cut A (δ c):=by
  rw [← cu_chi,δ_cu (by omega),cu_chi]; simp
noncomputable def pull (g: Y → X): Cochain X p →ₗ[ℝ] Cochain Y p where
  toFun c s:=c (g ∘ s)
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
lemma δ_pull (g: Y → X) (c: Cochain X p): δ (pull g c) = pull g (δ c):=rfl
lemma pull_cu (g: Y → X) (u: Cochain X p) (v: Cochain X q):
    pull g (cu n u v) = cu n (pull g u) (pull g v):=rfl
variable [TopologicalSpace X] [TopologicalSpace Y]
def Van (c: Cochain X p) (x: X): Prop:=
  ∃ U,IsOpen U ∧ x ∈ U ∧ ∀ s,Continuous s → (∀ t,s t ∈ U) → c s = 0
def V (O: Set X): Submodule ℝ (Cochain X p) where
  carrier:={c | ∀ x ∈ O,Van c x}
  add_mem' {a b} ha hb x hx:=by
    obtain ⟨U,hU,hxU,h⟩:=ha x hx
    obtain ⟨U',hU',hxU',h'⟩:=hb x hx
    exact ⟨U ∩ U',hU.inter hU',⟨hxU,hxU'⟩,fun s hs hst => by
      rw [Pi.add_apply,h s hs fun t => (hst t).1,h' s hs fun t => (hst t).2,add_zero]⟩
  zero_mem' _ _:=⟨univ,isOpen_univ,trivial,fun _ _ _ => rfl⟩
  smul_mem' a b hb x hx:=by
    obtain ⟨U,hU,hxU,h⟩:=hb x hx
    exact ⟨U,hU,hxU,fun s hs hst => by rw [Pi.smul_apply,h s hs hst,smul_zero]⟩
lemma V_mono {O O': Set X} (h: O ⊆ O'): (V O': Submodule ℝ (Cochain X p)) ≤ V O:=
  fun _ hc x hx => hc x (h hx)
lemma V_sub {O O': Set X} {c: Cochain X p} (hc: c ∈ V O') (h: ∀ x ∈ O,x ∈ O'): c ∈ V O:=
  V_mono h hc
lemma V_pt {c: Cochain X p} {x: X}: c ∈ V {x} ↔ Van c x:=
  ⟨fun h => h x rfl,fun h y hy => by rwa [mem_singleton_iff.1 hy]⟩
lemma V_union {O O': Set X} {c: Cochain X p} (h: c ∈ V O) (h': c ∈ V O'): c ∈ V (O ∪ O'):=
  fun x hx => hx.elim (h x) (h' x)
lemma V_δ {O: Set X} {c: Cochain X p} (h: c ∈ V O): δ c ∈ V O:=fun x hx => by
  obtain ⟨U,hU,hxU,h⟩:=h x hx
  refine ⟨U,hU,hxU,fun s hs hst => ?_⟩
  rw [δ_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [h _ (hs.comp (stdSimplex.continuous_map _)) fun t => hst _,mul_zero]
lemma V_cul {O: Set X} {u: Cochain X p} (h: u ∈ V O) (v: Cochain X q): cu n u v ∈ V O:=
  fun x hx => by
    obtain ⟨U,hU,hxU,h⟩:=h x hx
    exact ⟨U,hU,hxU,fun s hs hst => by
      rw [cu_apply,h _ (continuous_ps hs _) fun t => hst _,zero_mul]⟩
lemma V_cur {O: Set X} (u: Cochain X p) {v: Cochain X q} (h: v ∈ V O): cu n u v ∈ V O:=
  fun x hx => by
    obtain ⟨U,hU,hxU,h⟩:=h x hx
    exact ⟨U,hU,hxU,fun s hs hst => by
      rw [cu_apply,h _ (continuous_ps hs _) fun t => hst _,mul_zero]⟩
lemma V_cut {O: Set X} (A: Set X) {c: Cochain X p} (h: c ∈ V O): cut A c ∈ V O:=by
  rw [← cu_chi]; exact V_cur _ h
lemma V_cut_compl (A: Set X) (c: Cochain X p): cut A c ∈ V (closure A)ᶜ:=fun x hx =>
  ⟨(closure A)ᶜ,isClosed_closure.isOpen_compl,hx,fun s _ hst => by
    rw [cut_apply,indicator_of_notMem fun h => hst _ (subset_closure h),zero_mul]⟩
lemma V_cut' {O A: Set X} {c: Cochain X p} (h: c ∈ V (O ∩ closure A)): cut A c ∈ V O:=
  V_mono (fun x hx => by
    by_cases h: x ∈ closure A
    exacts [Or.inl ⟨hx,h⟩,Or.inr h]) (V_union (V_cut A h) (V_cut_compl A c))
lemma V_pull {O: Set X} {c: Cochain X p} (h: c ∈ V O) {g: Y → X} {O': Set Y} (hO': IsOpen O')
    (hg: ContinuousOn g O'): pull g c ∈ V (O' ∩ g ⁻¹' O):=fun y hy => by
  obtain ⟨U,hU,hxU,h⟩:=h _ hy.2
  refine ⟨O' ∩ g ⁻¹' U,hg.isOpen_inter_preimage hO' hU,⟨hy.1,hxU⟩,fun s hs hst => ?_⟩
  exact h _ (hg.comp_continuous hs fun t => (hst t).1) fun t => (hst t).2
lemma V_open {c: Cochain X p}: ∃ O,IsOpen O ∧ c ∈ V O ∧ ∀ x,Van c x → x ∈ O:=by
  refine ⟨{x | Van c x},isOpen_iff_forall_mem_open.2 ?_,fun x hx => hx,fun x hx => hx⟩
  rintro x ⟨U,hU,hx,h⟩
  exact ⟨U,fun y hy => ⟨U,hU,hy,h⟩,hU,hx⟩
noncomputable def Cy (O S: Set X) (p: ℕ): Submodule ℝ (Cochain X p):=V (O \ S) ⊓ (V O).comap δ
noncomputable def Ex (O S: Set X): ∀ p,Submodule ℝ (Cochain X p)
  | 0 => V O
  | _ + 1 => V O ⊔ (V (O \ S)).map δ
lemma mem_Ex {O S: Set X} {c: Cochain X (p+1)}:
    c ∈ Ex O S (p+1) ↔ ∃ b ∈ V (O \ S),c - δ b ∈ V O:=by
  rw [Ex,Submodule.mem_sup]
  constructor
  · rintro ⟨y,hy,_,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨b,hb,by simpa using hy⟩
  · rintro ⟨b,hb,h⟩
    exact ⟨_,h,_,⟨b,hb,rfl⟩,by simp⟩
lemma V_le_Ex (O S: Set X): ∀ p,V O ≤ Ex O S p
  | 0 => le_rfl
  | _ + 1 => le_sup_left
lemma Ex_le_Cy (O S: Set X): ∀ p,Ex O S p ≤ Cy O S p
  | 0 => fun c hc => ⟨V_mono sdiff_subset hc,V_δ hc⟩
  | p+1 => sup_le (fun c hc => ⟨V_mono sdiff_subset hc,V_δ hc⟩) (by
      rintro _ ⟨b,hb,rfl⟩
      exact ⟨V_δ hb,by simp⟩)
lemma Ex_mono {O S S': Set X} (h: O ∩ S ⊆ S'): ∀ p,Ex O S p ≤ Ex O S' p
  | 0 => le_rfl
  | _ + 1 => sup_le_sup_left (Submodule.map_mono (V_mono (O:=O \ S') (O':=O \ S) fun _ hx =>
      ⟨hx.1,fun hS => hx.2 (h ⟨hx.1,hS⟩)⟩)) _
theorem lift {S: Set X} (hS: IsClosed S): ∀ {p: ℕ} {c: Cochain X p},c ∈ Cy univ S p →
    ∃ c': Cochain X p,Cocycle c' ∧ (∀ s,Continuous s → (∀ t,s t ∉ S) → c' s = 0) ∧
      c' - c ∈ Ex univ S p:=by
  classical
  intro p c hc
  obtain ⟨hc1,hc2⟩:=hc
  obtain ⟨c₁,h1,h2⟩: ∃ c₁: Cochain X p,Cocycle c₁ ∧ c₁ - c ∈ V univ:=by
    let 𝒰: Set (Set X):={U | IsOpen U ∧ ∀ s,Continuous s → (∀ t,s t ∈ U) → δ c s = 0}
    let c₀: Cochain X p:=fun s => if Small 𝒰 s then c s else 0
    have h0: ∀ s: Simplex X (p+1),Continuous s → Small 𝒰 s → δ c₀ s = 0:=by
      rintro s hs ⟨U,hU,h⟩
      rw [← hU.2 s hs h,δ_apply,δ_apply]
      exact Finset.sum_congr rfl fun i _ => congrArg _ (if_pos ⟨U,hU,fun t => h _⟩)
    have h3: ∀ x,∃ U ∈ 𝒰,x ∈ U:=fun x => by
      obtain ⟨U,hU,hx,h⟩:=hc2 x trivial; exact ⟨U,⟨hU,h⟩,hx⟩
    obtain ⟨e,he,he'⟩:=small_acyclic (fun U hU => hU.1) h3
      (fun s _ => congrFun (δδ c₀) s) h0
    refine ⟨c₀ - e,fun s hs => ?_,fun x _ => ?_⟩
    · change δ (c₀ - e) s = 0
      rw [map_sub,Pi.sub_apply,sub_eq_zero]; exact (he' s hs).symm
    · obtain ⟨U,hU,hx⟩:=h3 x
      refine ⟨U,hU.1,hx,fun s hs h => ?_⟩
      rw [Pi.sub_apply,Pi.sub_apply,he s hs ⟨U,hU,h⟩]
      simp only [c₀]
      rw [if_pos ⟨U,hU,h⟩,sub_zero,sub_self]
  have h3: c₁ ∈ V Sᶜ:=by
    have:=(V Sᶜ).add_mem (V_mono (subset_univ _) h2)
      (V_mono (O':=univ \ S) (fun x hx => ⟨trivial,hx⟩) hc1)
    simpa using this
  let ι: ↥Sᶜ → X:=Subtype.val
  have hι: Continuous ι:=continuous_subtype_val
  let 𝒱: Set (Set ↥Sᶜ):={U | IsOpen U ∧ ∀ s,Continuous s → (∀ t,s t ∈ U) → c₁ (ι ∘ s) = 0}
  have h4: ∀ x,∃ U ∈ 𝒱,x ∈ U:=fun x => by
    obtain ⟨U,hU,hx,h⟩:=h3 x.1 x.2
    exact ⟨ι ⁻¹' U,⟨hU.preimage hι,fun s hs hst => h _ (hι.comp hs) hst⟩,hx⟩
  cases p with
  | zero =>
    refine ⟨c₁,h1,fun s hs hst => ?_,h2⟩
    obtain ⟨U,hU,hx⟩:=h4 ⟨s (vtx 0),hst _⟩
    refine hU.2 (fun t => ⟨s t,hst t⟩) (hs.subtype_mk _) fun t => ?_
    have: t = vtx 0:=Subsingleton.elim _ _
    rw [this]; exact hx
  | succ p =>
    obtain ⟨b,hb,hb'⟩:=small_acyclic (c:=pull ι c₁) (fun U hU => hU.1) h4
      (fun s hs => h1 (ι ∘ s) (hι.comp hs)) (fun s hs ⟨U,hU,h⟩ => hU.2 s hs h)
    let b': Cochain X p:=fun s => if h: ∀ t,s t ∉ S then b fun t => ⟨s t,h t⟩ else 0
    have h5: b' ∈ V (univ \ S):=fun x hx => by
      obtain ⟨U,hU,hxU⟩:=h4 ⟨x,hx.2⟩
      refine ⟨ι '' U,hS.isOpen_compl.isOpenMap_subtype_val _ hU.1,⟨_,hxU,rfl⟩,fun s hs hst => ?_⟩
      have h: ∀ t,s t ∉ S:=fun t => by obtain ⟨y,_,hy⟩:=hst t; rw [← hy]; exact y.2
      simp only [b']
      rw [dif_pos h]
      refine hb _ (hs.subtype_mk _) ⟨U,hU,fun t => ?_⟩
      obtain ⟨y,hy,hy'⟩:=hst t
      convert hy
      exact Subtype.ext hy'.symm
    refine ⟨c₁ - δ b',fun s hs => ?_,fun s hs hst => ?_,mem_Ex.2 ⟨-b',neg_mem h5,?_⟩⟩
    · change δ (c₁ - δ b') s = 0
      rw [map_sub,δδ,sub_zero]; exact h1 s hs
    · rw [Pi.sub_apply,sub_eq_zero]
      refine (hb' (fun t => ⟨s t,hst t⟩) (hs.subtype_mk _)).symm.trans ?_
      refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
      have h6: ∀ t,(s ∘ stdSimplex.map i.succAbove) t ∉ S:=fun t => hst _
      simp only [b']
      rw [dif_pos h6]; rfl
    · convert h2 using 1
      rw [map_neg]; abel
end MGe
namespace MGe
open OMA.S_mo_362233 MTo MSm Topology Set
variable {X Y: Type} {p q r m n l k: ℕ}
noncomputable def Q: ∀ p,(Fin p → D n) → (Fin p → D n) → Ch n (p+1)
  | 0,_,_ => 0
  | p+1,a,b => cone (a 0) (Finsupp.single b 1 - Finsupp.single a 1 -
      ∑ i: Fin (p+1),(-1: ℝ) ^ (i: ℕ) • Q p (a ∘ i.succAbove) (b ∘ i.succAbove))
lemma bd_Q: ∀ (p: ℕ) (a b: Fin (p+1) → D n),bd (Q (p+1) a b) =
    Finsupp.single b 1 - Finsupp.single a 1 -
      ∑ i: Fin (p+1),(-1: ℝ) ^ (i: ℕ) • Q p (a ∘ i.succAbove) (b ∘ i.succAbove):=by
  intro p
  induction p with
  | zero =>
    intro a b
    have: ∀ i: Fin (0+1),b ∘ i.succAbove = a ∘ i.succAbove:=fun i => Subsingleton.elim _ _
    rw [Q,bd_cone]
    simp [Q,this,bd_single]
  | succ p ih =>
    intro a b
    let φ: Ch (p+1 + 1) p →ₗ[ℝ] Ch n (p+1):=Finsupp.linearCombination ℝ fun w =>
      Q p (fun i => aff a (w i)) (fun i => aff b (w i))
    have h: φ (bd (bd (Finsupp.single vtx 1))) = 0:=by rw [bd_bd,map_zero]
    suffices hz: bd (Finsupp.single b 1 - Finsupp.single a 1 - ∑ i: Fin (p+1 + 1),
        (-1: ℝ) ^ (i: ℕ) • Q (p+1) (a ∘ i.succAbove) (b ∘ i.succAbove)) = 0 by
      rw [Q,bd_cone,hz,map_zero,sub_zero]
    rw [map_sub,map_sub,map_sum,bd_single,bd_single]
    simp only [map_smul,ih,smul_sub,Finset.sum_sub_distrib]
    rw [show ∀ x y z: Ch n (p+1),x - y - (x - y - z) = z by intros; abel]
    simp only [bd_single,map_sum,map_smul,φ,Finsupp.linearCombination_single,one_smul,
      Function.comp_apply,aff_vtx] at h
    exact h
lemma push_Q (w: Fin m → D n): ∀ (p: ℕ) (a b: Fin p → D m),
    push w (Q p a b) = Q p (fun i => aff w (a i)) (fun i => aff w (b i)):=by
  intro p
  induction p with
  | zero => intro a b; simp [Q]
  | succ p ih =>
    intro a b
    simp only [Q,push_cone,map_sub,map_sum,map_smul,push_single,ih]
    rfl
noncomputable def sl (s: D n → Y) (u: Fin m → D n) (h: Fin m → ℝ) (w: D m): Y × ℝ:=
  (s (aff u w),∑ j,w.1 j * h j)
lemma sl_aff (s: D n → Y) (u: Fin m → D n) (h: Fin m → ℝ) (f: Fin l → Fin m):
    sl s u h ∘ aff (fun i => vtx (f i)) = sl s (fun i => u (f i)) fun i => h (f i):=by
  funext w
  refine Prod.ext (congrArg s ?_) ?_
  · rw [← aff_aff]; simp only [aff_vtx]
  · simp only [sl,Function.comp_apply,aff,vtx,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [Pi.single_apply]
lemma sl_const (s: D n → Y) (t: ℝ): sl s vtx (fun _ => t) = fun w => (s w,t):=by
  funext w
  refine Prod.ext (congrArg s (aff_id w)) ?_
  simp only [sl,← Finset.sum_mul,w.2.2,one_mul]
variable [TopologicalSpace X] [TopologicalSpace Y]
lemma continuous_sl {s: D n → Y} (hs: Continuous s) (u: Fin m → D n) (h: Fin m → ℝ):
    Continuous (sl s u h):=
  (hs.comp (continuous_aff u)).prodMk (continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).mul continuous_const)
lemma Ex_pull {O S: Set X} {O' S': Set Y} {g: Y → X} (hO': IsOpen O') (hg: ContinuousOn g O')
    (h: O' ⊆ g ⁻¹' O) (h': O' ∩ g ⁻¹' S ⊆ S'): ∀ {p: ℕ} {c: Cochain X p},c ∈ Ex O S p →
      pull g c ∈ Ex O' S' p
  | 0,_,hc => V_mono (O:=O') (O':=O' ∩ g ⁻¹' O) (fun _ hx => ⟨hx,h hx⟩) (V_pull hc hO' hg)
  | p+1,c,hc => by
    obtain ⟨b,hb,hb'⟩:=mem_Ex.1 hc
    exact mem_Ex.2 ⟨pull g b,V_mono (O:=O' \ S') (O':=O' ∩ g ⁻¹' (O \ S))
      (fun x hx => ⟨hx.1,h hx.1,fun hS => hx.2 (h' ⟨hx.1,hS⟩)⟩) (V_pull hb hO' hg),
      V_mono (O:=O') (O':=O' ∩ g ⁻¹' O) (fun _ hx => ⟨hx,h hx⟩) (V_pull hb' hO' hg)⟩
lemma Cy_pull {O S: Set X} {O' S': Set Y} {g: Y → X} (hO': IsOpen O') (hg: ContinuousOn g O')
    (h: O' ⊆ g ⁻¹' O) (h': O' ∩ g ⁻¹' S ⊆ S') {c: Cochain X p} (hc: c ∈ Cy O S p):
    pull g c ∈ Cy O' S' p:=
  ⟨V_mono (O:=O' \ S') (O':=O' ∩ g ⁻¹' (O \ S))
      (fun x hx => ⟨hx.1,h hx.1,fun hS => hx.2 (h' ⟨hx.1,hS⟩)⟩) (V_pull hc.1 hO' hg),
    V_mono (O:=O') (O':=O' ∩ g ⁻¹' O) (fun _ hx => ⟨hx,h hx⟩) (V_pull (c:=δ c) hc.2 hO' hg)⟩
theorem hom {K: Set Y} (hK: IsClosed K) {c: Cochain (Y × ℝ) p} (hc: c ∈ Cy univ (K ×ˢ univ) p)
    (t₀ t₁: ℝ): pull (fun y => (y,t₁)) c - pull (fun y => (y,t₀)) c ∈ Ex univ K p:=by
  obtain ⟨c',h1,h2,h3⟩:=lift (hK.prod isClosed_univ) hc
  suffices h: pull (fun y => (y,t₁)) c' - pull (fun y => (y,t₀)) c' ∈ Ex univ K p by
    have h4: ∀ t: ℝ,pull (fun y => (y,t)) (c' - c) ∈ Ex univ K p:=fun t =>
      Ex_pull (g:=fun y: Y => (y,t)) (O':=univ) (S':=K) (O:=univ) (S:=K ×ˢ univ)
        isOpen_univ (Continuous.continuousOn (by fun_prop)) (fun _ _ => trivial)
        (fun x hx => hx.2.1) h3
    have:=(Ex univ K p).add_mem ((Ex univ K p).sub_mem h (h4 t₁)) (h4 t₀)
    simpa using this
  let u: ∀ N,Fin (N + N) → D N:=fun N => Fin.append vtx vtx
  let ht: ∀ N,Fin (N + N) → ℝ:=fun N => Fin.append (fun _ => t₀) fun _ => t₁
  let a: ∀ N,Fin N → D (N + N):=fun N i => vtx (Fin.castAdd N i)
  let b: ∀ N,Fin N → D (N + N):=fun N i => vtx (Fin.natAdd N i)
  have key: ∀ s: Simplex Y p,Continuous s → c' (fun w => (s w,t₁)) - c' (fun w => (s w,t₀)) =
      ∑ i: Fin (p+1),(-1: ℝ) ^ (i: ℕ) * ev c' (sl s (u _) (ht _))
        (Q p (a _ ∘ i.succAbove) (b _ ∘ i.succAbove)):=by
    intro s hs
    have h4:=ev_bd h1 (continuous_sl hs (u (p+1)) (ht (p+1))) (Q (p+1) (a _) (b _))
    rw [bd_Q,map_sub,map_sub,ev_single,ev_single,sub_eq_zero,map_sum] at h4
    simp only [map_smul,smul_eq_mul] at h4
    rw [← h4]
    simp only [a,b]
    rw [sl_aff,sl_aff]
    simp only [u,ht,Fin.append_left,Fin.append_right,sl_const]
  cases p with
  | zero =>
    refine fun x _ => ⟨univ,isOpen_univ,trivial,fun s hs _ => ?_⟩
    refine (key s hs).trans (Finset.sum_eq_zero fun i _ => ?_)
    rw [Q,map_zero,mul_zero]
  | succ k =>
    let B: Cochain Y k:=fun s => ev c' (sl s (u _) (ht _)) (Q (k+1) (a _) (b _))
    refine mem_Ex.2 ⟨B,fun x hx => ⟨Kᶜ,hK.isOpen_compl,hx.2,fun s hs hst => ?_⟩,fun x _ =>
      ⟨univ,isOpen_univ,trivial,fun s hs _ => sub_eq_zero.2 ((key s hs).trans ?_)⟩⟩
    · refine ev_zero (A:=univ) (fun w _ => h2 _ ((continuous_sl hs _ _).comp (continuous_aff w))
        fun t ht => hst _ ht.1) (by simp [Finsupp.supported_univ])
    · rw [δ_apply]
      refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
      let f: Fin (k+1 + (k+1)) → Fin (k+1 + 1 + (k+1 + 1)):=
        Fin.append (fun j => Fin.castAdd _ (i.succAbove j)) fun j => Fin.natAdd _ (i.succAbove j)
      have h5: sl (s ∘ stdSimplex.map i.succAbove) (u (k+1)) (ht (k+1)) =
          sl s (u _) (ht _) ∘ aff fun j => vtx (f j):=by
        have h6: ∀ j,ht (k+1) j = ht (k+1 + 1) (f j):=fun j => by
          refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
            simp only [ht,f,Fin.append_left,Fin.append_right]
        rw [sl_aff,map_eq]
        funext w
        refine Prod.ext (congrArg s ?_) (by simp only [sl,h6])
        rw [← aff_aff]
        refine congrArg (fun g => aff g w) (funext fun j => ?_)
        refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
          simp only [u,f,Fin.append_left,Fin.append_right,aff_vtx]
      simp only [B]
      rw [h5,ev_push,push_Q]
      simp only [a,b,aff_vtx,f,Fin.append_left,Fin.append_right,Function.comp_def]
lemma hom_map {F: Y × ℝ → X} (hF: Continuous F) {S: Set X} {K: Set Y} (hK: IsClosed K)
    (hS: ∀ y t,F (y,t) ∈ S → y ∈ K) {c: Cochain X p} (hc: c ∈ Cy univ S p) (t₀ t₁: ℝ):
    pull (fun y => F (y,t₁)) c - pull (fun y => F (y,t₀)) c ∈ Ex univ K p:=
  hom hK (Cy_pull (g:=F) (O:=univ) (O':=univ) (S:=S) (S':=K ×ˢ univ) isOpen_univ
    hF.continuousOn (fun _ _ => trivial)
    (fun y hy => ⟨hS _ _ hy.2,trivial⟩) hc) t₀ t₁
lemma slice {K: Set Y} (hK: IsClosed K) {c: Cochain (Y × ℝ) p} (hc: c ∈ Cy univ (K ×ˢ univ) p)
    (t: ℝ): c - pull (fun y => (y.1,t)) c ∈ Ex univ (K ×ˢ univ) p:=by
  have:=hom_map (F:=fun y: (Y × ℝ) × ℝ => (y.1.1,t + y.2 * (y.1.2 - t))) (by fun_prop)
    (K:=K ×ˢ univ) (hK.prod isClosed_univ) (fun y t h => ⟨h.1,trivial⟩) hc 0 1
  simp only [zero_mul,one_mul,add_zero,add_sub_cancel] at this
  exact this
lemma slice_on {K: Set Y} (hK: IsClosed K) {I: Set ℝ} (hI: IsOpen I) {κ κ': ℝ → ℝ}
    (h1: Continuous κ) (h2: ContinuousOn κ' I) (h3: ∀ t,κ t ∈ I) (h4: ∀ t ∈ I,κ (κ' t) = t)
    {c: Cochain (Y × ℝ) p} (hc: c ∈ Cy (univ ×ˢ I) (K ×ˢ univ) p) {t: ℝ} (ht: t ∈ I):
    c - pull (fun y => (y.1,t)) c ∈ Ex (univ ×ˢ I) (K ×ˢ univ) p:=by
  have h5:=slice hK (Cy_pull (g:=fun y: Y × ℝ => (y.1,κ y.2)) (O':=univ)
    (O:=univ ×ˢ I) (S:=K ×ˢ univ) (S':=K ×ˢ univ) isOpen_univ (by fun_prop) (fun y _ => ⟨trivial,h3 _⟩)
    (fun y hy => ⟨hy.2.1,trivial⟩) hc) (κ' t)
  have h6:=Ex_pull (g:=fun y: Y × ℝ => (y.1,κ' y.2)) (O':=univ ×ˢ I) (S':=K ×ˢ univ)
    (O:=univ) (S:=K ×ˢ univ) (isOpen_univ.prod hI) (continuous_fst.continuousOn.prodMk
      (h2.comp continuous_snd.continuousOn fun y hy => hy.2)) (fun _ _ => trivial)
    (fun y hy => ⟨hy.2.1,trivial⟩) h5
  have h7: c - pull (fun y: Y × ℝ => (y.1,κ (κ' y.2))) c ∈ V (univ ×ˢ I):=fun x hx =>
    ⟨_,isOpen_univ.prod hI,hx,fun s _ hs => by
      have: (fun y: Y × ℝ => (y.1,κ (κ' y.2))) ∘ s = s:=funext fun t =>
        Prod.ext rfl (h4 _ (hs t).2)
      change c s - c (_ ∘ s) = 0
      rw [this,sub_self]⟩
  have h8:=(Ex _ _ p).add_mem h6 (V_le_Ex _ (K ×ˢ univ) p h7)
  convert h8 using 1
  have h9: pull (fun y: Y × ℝ => (y.1,κ' y.2)) (pull (fun y: Y × ℝ => (y.1,κ' t))
      (pull (fun y: Y × ℝ => (y.1,κ y.2)) c)) = pull (fun y => (y.1,t)) c:=by
    change pull (fun y: Y × ℝ => (y.1,κ (κ' t))) c = _
    rw [h4 t ht]
  rw [map_sub,h9]
  change _ = pull (fun y: Y × ℝ => (y.1,κ (κ' y.2))) c - _ + (c - _)
  abel
lemma slice_lt {K: Set Y} (hK: IsClosed K) {a t: ℝ} (ht: t < a)
    {c: Cochain (Y × ℝ) p} (hc: c ∈ Cy (univ ×ˢ Iio a) (K ×ˢ univ) p):
    c - pull (fun y => (y.1,t)) c ∈ Ex (univ ×ˢ Iio a) (K ×ˢ univ) p:=
  slice_on hK isOpen_Iio (κ:=fun x => a - Real.exp x) (κ':=fun x => Real.log (a - x))
    (by fun_prop) (ContinuousOn.log (by fun_prop) fun x hx => (sub_pos.2 hx).ne')
    (fun x => by simpa using Real.exp_pos x)
    (fun x hx => by rw [Real.exp_log (sub_pos.2 hx)]; ring) hc ht
lemma slice_gt {K: Set Y} (hK: IsClosed K) {a t: ℝ} (ht: a < t)
    {c: Cochain (Y × ℝ) p} (hc: c ∈ Cy (univ ×ˢ Ioi a) (K ×ˢ univ) p):
    c - pull (fun y => (y.1,t)) c ∈ Ex (univ ×ˢ Ioi a) (K ×ˢ univ) p:=
  slice_on hK isOpen_Ioi (κ:=fun x => a + Real.exp x) (κ':=fun x => Real.log (x - a))
    (by fun_prop) (ContinuousOn.log (by fun_prop) fun x hx => (sub_pos.2 hx).ne')
    (fun x => by simpa using Real.exp_pos x)
    (fun x hx => by rw [Real.exp_log (sub_pos.2 hx)]; ring) hc ht
lemma extend {O S A: Set X} (hA: closure A ⊆ O): ∀ {p: ℕ} {e: Cochain X p},e ∈ Ex O S p →
    ∃ e',δ e' = 0 ∧ e' ∈ V (univ \ (S ∩ closure A)) ∧ e - e' ∈ V (interior A)
  | 0,e,he => ⟨0,map_zero _,zero_mem _,by
      rw [sub_zero]; exact V_mono ((interior_subset.trans subset_closure).trans hA) he⟩
  | p+1,e,he => by
    obtain ⟨b,hb,hb'⟩:=mem_Ex.1 he
    refine ⟨δ (cut A b),δδ _,V_δ fun x hx => ?_,?_⟩
    · by_cases h: x ∈ closure A
      · exact V_cut A hb x ⟨hA h,fun hS => hx.2 ⟨hS,h⟩⟩
      · exact V_cut_compl A b x h
    · have h1: δ (cut Aᶜ b) ∈ V (interior A):=V_δ (V_mono
        (by rw [closure_compl,compl_compl]) (V_cut_compl Aᶜ b))
      have h2:=(V _).add_mem (V_mono ((interior_subset.trans subset_closure).trans hA) hb') h1
      convert h2 using 1
      have h3:=congrArg δ (cut_compl A b)
      rw [map_add] at h3
      rw [← h3]; abel
lemma V_one {O: Set X} (hO: IsOpen O) {c: Cochain X p} (h: ∀ s,(∀ t,s t ∈ O) → c s = 0):
    c ∈ V O:=fun _ hx => ⟨O,hO,hx,fun s _ => h s⟩
lemma cut_one {A: Set X} {s: Simplex X p} (h: s (vtx 0) ∈ A) (c: Cochain X p):
    cut A c s = c s:=by rw [cut_apply,indicator_of_mem h]; simp
lemma cut_zero {A: Set X} {s: Simplex X p} (h: s (vtx 0) ∉ A) (c: Cochain X p):
    cut A c s = 0:=by rw [cut_apply,indicator_of_notMem h,zero_mul]
abbrev up: Set (Y × ℝ):={y | 0 < y.2}
noncomputable abbrev θ: Cochain (Y × ℝ) 1:=δ (chi up)
lemma cut_up (c: Cochain (Y × ℝ) p) {a: ℝ} (ha: 0 ≤ a):
    cut up c ∈ V (univ ×ˢ Iio (-a)) ∧ c - cut up c ∈ V (univ ×ˢ Ioi a):=
  ⟨V_one (isOpen_univ.prod isOpen_Iio) fun s hs => cut_zero (A:=up) (fun h => by
      have h1: 0 < (s (vtx 0)).2:=h
      have h2: (s (vtx 0)).2 < -a:=(hs (vtx 0)).2
      linarith) c,
    V_one (isOpen_univ.prod isOpen_Ioi) fun s hs => by
      rw [Pi.sub_apply,cut_one (A:=up) (ha.trans_lt (hs _).2),sub_self]⟩
theorem thom_surj {K: Set Y} (hK: IsClosed K) {a: ℝ} (ha: 0 ≤ a): ∀ {p: ℕ}
    {z: Cochain (Y × ℝ) p},z ∈ Cy univ (K ×ˢ Icc (-a) a) p → match p,z with
      | 0,z => z ∈ V univ
      | k+1,z => ∃ v ∈ Cy univ K k,∃ a' ≥ 0,
          z - cu (k+1) θ (pull Prod.fst v) ∈ Ex univ (K ×ˢ Icc (-a') a') (k+1):=by
  intro p z hz
  have hz1: z ∈ Cy univ (K ×ˢ univ) p:=⟨V_sub hz.1 fun x hx => ⟨trivial,fun h =>
    hx.2 ⟨h.1,trivial⟩⟩,hz.2⟩
  have hi: ∀ t: ℝ,Continuous fun y: Y => (y,t):=fun t => by fun_prop
  have hsl: ∀ {q} {c: Cochain (Y × ℝ) q} {O: Set (Y × ℝ)} (t: ℝ),c ∈ V O → (∀ y,(y,t) ∈ O) →
      pull (fun y => (y,t)) c ∈ V univ:=fun t hc hO =>
    V_sub (V_pull hc isOpen_univ (hi t).continuousOn) fun y _ => ⟨trivial,hO y⟩
  have hpr: ∀ {q} {c: Cochain Y q} {O: Set Y},c ∈ V O →
      pull Prod.fst c ∈ V (O ×ˢ (univ: Set ℝ)):=fun hc =>
    V_sub (V_pull hc isOpen_univ continuous_fst.continuousOn) fun y hy => ⟨trivial,hy.1⟩
  have h0: pull (fun y => (y,-a - 1)) z ∈ V univ:=hsl _ hz.1 fun y => ⟨trivial,fun h => by
    have:=h.2.1; simp only at this; linarith⟩
  have h1:=slice hK hz1 (-a - 1)
  have h2: z ∈ Ex univ (K ×ˢ univ) p:=by
    have:=(Ex univ (K ×ˢ univ) p).add_mem h1 (V_le_Ex _ _ _
      (V_sub (hpr h0) fun y _ => ⟨trivial,trivial⟩))
    convert this using 1
    change z = z - pull (fun y => (y.1,-a - 1)) z + pull (fun y => (y.1,-a - 1)) z
    abel
  cases p with
  | zero => exact h2
  | succ k =>
    obtain ⟨e,he,he'⟩:=mem_Ex.1 h2
    let u:=pull (fun y => (y,-a - 1)) e
    have hu: u ∈ Cy univ K k:=⟨V_sub (V_pull he isOpen_univ (hi _).continuousOn)
      fun y hy => ⟨trivial,trivial,fun h => hy.2 h.1⟩,by
        have:=(V univ).sub_mem h0 (hsl (-a - 1) he' fun y => trivial)
        rw [map_sub,sub_sub_cancel] at this; exact this⟩
    let e₁:=e - pull Prod.fst u
    have h3: z - δ e₁ ∈ V univ:=by
      have:=(V univ).add_mem he' (V_sub (hpr hu.2) fun y _ => ⟨trivial,trivial⟩)
      convert this using 1
      simp only [e₁,map_sub]
      change _ = _ + δ (pull Prod.fst u); abel
    have h4: e₁ ∈ V (univ \ (K ×ˢ univ)):=sub_mem he
      (V_sub (hpr hu.1) fun y hy => ⟨⟨trivial,fun h => hy.2 ⟨h,trivial⟩⟩,trivial⟩)
    have h5: ∀ {O: Set (Y × ℝ)},z ∈ V O → δ e₁ ∈ V O:=fun hO => by
      have:=sub_mem hO (V_mono (subset_univ _) h3)
      rwa [sub_sub_cancel] at this
    have hO: ∀ {I: Set ℝ},(∀ t ∈ I,t ∉ Icc (-a) a) → e₁ ∈ Cy (univ ×ˢ I) (K ×ˢ univ) k:=
      fun hI => ⟨V_sub h4 fun x hx => ⟨trivial,hx.2⟩,
        h5 (V_sub hz.1 fun x hx => ⟨trivial,fun h => hI _ hx.2 h.2⟩)⟩
    have h6:=slice_lt hK (a:=-a) (t:=-a - 1) (by linarith)
      (hO fun t ht h => absurd h.1 (not_le.2 ht))
    have h7: pull (fun y: Y × ℝ => (y.1,-a - 1)) e₁ = 0:=by
      funext s
      exact sub_self (e fun t => ((s t).1,-a - 1))
    rw [h7,sub_zero] at h6
    let v:=pull (fun y => (y,a+1)) e₁
    have hv: v ∈ Cy univ K k:=⟨V_sub (V_pull h4 isOpen_univ (hi _).continuousOn)
      fun y hy => ⟨trivial,trivial,fun h => hy.2 h.1⟩,hsl (c:=δ e₁) (a+1)
        (h5 hz.1) fun y => ⟨trivial,fun h => by have:=h.2.2; simp only at this; linarith⟩⟩
    have h8:=slice_gt hK (a:=a) (t:=a+1) (by linarith)
      (hO fun t ht h => absurd h.2 (not_le.2 ht))
    obtain ⟨f,hf1,hf2,hf3⟩:=extend (A:=univ ×ˢ Iic (-a - 1)) (by
      rw [(isClosed_univ.prod isClosed_Iic).closure_eq]
      exact prod_mono_right fun t ht => by rw [mem_Iio]; have: t ≤ _:=ht; linarith) h6
    obtain ⟨g,hg1,hg2,hg3⟩:=extend (A:=univ ×ˢ Ici (a+1)) (by
      rw [(isClosed_univ.prod isClosed_Ici).closure_eq]
      exact prod_mono_right fun t ht => by rw [mem_Ioi]; have: _ ≤ t:=ht; linarith) h8
    rw [(isClosed_univ.prod isClosed_Iic).closure_eq] at hf2
    rw [(isClosed_univ.prod isClosed_Ici).closure_eq] at hg2
    rw [interior_prod_eq,interior_univ,interior_Iic] at hf3
    rw [interior_prod_eq,interior_univ,interior_Ici] at hg3
    let P:=pull (Prod.fst: Y × ℝ → Y) v
    have hP: P ∈ V (Kᶜ ×ˢ (univ: Set ℝ)):=
      V_sub (hpr hv.1) fun y hy => ⟨⟨trivial,hy.1⟩,trivial⟩
    have hc:=cut_up P (a:=a+1) (by linarith)
    refine ⟨v,hv,a+1,by linarith,mem_Ex.2 ⟨e₁ - cut up P - f - g,fun x hx => ?_,?_⟩⟩
    · by_cases hxK: x.1 ∈ K
      · rcases not_and_or.1 fun h: -(a+1) ≤ x.2 ∧ x.2 ≤ a+1 => hx.2 ⟨hxK,h⟩ with h | h
        · have h: x.2 < -a - 1:=by linarith [not_le.1 h]
          have h9:=sub_mem (sub_mem hf3 (V_sub hc.1 fun y hy => ⟨trivial,by
            have: y.2 < _:=hy.2; rw [mem_Iio]; linarith⟩)) (V_sub hg2 fun y hy => ⟨trivial,fun h => by
              have h1: a+1 ≤ y.2:=h.2.2; have h2: y.2 < -a - 1:=hy.2; linarith⟩)
          convert h9 x ⟨trivial,h⟩ using 1
          abel
        · have h: a+1 < x.2:=not_le.1 h
          have h9:=sub_mem (add_mem hg3 hc.2) (V_sub hf2 fun y hy => ⟨trivial,fun h => by
              have h1: y.2 ≤ -a - 1:=h.2.2; have h2: a+1 < y.2:=hy.2; linarith⟩)
          convert h9 x ⟨trivial,h⟩ using 1
          change _ = e₁ - P - g + (P - cut up P) - f
          abel
      · have h10: ∀ {q: ℕ} {S: Set ℝ} {c: Cochain (Y × ℝ) q},
            c ∈ V (univ \ (K ×ˢ univ ∩ univ ×ˢ S)) → c ∈ V {x}:=fun hc =>
          V_pt.2 (hc x ⟨trivial,fun h => hxK h.1.1⟩)
        exact V_pt.1 (sub_mem (sub_mem (sub_mem (V_pt.2 (h4 x ⟨trivial,fun h => hxK h.1⟩))
          (V_cut _ (V_pt.2 (hP x ⟨hxK,trivial⟩)))) (h10 hf2)) (h10 hg2))
    · have h11: δ P ∈ V univ:=V_sub (hpr hv.2) fun y _ => ⟨trivial,trivial⟩
      have:=add_mem h3 (V_cut up h11)
      convert this using 1
      simp only [map_sub,δ_cut,hf1,hg1,sub_zero,e₁,P]
      abel
theorem thom_inj {K: Set Y} (hK: IsClosed K) {a: ℝ} (ha: 0 ≤ a) {v: Cochain Y k}
    (hv: v ∈ Cy univ K k)
    (h: cu (k+1) θ (pull Prod.fst v) ∈ Ex univ (K ×ˢ Icc (-a) a) (k+1)): v ∈ Ex univ K k:=by
  obtain ⟨w,hw,hw'⟩:=mem_Ex.1 h
  let P:=pull (Prod.fst: Y × ℝ → Y) v
  have hpr: ∀ {q} {c: Cochain Y q} {O: Set Y},c ∈ V O →
      pull Prod.fst c ∈ V (O ×ˢ (univ: Set ℝ)):=fun hc =>
    V_sub (V_pull hc isOpen_univ continuous_fst.continuousOn) fun y hy => ⟨trivial,hy.1⟩
  have h1: cut up P - w ∈ Cy univ (K ×ˢ univ) k:=by
    refine ⟨sub_mem (V_cut _ (V_sub (hpr hv.1) fun y hy =>
      ⟨⟨trivial,fun h => hy.2 ⟨h,trivial⟩⟩,trivial⟩))
      (V_sub hw fun y hy => ⟨trivial,fun h => hy.2 ⟨h.1,trivial⟩⟩),?_⟩
    change δ (cut up P - w) ∈ V univ
    have:=add_mem hw' (V_cut up (V_sub (hpr hv.2) fun y _ => ⟨trivial,trivial⟩):
      cut up (δ P) ∈ V univ)
    convert this using 1
    rw [map_sub,δ_cut]; abel
  have h2:=hom hK h1 (-a - 1) (a+1)
  have hsl: ∀ {q} {c: Cochain (Y × ℝ) q} {O: Set (Y × ℝ)} (t: ℝ),c ∈ V O → (∀ y,(y,t) ∈ O) →
      pull (fun y => (y,t)) c ∈ V univ:=fun t hc hO =>
    V_sub (V_pull hc isOpen_univ (Continuous.continuousOn (by fun_prop)))
      fun y _ => ⟨trivial,hO y⟩
  have hc:=cut_up P ha
  have h3:=hsl (a+1) hc.2 fun y => ⟨trivial,by simp⟩
  have h4:=hsl (-a - 1) hc.1 fun y => ⟨trivial,by simp⟩
  have h5:=hsl (a+1) hw fun y => ⟨trivial,fun h => by
    have:=h.2.2; simp only at this; linarith⟩
  have h6:=hsl (-a - 1) hw fun y => ⟨trivial,fun h => by
    have:=h.2.1; simp only at this; linarith⟩
  have:=add_mem h2 (V_le_Ex univ K k (add_mem (add_mem h3 h5) (sub_mem h4 h6)))
  convert this using 1
  simp only [map_sub]
  change v = _ - (_ - _) + (v - _ + _ + _)
  abel
end MGe
namespace MGe
open OMA.S_mo_362233 MTo MSm Topology Set
variable {X Y: Type} {p q m n k: ℕ}
def one: Cochain X 0:=fun _ => 1
lemma cu_one (c: Cochain X p): cu p one c = c:=by
  funext s; simp only [cu_apply,one,one_mul,zero_add,ps_id]
lemma one_cu (c: Cochain X p): cu p c one = c:=by
  funext s; simp only [cu_apply,one,mul_one,ps_id]
lemma δ_const (γ: ℝ): δ (fun _ => γ: Cochain X p) = fun _ => if Even p then 0 else γ:=by
  funext s
  rw [δ_apply,← Finset.sum_mul,Fin.sum_neg_one_pow]
  by_cases h: Even p <;> simp [h,parity_simps]
lemma δ_one: δ (one: Cochain X 0) = 0:=
  (δ_const 1).trans (funext fun _ => if_pos (by simp))
noncomputable def ω: ∀ n,(Fin n → Cochain X 0) → Cochain X n
  | 0,_ => one
  | n+1,a => cu (n+1) (δ (a 0)) (ω n fun i => a i.succ)
lemma δ_ω: ∀ (n: ℕ) (a: Fin n → Cochain X 0),δ (ω n a) = 0
  | 0,_ => δ_one
  | n+1,a => by rw [ω,δ_cu (by omega),δδ,δ_ω n]; simp
lemma pull_ω (g: Y → X): ∀ (n: ℕ) (a: Fin n → Cochain X 0),
    pull g (ω n a) = ω n fun i => pull g (a i)
  | 0,_ => rfl
  | n+1,a => by rw [ω,pull_cu,pull_ω g n,ω,δ_pull]
variable [TopologicalSpace X] [TopologicalSpace Y]
lemma V_ω {O: Set X}: ∀ {n: ℕ} {a: Fin n → Cochain X 0} (j: Fin n),δ (a j) ∈ V O → ω n a ∈ V O
  | 0,_,j,_ => j.elim0
  | n+1,a,j,h => by
    rw [ω]
    refine Fin.cases (fun h => V_cul h _) (fun j h => V_cur _ (V_ω (a:=fun i => a i.succ) j h)) j h
lemma Ex_sub {O O' S: Set X} (h: O' ⊆ O): ∀ p,Ex O S p ≤ Ex O' S p
  | 0 => V_mono h
  | _ + 1 => sup_le_sup (V_mono h) (Submodule.map_mono (V_mono fun _ hx => ⟨h hx.1,hx.2⟩))
lemma cu_Ex_r {O O' S S': Set X} (hm: m = p + q) {e: Cochain X q} (he: e ∈ Ex O S' q)
    {z: Cochain X p} (hz: δ z ∈ V O') (h: ∀ x ∈ O',Van z x ∨ x ∈ O ∧ (x ∉ S → x ∉ S')):
    cu m z e ∈ Ex O' S m:=by
  have key: ∀ {l} {c: Cochain X q},c ∈ V O → cu l z c ∈ V O':=fun hc x hx =>
    V_pt.1 ((h x hx).elim (fun h => V_cul (V_pt.2 h) _) fun h => V_cur _ (V_pt.2 (hc x h.1)))
  cases q with
  | zero => exact V_le_Ex _ _ _ (key he)
  | succ q =>
    obtain ⟨m,rfl⟩: ∃ l,m = l+1:=⟨p + q,by omega⟩
    obtain ⟨b,hb,hb'⟩:=mem_Ex.1 he
    refine mem_Ex.2 ⟨(-1: ℝ) ^ p • cu m z b,Submodule.smul_mem _ _ fun x hx =>
      V_pt.1 ((h x hx.1).elim (fun h => V_cul (V_pt.2 h) _)
      fun h => V_cur _ (V_pt.2 (hb x ⟨h.1,h.2 hx.2⟩))),?_⟩
    have:=sub_mem (key (l:=m+1) hb') (Submodule.smul_mem _ ((-1: ℝ) ^ p)
      (V_cul (n:=m+1) hz b))
    convert this using 1
    have h2: ((-1: ℝ) ^ p) * (-1) ^ p = 1:=by rw [← mul_pow]; simp
    rw [map_smul,δ_cu (by omega),map_sub,smul_add,smul_smul,h2,one_smul]; abel
lemma ω_diff {O: Set X}: ∀ (n: ℕ) (a a': Fin n → Cochain X 0) (r κ: Fin n → ℝ) {S: Set X},
    (∀ x ∈ O,x ∉ S → ∀ i,Van (a i - r i • a' i - κ i • one) x ∨
      ∃ j ≠ i,Van (δ (a j)) x ∧ Van (δ (a' j)) x) → ω n a - (∏ i,r i) • ω n a' ∈ Ex O S n
  | 0,a,a',r,κ,S,h => by simp [ω]
  | n+1,a,a',r,κ,S,h => by
    have h1:=ω_diff n (fun i => a i.succ) (fun i => a' i.succ) (fun i => r i.succ)
      (fun i => κ i.succ) (S:=S ∪ {x | Van (δ (a 0)) x}) fun x hx hS i => by
        refine (h x hx (fun h => hS (Or.inl h)) i.succ).imp id ?_
        rintro ⟨j,hj,h1,h2⟩
        obtain ⟨j,rfl⟩:=Fin.exists_succ_eq.2 (show j ≠ 0 by
          rintro rfl; exact hS (Or.inr h1))
        exact ⟨j,fun h => hj (h ▸ rfl),h1,h2⟩
    have h2:=cu_Ex_r (m:=n+1) (z:=δ (a 0)) (S:=S) (O':=O) (by omega) h1 (by simp)
      fun x hx => or_iff_not_imp_left.2 fun h => ⟨hx,fun hS hS' => hS'.elim hS h⟩
    have h3: cu (n+1) (δ (a 0) - r 0 • δ (a' 0)) (ω n fun i => a' i.succ) ∈ Ex O S (n+1):=by
      refine mem_Ex.2 ⟨cu n (a 0 - r 0 • a' 0 - κ 0 • one) (ω n fun i => a' i.succ),fun x hx => ?_,?_⟩
      · refine V_pt.1 ((h x hx.1 hx.2 0).elim (fun h => V_cul (V_pt.2 h) _) ?_)
        rintro ⟨j,hj,-,h2⟩
        obtain ⟨j,rfl⟩:=Fin.exists_succ_eq.2 hj
        exact V_cur _ (V_ω (a:=fun i => a' i.succ) j (V_pt.2 h2))
      · rw [δ_cu (by omega),δ_ω]
        simp [δ_one]
    have h4:=add_mem h2 (Submodule.smul_mem _ (∏ i: Fin n,r i.succ) h3)
    convert h4 using 1
    rw [ω,ω,Fin.prod_univ_succ,map_sub,map_sub,map_smul,map_smul,LinearMap.sub_apply,
      LinearMap.smul_apply,smul_sub,smul_smul,mul_comm (r 0)]
    abel
abbrev po (f: X → ℝ): Set X:={x | 0 < f x}
lemma chi_pos {f: X → ℝ} {N: Set X} (hN: IsOpen N) (hf: ContinuousOn f N) {x: X} (hx: x ∈ N)
    (h: 0 < f x): Van (chi (po f) - one) x:=
  ⟨N ∩ f ⁻¹' Ioi 0,hf.isOpen_inter_preimage hN isOpen_Ioi,⟨hx,h⟩,fun s _ hs => by
    rw [Pi.sub_apply,chi,cut_one (A:=po f) (hs _).2]; exact sub_self _⟩
lemma chi_neg {f: X → ℝ} {N: Set X} (hN: IsOpen N) (hf: ContinuousOn f N) {x: X} (hx: x ∈ N)
    (h: f x < 0): Van (chi (po f)) x:=
  ⟨N ∩ f ⁻¹' Iio 0,hf.isOpen_inter_preimage hN isOpen_Iio,⟨hx,h⟩,fun s _ hs =>
    cut_zero (A:=po f) (fun h => by
      have h1: 0 < f (s (vtx 0)):=h
      have h2: f (s (vtx 0)) < 0:=(hs (vtx 0)).2
      linarith) _⟩
lemma chi_ne {f: X → ℝ} {N: Set X} (hN: IsOpen N) (hf: ContinuousOn f N) {x: X} (hx: x ∈ N)
    (h: f x ≠ 0): Van (δ (chi (po f))) x:=by
  rcases lt_or_gt_of_ne h with h | h
  · exact V_pt.1 (V_δ (V_pt.2 (chi_neg hN hf hx h)))
  · have:=V_δ (V_pt.2 (chi_pos hN hf hx h))
    rw [map_sub,δ_one,sub_zero] at this
    exact V_pt.1 this
lemma chi_same {f f': X → ℝ} {N: Set X} (hN: IsOpen N) (hf: ContinuousOn f N)
    (hf': ContinuousOn f' N) {x: X} (hx: x ∈ N) (h: 0 < f x * f' x):
    Van (chi (po f) - (1: ℝ) • chi (po f') - (0: ℝ) • one) x:=by
  rw [one_smul,zero_smul,sub_zero]
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with h | h
  · have:=sub_mem (V_pt.2 (chi_pos hN hf hx h.1)) (V_pt.2 (chi_pos hN hf' hx h.2))
    rw [sub_sub_sub_cancel_right] at this; exact V_pt.1 this
  · exact V_pt.1 (sub_mem (V_pt.2 (chi_neg hN hf hx h.1)) (V_pt.2 (chi_neg hN hf' hx h.2)))
noncomputable abbrev Ω (f: X → E n): Cochain X n:=ω n fun i => chi (po fun x => f x i)
lemma pull_Ω (g: Y → X) (f: X → E n): pull g (Ω f) = Ω fun y => f (g y):=by
  rw [Ω,pull_ω]; rfl
lemma V_Ω {f: X → E n} {N: Set X} (hN: IsOpen N) (hf: ContinuousOn f N):
    Ω f ∈ V (N \ {x | f x = 0}):=fun x hx => by
  obtain ⟨j,hj⟩:=Function.ne_iff.1 hx.2
  exact V_pt.1 (V_ω j (V_pt.2 (chi_ne hN ((continuous_apply j).comp_continuousOn hf) hx.1 hj)))
lemma Ω_same {O S: Set X} (hO: IsOpen O) {f f': X → E n} (hf: ContinuousOn f O)
    (hf': ContinuousOn f' O) (h: ∀ x ∈ O,x ∉ S → ∃ j,0 < f x j * f' x j):
    Ω f - Ω f' ∈ Ex O S n:=by
  have:=ω_diff n (fun i => chi (po fun x => f x i)) (fun i => chi (po fun x => f' x i)) (fun _ => 1)
    (fun _ => 0) (O:=O) (S:=S) fun x hx hS i => by
      obtain ⟨j,hj⟩:=h x hx hS
      have h1:=(continuous_apply j).comp_continuousOn hf
      have h2:=(continuous_apply j).comp_continuousOn hf'
      by_cases hij: j = i
      · subst hij; exact Or.inl (chi_same hO h1 h2 hx hj)
      · exact Or.inr ⟨j,hij,chi_ne hO h1 hx (left_ne_zero_of_mul hj.ne'),
          chi_ne hO h2 hx (right_ne_zero_of_mul hj.ne')⟩
  simpa using this
noncomputable def sg (x: ℝ): ℝ:=x / |x|
lemma sg_mul (x y: ℝ): sg (x * y) = sg x * sg y:=by
  rw [sg,abs_mul,mul_div_mul_comm]; rfl
lemma sg_pos {x: ℝ} (h: 0 < x): sg x = 1:=by rw [sg,abs_of_pos h,div_self h.ne']
open Matrix in
theorem Ω_lin (M: Matrix (Fin n) (Fin n) ℝ) (hM: M.det ≠ 0):
    Ω (fun x: E n => M *ᵥ x) - sg M.det • Ω (fun x: E n => x) ∈ Ex univ {0} n:=by
  have hc: ∀ M: Matrix (Fin n) (Fin n) ℝ,Continuous fun x: E n => M *ᵥ x:=fun M => by fun_prop
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero (fun M =>
    Ω (fun x: E n => M *ᵥ x) - sg M.det • Ω (fun x: E n => x) ∈ Ex univ {0} n) M hM
    (fun d hd => ?_) (fun t => ?_) (fun A B hA hB h1 h2 => ?_)
  · rw [det_diagonal] at hd ⊢
    have h1: sg (∏ i,d i) = ∏ i,sg (d i):=by
      simp only [sg,Finset.prod_div_distrib,Finset.abs_prod]
    rw [h1]
    refine ω_diff n _ _ _ (fun i => if 0 < d i then 0 else 1) fun x _ hx i => ?_
    obtain ⟨j,hj⟩:=Function.ne_iff.1 hx
    have hdj: d j ≠ 0:=fun h => hd (Finset.prod_eq_zero (Finset.mem_univ j) h)
    have c1: ∀ j,ContinuousOn (fun x: E n => (diagonal d *ᵥ x) j) univ:=fun j =>
      ((continuous_apply j).comp (hc _)).continuousOn
    have c2: ∀ j,ContinuousOn (fun x: E n => x j) univ:=fun j => (continuous_apply j).continuousOn
    by_cases hij: j = i
    · subst hij
      left
      by_cases hd0: 0 < d j
      · have h2: (po fun x: E n => (diagonal d *ᵥ x) j) = po fun x: E n => x j:=by
          ext x; simp [mulVec_diagonal,hd0]
        rw [h2,sg_pos hd0,if_pos hd0]
        simpa using V_pt.1 (zero_mem _)
      · have hd1: d j < 0:=lt_of_le_of_ne (not_lt.1 hd0) hdj
        have h2: sg (d j) = -1:=by rw [sg,abs_of_neg hd1,div_neg,div_self hdj]
        rw [h2,if_neg hd0,one_smul,neg_smul,one_smul,sub_neg_eq_add]
        rcases lt_or_gt_of_ne hj with h | h
        · have:=add_mem (V_pt.2 (chi_pos isOpen_univ (c1 j) (mem_univ x)
            (by rw [mulVec_diagonal]; exact mul_pos_of_neg_of_neg hd1 h)))
            (V_pt.2 (chi_neg isOpen_univ (c2 j) (mem_univ x) h))
          refine V_pt.1 ?_
          convert this using 1; abel
        · have:=add_mem (V_pt.2 (chi_neg isOpen_univ (c1 j) (mem_univ x)
            (by rw [mulVec_diagonal]; exact mul_neg_of_neg_of_pos hd1 h)))
            (V_pt.2 (chi_pos isOpen_univ (c2 j) (mem_univ x) h))
          refine V_pt.1 ?_
          convert this using 1; abel
    · exact Or.inr ⟨j,hij,chi_ne isOpen_univ (c1 j) (mem_univ x)
        (by rw [mulVec_diagonal]; exact mul_ne_zero hdj hj),chi_ne isOpen_univ (c2 j) (mem_univ x) hj⟩
  · rw [TransvectionStruct.det,sg_pos one_pos,one_smul]
    have ht: ∀ (x: E n) i,(t.toMatrix *ᵥ x) i = x i + if i = t.i then t.c * x t.j else 0:=by
      intro x i
      rw [TransvectionStruct.toMatrix,transvection,add_mulVec,one_mulVec,Pi.add_apply]
      congr 1
      simp only [mulVec,dotProduct,single_apply,ite_and,ite_mul,zero_mul,Finset.sum_ite_eq,
        Finset.mem_univ,if_true]
      by_cases h: i = t.i
      · subst h; simp
      · simp [h,Ne.symm h]
    refine Ω_same isOpen_univ (hc _).continuousOn continuous_id.continuousOn fun x _ hx => ?_
    obtain ⟨j,hj⟩:=Function.ne_iff.1 hx
    by_cases h1: ∃ j ≠ t.i,x j ≠ 0
    · obtain ⟨j,hj,hj'⟩:=h1
      exact ⟨j,by rw [ht,if_neg hj,add_zero]; exact mul_self_pos.2 hj'⟩
    · push Not at h1
      have h2: j = t.i:=by by_contra h; exact hj (h1 j h)
      exact ⟨j,by rw [ht,h1 t.j t.hij.symm,mul_zero,ite_self,add_zero]; exact mul_self_pos.2 hj⟩
  · rw [det_mul,sg_mul]
    have hB0: ∀ x,B *ᵥ x = 0 → x = 0:=fun x hx => by
      by_contra h
      exact hB (exists_mulVec_eq_zero_iff.1 ⟨x,h,hx⟩)
    have h3:=Ex_pull (g:=fun x: E n => B *ᵥ x) (O':=univ) (S':={0}) (O:=univ)
      (S:={0}) isOpen_univ (hc B).continuousOn (fun _ _ => trivial) (fun x hx => hB0 x hx.2) h1
    rw [map_sub,map_smul,pull_Ω,pull_Ω] at h3
    have h4:=add_mem h3 (Submodule.smul_mem _ (sg A.det) h2)
    convert h4 using 1
    simp only [mulVec_mulVec,smul_sub,smul_smul]
    abel
theorem Ω_diff {G: E n → E n} {O: Set (E n)} (hO: IsOpen O) {x₀: E n} (hx: x₀ ∈ O)
    (hG: ContinuousOn G O) (h0: G x₀ = 0) {L: E n →L[ℝ] E n} (hL: HasFDerivAt G L x₀)
    (hdet: 0 < LinearMap.det L.toLinearMap):
    ∃ O' ⊆ O,IsOpen O' ∧ x₀ ∈ O' ∧ Ω G - Ω (fun x => x - x₀) ∈ Ex O' {x₀} n:=by
  obtain ⟨c,hc,hcL⟩: ∃ c > 0,∀ v,c * ‖v‖ ≤ ‖L v‖:=by
    have h1: Function.Injective L.toLinearMap:=
      (LinearMap.equivOfDetNeZero L.toLinearMap hdet.ne').injective
    obtain ⟨K,hK,h2⟩:=(LinearMap.injective_iff_antilipschitz L.toLinearMap).1 h1
    refine ⟨(K: ℝ)⁻¹,by positivity,fun v => ?_⟩
    have:=h2.le_mul_dist v 0
    rw [map_zero,dist_zero_right,dist_zero_right] at this
    rw [inv_mul_le_iff₀ (by positivity)]; exact this
  have h1:=(hasFDerivAt_iff_isLittleO.1 hL).def (half_pos hc)
  obtain ⟨O₁,hO₁,hO₁',hx₁⟩:=eventually_nhds_iff.1 h1
  refine ⟨O ∩ O₁,inter_subset_left,hO.inter hO₁',⟨hx,hx₁⟩,?_⟩
  have h2: Ω G - Ω (fun x => L (x - x₀)) ∈ Ex (O ∩ O₁) {x₀} n:=by
    refine Ω_same (hO.inter hO₁') (hG.mono inter_subset_left)
      (Continuous.continuousOn (by fun_prop)) fun x hx hS => ?_
    have hv: 0 < ‖x - x₀‖:=norm_pos_iff.2 (sub_ne_zero.2 hS)
    have h3:=hcL (x - x₀)
    have: Nonempty (Fin n):=by
      by_contra h
      rw [not_nonempty_iff] at h
      exact hS (Subsingleton.elim _ _)
    obtain ⟨j,-,hj⟩:=Finset.exists_max_image Finset.univ (fun j => ‖L (x - x₀) j‖) Finset.univ_nonempty
    have h4: ‖L (x - x₀)‖ ≤ |L (x - x₀) j|:=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => hj i (Finset.mem_univ i)
    have h5:=(norm_le_pi_norm (G x - G x₀ - L (x - x₀)) j).trans (hO₁ x hx.2)
    rw [h0,sub_zero,Pi.sub_apply,Real.norm_eq_abs] at h5
    refine ⟨j,?_⟩
    have h6: c * ‖x - x₀‖ ≤ |L (x - x₀) j|:=h3.trans h4
    have h7: 0 < c * ‖x - x₀‖:=by positivity
    rcases abs_cases (L (x - x₀) j) with h | h <;> rcases abs_le.1 h5 with ⟨h8,h9⟩
    · exact mul_pos (by linarith) (by linarith)
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have h3:=Ω_lin (LinearMap.toMatrix' L.toLinearMap) (by rw [LinearMap.det_toMatrix']; exact hdet.ne')
  rw [LinearMap.det_toMatrix',sg_pos hdet,one_smul] at h3
  have h4:=Ex_pull (g:=fun x: E n => x - x₀) (O':=O ∩ O₁) (S':={x₀}) (O:=univ) (S:={0})
    (hO.inter hO₁') (Continuous.continuousOn (by fun_prop)) (fun _ _ => trivial) (fun x hx => sub_eq_zero.1 hx.2) h3
  rw [map_sub,pull_Ω,pull_Ω] at h4
  have h5:=add_mem h2 h4
  convert h5 using 1
  have: ∀ v,(LinearMap.toMatrix' L.toLinearMap).mulVec v = L v:=fun v => by
    rw [← Matrix.toLin'_apply,Matrix.toLin'_toMatrix']; rfl
  simp only [this]
  abel
end MGe
namespace MGe
open OMA.S_mo_362233 MTo MSm Topology Set
variable {X Y: Type} {p q m n k: ℕ}
lemma fsep {C: Type*} [AddCommGroup C] [Module ℝ C] (U: Submodule ℝ C) {x: C} (hx: x ∉ U):
    ∃ f: C →ₗ[ℝ] ℝ,(∀ u ∈ U,f u = 0) ∧ f x = 1:=by
  obtain ⟨f,h1,h2⟩:=Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  refine ⟨(f x)⁻¹ • f,fun u hu => ?_,by simp [h1]⟩
  have: f u ∈ U.map f:=⟨u,hu,rfl⟩
  rw [h2,Submodule.mem_bot] at this
  simp [this]
section
variable [TopologicalSpace X]
lemma const_Ex (x₀: X) (γ: ℝ) (h: (fun _ => γ: Cochain X (k+1)) ∈ Cy univ univ (k+1)):
    (fun _ => γ: Cochain X (k+1)) ∈ Ex univ univ (k+1):=by
  by_cases hk: Even k
  · have h1: δ (fun _ => γ: Cochain X (k+1)) = fun _ => γ:=by
      rw [δ_const]; simp [hk,parity_simps]
    have h2:=h.2
    change δ _ ∈ V univ at h2
    rw [h1] at h2
    obtain ⟨U,_,hU,h3⟩:=h2 x₀ trivial
    have h4: γ = 0:=h3 (fun _ => x₀) continuous_const fun _ => hU
    rw [h4]; exact zero_mem _
  · refine mem_Ex.2 ⟨fun _ => γ,fun x hx => absurd trivial hx.2,?_⟩
    rw [δ_const,if_neg hk,sub_self]; exact zero_mem _
lemma contr {c: Cochain (E n) p} (hc: c ∈ Cy univ univ p):
    c - (fun _ => c fun _ => 0) ∈ Ex univ univ p:=by
  have:=hom_map (F:=fun y: E n × ℝ => y.2 • y.1) (S:=univ) (K:=univ) (by fun_prop)
    isClosed_univ (fun _ _ _ => trivial) hc 0 1
  simp only [one_smul,zero_smul] at this
  exact this
lemma contr_pos {c: Cochain (E n) (k+1)} (hc: c ∈ Cy univ univ (k+1)):
    c ∈ Ex univ univ (k+1):=by
  have h1:=contr hc
  have h2:=const_Ex (0: E n) (c fun _ => 0) (by
    have:=sub_mem hc (Ex_le_Cy _ _ _ h1)
    rwa [sub_sub_cancel] at this)
  have:=add_mem h1 h2
  rwa [sub_add_cancel] at this
end
def bx (n: ℕ) (a: ℝ): Set (E n):={x | ∀ i,x i ∈ Icc (-a) a}
lemma bx_closed (n: ℕ) (a: ℝ): IsClosed (bx n a):=by
  simp only [bx,setOf_forall]
  exact isClosed_iInter fun i => isClosed_Icc.preimage (continuous_apply i)
lemma bx_mono {a b: ℝ} (h: a ≤ b): bx n a ⊆ bx n b:=fun _ hx i =>
  ⟨by linarith [(hx i).1],(hx i).2.trans h⟩
lemma bx_zero {a: ℝ}: bx 0 a = univ:=eq_univ_of_forall fun _ i => i.elim0
noncomputable def ωq (n q: ℕ): Cochain (E n) q:=
  if h: n = q then h ▸ Ω (fun x: E n => x) else 0
lemma ωq_self (n: ℕ): ωq n n = Ω (fun x: E n => x):=by simp [ωq]
abbrev glu (y: E n × ℝ): E (n+1):=Fin.cons y.2 y.1
abbrev spl (x: E (n+1)): E n × ℝ:=(Fin.tail x,x 0)
lemma pull_glu: pull glu (Ω fun x: E (n+1) => x) =
    cu (n+1) θ (pull Prod.fst (Ω fun x: E n => x)):=by
  rw [Ω,pull_ω,pull_Ω]; rfl
lemma pull_ωq: pull glu (ωq (n+1) (k+1)) = cu (k+1) θ (pull Prod.fst (ωq n k)):=by
  by_cases h: n = k
  · subst h; rw [ωq_self,ωq_self,pull_glu]
  · simp [ωq,h]
lemma cont_glu: Continuous (glu: E n × ℝ → E (n+1)):=
  continuous_pi fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [glu] using continuous_snd
    · change Continuous fun y: E n × ℝ => y.1 i; fun_prop
lemma cont_spl: Continuous (spl: E (n+1) → E n × ℝ):=
  (continuous_pi fun i => continuous_apply _).prodMk (continuous_apply 0)
lemma glu_spl (x: E (n+1)): glu (spl x) = x:=Fin.cons_self_tail x
lemma glu_bx {a: ℝ} {y: E n × ℝ}: glu y ∈ bx (n+1) a ↔ y ∈ bx n a ×ˢ Icc (-a) a:=by
  constructor
  · exact fun h => ⟨fun i => by simpa [glu] using h i.succ,by simpa [glu] using h 0⟩
  · intro h i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [glu] using h.2
    · simpa [glu] using h.1 i
lemma θ_off {x: Y × ℝ} [TopologicalSpace Y] (h: x.2 ≠ 0): Van θ x:=
  chi_ne (f:=Prod.snd) isOpen_univ continuous_snd.continuousOn trivial h
theorem box: ∀ (n q: ℕ) (a: ℝ),0 ≤ a → ∀ z: Cochain (E n) q,z ∈ Cy univ (bx n a) q →
    ∃ a' ≥ 0,∃ r: ℝ,z - r • ωq n q ∈ Ex univ (bx n a') q:=by
  intro n
  induction n with
  | zero =>
    intro q a _ z hz
    rw [bx_zero] at hz
    refine ⟨0,le_rfl,z fun _ => 0,?_⟩
    rw [bx_zero]
    cases q with
    | zero =>
      have: (z fun _ => 0) • ωq 0 0 = fun _ => z fun _ => 0:=by
        rw [ωq_self]; funext s; simp [ω,one]
      rw [this]; exact contr hz
    | succ q => simpa [ωq] using contr_pos hz
  | succ n ih =>
    intro q a ha z hz
    have h1: pull glu z ∈ Cy univ (bx n a ×ˢ Icc (-a) a) q:=
      Cy_pull (O:=univ) (S:=bx (n+1) a) isOpen_univ cont_glu.continuousOn (fun _ _ => trivial)
        (fun y hy => glu_bx.1 hy.2) hz
    have h2:=thom_surj (bx_closed n a) ha h1
    have h3: pull spl (pull glu z) = z:=by
      funext s; change z _ = _; congr 1; funext t; exact glu_spl _
    have back: ∀ {a': ℝ} {c: Cochain (E n × ℝ) q},c ∈ Ex univ (bx n a' ×ˢ Icc (-a') a') q →
        pull spl c ∈ Ex univ (bx (n+1) a') q:=fun {a' c} hc =>
      Ex_pull (O:=univ) (S:=bx n a' ×ˢ Icc (-a') a') isOpen_univ cont_spl.continuousOn
        (fun _ _ => trivial) (fun x hx => by rw [← glu_spl x]; exact glu_bx.2 hx.2) hc
    cases q with
    | zero =>
      refine ⟨a,ha,0,?_⟩
      rw [zero_smul,sub_zero,← h3]
      exact back h2
    | succ k =>
      obtain ⟨v,hv,a₁,ha₁,h4⟩:=h2
      obtain ⟨a₂,ha₂,r,h5⟩:=ih k a ha v hv
      refine ⟨max a₁ (max a a₂),le_max_of_le_left ha₁,r,?_⟩
      have hA: a₁ ≤ max a₁ (max a a₂):=le_max_left _ _
      have hB: a₂ ≤ max a₁ (max a a₂):=(le_max_right _ _).trans (le_max_right _ _)
      have hC: a ≤ max a₁ (max a a₂):=(le_max_left _ _).trans (le_max_right _ _)
      have h6:=Ex_pull (g:=(Prod.fst: E n × ℝ → E n)) (O':=univ) (S':=bx n a₂ ×ˢ univ)
        (O:=univ) (S:=bx n a₂) isOpen_univ continuous_fst.continuousOn (fun _ _ => trivial)
        (fun x hx => ⟨hx.2,trivial⟩) h5
      have h7:=cu_Ex_r (m:=k+1) (z:=(θ: Cochain (E n × ℝ) 1)) (O':=univ)
        (S:=bx n a₂ ×ˢ Icc (-a₂) a₂) (by omega) h6 (by simp) fun x _ => by
          by_cases hx: x.2 = 0
          · exact Or.inr ⟨trivial,fun h h' => h ⟨h'.1,by rw [hx]; exact ⟨by linarith,ha₂⟩⟩⟩
          · exact Or.inl (θ_off hx)
      have h8: ∀ {b c: ℝ},b ≤ c → bx n a ×ˢ Icc (-b) b ⊆ bx n a ×ˢ Icc (-c) c:=fun h =>
        prod_mono_right (Icc_subset_Icc (by linarith) h)
      have h9:=add_mem (Ex_mono (S':=bx n (max a₁ (max a a₂)) ×ˢ
          Icc (-(max a₁ (max a a₂))) (max a₁ (max a a₂)))
          (fun x hx => ⟨bx_mono hC hx.2.1,(h8 hA hx.2).2⟩) _ h4)
        (Ex_mono (S':=bx n (max a₁ (max a a₂)) ×ˢ
          Icc (-(max a₁ (max a a₂))) (max a₁ (max a a₂))) (fun x hx => ⟨bx_mono hB hx.2.1,Icc_subset_Icc (by linarith) hB hx.2.2⟩) _ h7)
      have h10:=back h9
      convert h10 using 1
      rw [map_sub,map_smul,map_sub,map_smul,← pull_ωq,sub_add_sub_cancel,map_sub,map_smul,h3]
      congr 2
      funext s; symm; change ωq _ _ _ = _; congr 1; funext t; exact glu_spl _
theorem Ω_ne: ∀ (n: ℕ) (a: ℝ),0 ≤ a → Ω (fun x: E n => x) ∉ Ex univ (bx n a) n:=by
  intro n
  induction n with
  | zero =>
    intro a _ h
    obtain ⟨U,_,hU,h1⟩:=(h: _ ∈ V univ) 0 trivial
    exact one_ne_zero (h1 (fun _ => 0) continuous_const fun _ => hU: (1: ℝ) = 0)
  | succ n ih =>
    intro a ha h
    refine ih a ha (thom_inj (bx_closed n a) ha ⟨?_,?_⟩ ?_)
    · refine V_sub (V_Ω isOpen_univ continuous_id.continuousOn) fun x hx => ⟨trivial,fun h => hx.2 ?_⟩
      rw [show x = 0 from h]; exact fun i => ⟨by simpa using ha,by simpa using ha⟩
    · change δ _ ∈ V univ; rw [δ_ω]; exact zero_mem _
    · rw [← pull_glu]
      exact Ex_pull (O:=univ) (S:=bx (n+1) a) isOpen_univ cont_glu.continuousOn
        (fun _ _ => trivial) (fun y hy => glu_bx.1 hy.2) h
theorem exists_Λ (n: ℕ): ∃ Λ: Cochain (E n) n →ₗ[ℝ] ℝ,
    (∀ a,∀ c ∈ Ex univ (bx n a) n,Λ c = 0) ∧ Λ (Ω fun x: E n => x) = 1:=by
  have hd: Directed (· ≤ ·) fun m: ℕ => Ex univ (bx n m) n:=fun i j =>
    ⟨max i j,Ex_mono (fun x hx => bx_mono (by exact_mod_cast le_max_left i j) hx.2) _,
      Ex_mono (fun x hx => bx_mono (by exact_mod_cast le_max_right i j) hx.2) _⟩
  obtain ⟨f,h1,h2⟩:=fsep (⨆ m: ℕ,Ex univ (bx n m) n) (x:=Ω fun x: E n => x) fun h => by
    obtain ⟨m,hm⟩:=(Submodule.mem_iSup_of_directed _ hd).1 h
    exact Ω_ne n m m.cast_nonneg hm
  refine ⟨f,fun a c hc => h1 c ?_,h2⟩
  obtain ⟨m,hm⟩:=exists_nat_ge a
  exact (Submodule.mem_iSup_of_directed _ hd).2 ⟨m,Ex_mono (fun x hx => bx_mono hm hx.2) _ hc⟩
lemma Ω_move (y₀: E n) {a: ℝ} (ha: ∀ i,|y₀ i| ≤ a):
    Ω (fun x: E n => x - y₀) - Ω (fun x: E n => x) ∈ Ex univ (bx n a) n:=
  Ω_same isOpen_univ (Continuous.continuousOn (by fun_prop)) continuous_id.continuousOn
    fun x _ hx => by
      obtain ⟨j,hj⟩:=not_forall.1 hx
      have h2: a < |x j|:=by by_contra h; exact hj (abs_le.1 (not_lt.1 h))
      refine ⟨j,?_⟩
      have h1:=abs_le.1 (ha j)
      rw [Pi.sub_apply]
      rcases abs_cases (x j) with h | h
      · exact mul_pos (by linarith) (by linarith [abs_nonneg (y₀ j),ha j])
      · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
end MGe
namespace MGe
open OMA.S_mo_362233 MTo MSm Topology Set
variable {M X: Type} {p q m n k: ℕ}
section
variable [TopologicalSpace X]
lemma V_cut_int (A: Set X) (c: Cochain X p): cut Aᶜ c ∈ V (interior A):=
  V_sub (V_cut_compl Aᶜ c) fun x hx => by rwa [closure_compl,compl_compl]
lemma glob {O S A: Set X} (hS: S ⊆ interior A) (hA: closure A ⊆ O) {z: Cochain X q}
    (hz: z ∈ V (univ \ O)) (h: z ∈ Ex O S q): z ∈ Ex univ S q:=by
  have hu: ∀ {c: Cochain X q},c ∈ V O → c ∈ V (univ \ O) → c ∈ V univ:=fun h h' =>
    V_sub (V_union h h') fun x _ => by by_cases hx: x ∈ O <;> simp [hx]
  cases q with
  | zero => exact hu h hz
  | succ q =>
    obtain ⟨b,hb,hb'⟩:=mem_Ex.1 h
    have h1: cut A b ∈ V (univ \ S):=fun x hx => by
      by_cases h: x ∈ closure A
      · exact V_cut A hb x ⟨hA h,hx.2⟩
      · exact V_cut_compl A b x h
    have h2: cut Aᶜ b ∈ V O:=fun x hx => by
      by_cases h: x ∈ S
      · exact V_cut_int A b x (hS h)
      · exact V_cut _ hb x ⟨hx,h⟩
    refine mem_Ex.2 ⟨cut A b,h1,hu ?_ (sub_mem hz (V_δ (V_sub h1 fun x hx =>
      ⟨trivial,fun h => hx.2 (hA (subset_closure (interior_subset (hS h))))⟩)))⟩
    have:=add_mem hb' (V_δ h2)
    convert this using 1
    have h3:=congrArg δ (cut_compl A b)
    rw [map_add] at h3; rw [← h3]; abel
lemma Ω_congr {O: Set X} (hO: IsOpen O) {f f': X → E n} (h: ∀ x ∈ O,f x = f' x):
    Ω f - Ω f' ∈ V O:=V_one hO fun s hs => by
  have h1: ∀ f: X → E n,Ω f = pull f (Ω fun x: E n => x):=fun f =>
    (pull_Ω f fun x: E n => x).symm
  rw [h1 f,h1 f',Pi.sub_apply,sub_eq_zero]
  exact congrArg _ (funext fun t => h _ (hs t))
structure Cell (O: Set X) (φ: X → E n) (ψ: E n → X): Prop where
  op: IsOpen O
  cφ: ContinuousOn φ O
  cψ: Continuous ψ
  mem: ∀ y,ψ y ∈ O
  l: ∀ y,φ (ψ y) = y
  r: ∀ x ∈ O,ψ (φ x) = x
variable {O: Set X} {φ: X → E n} {ψ: E n → X}
lemma Cell.pp (h: Cell O φ ψ) (w: Cochain X q): w - pull φ (pull ψ w) ∈ V O:=
  V_one h.op fun s hs => by
    rw [Pi.sub_apply,sub_eq_zero]
    exact congrArg _ (funext fun t => (h.r _ (hs t)).symm)
lemma supp_closed (b: Cochain X q): IsClosed {x | ¬ Van b x}:=by
  obtain ⟨O,hO,h1,h2⟩:=V_open (c:=b)
  have: {x | ¬ Van b x} = Oᶜ:=by ext x; exact not_congr ⟨h2 x,h1 x⟩
  rw [this]; exact hO.isClosed_compl
lemma Cell.supp [CompactSpace X] (h: Cell O φ ψ) {b: Cochain X q} (hb: b ∈ V (univ \ O)):
    ∃ a ≥ 0,pull ψ b ∈ V (univ \ bx n a):=by
  have h1: IsCompact {x | ¬ Van b x}:=(supp_closed b).isCompact
  have h2: {x | ¬ Van b x} ⊆ O:=fun x hx => by by_contra h; exact hx (hb x ⟨trivial,h⟩)
  obtain ⟨C,hC⟩:=(h1.image_of_continuousOn (h.cφ.mono h2)).isBounded.exists_norm_le
  refine ⟨max C 0,le_max_right _ _,V_sub (V_pull (O:={x | Van b x}) (fun x hx => hx) isOpen_univ
    h.cψ.continuousOn) fun y hy => ⟨trivial,?_⟩⟩
  by_contra h3
  have h4:=hC _ ⟨ψ y,h3,rfl⟩
  rw [h.l] at h4
  exact hy.2 fun i => abs_le.1 (((norm_le_pi_norm y i).trans h4).trans (le_max_left _ _))
lemma Cell.push [CompactSpace X] (h: Cell O φ ψ) {z: Cochain X q} (hz: z ∈ Ex univ O q):
    ∃ a ≥ 0,pull ψ z ∈ Ex univ (bx n a) q:=by
  have h1: ∀ {q} {c: Cochain X q},c ∈ V univ → pull ψ c ∈ V univ:=fun hc =>
    V_sub (V_pull hc isOpen_univ h.cψ.continuousOn) fun _ _ => ⟨trivial,trivial⟩
  cases q with
  | zero => exact ⟨0,le_rfl,h1 hz⟩
  | succ q =>
    obtain ⟨b,hb,hb'⟩:=mem_Ex.1 hz
    obtain ⟨a,ha,h2⟩:=h.supp hb
    exact ⟨a,ha,mem_Ex.2 ⟨_,h2,h1 hb'⟩⟩
lemma Cell.back [CompactSpace X] [T2Space X] (h: Cell O φ ψ) {w: Cochain X q}
    (hw: w ∈ V (univ \ O)) {a: ℝ} (h1: pull ψ w ∈ Ex univ (bx n a) q): w ∈ Ex univ O q:=by
  have hc: IsCompact (bx n (a+1)):=by
    have: bx n (a+1) = univ.pi fun _ => Icc (-(a+1)) (a+1):=by
      ext x; exact ⟨fun h i _ => h i,fun h i => h i trivial⟩
    rw [this]; exact isCompact_univ_pi fun _ => isCompact_Icc
  have h2: ψ '' bx n (a+1) ⊆ O:=by rintro _ ⟨y,-,rfl⟩; exact h.mem y
  have h3: IsClosed (ψ '' bx n (a+1)):=(hc.image h.cψ).isClosed
  have h4:=Ex_pull (O:=univ) (S:=bx n a) (O':=O) (S':=O ∩ φ ⁻¹' bx n a) h.op h.cφ
    (fun _ _ => trivial) (fun x hx => hx) h1
  have h5:=add_mem (V_le_Ex O (O ∩ φ ⁻¹' bx n a) q (h.pp w)) h4
  rw [sub_add_cancel] at h5
  refine Ex_mono (S:=O ∩ φ ⁻¹' bx n a) (fun x hx => hx.2.1) _
    (glob (A:=ψ '' bx n (a+1)) ?_ (h3.closure_eq.trans_subset h2) hw h5)
  have h6: IsOpen {y: E n | ∀ i,y i ∈ Ioo (-(a+1)) (a+1)}:=by
    simp only [setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)
  refine (interior_maximal ?_ (h.cφ.isOpen_inter_preimage h.op h6)).trans' ?_
  · exact fun x hx => ⟨φ x,fun i => ⟨(hx.2 i).1.le,(hx.2 i).2.le⟩,h.r x hx.1⟩
  · exact fun x hx => ⟨hx.1,fun i => ⟨by linarith [(hx.2 i).1],by linarith [(hx.2 i).2]⟩⟩
lemma Cell.H_pos (h: Cell O φ ψ) {c: Cochain X (k+1)} (hc: c ∈ Cy O univ (k+1)):
    c ∈ Ex O univ (k+1):=by
  have h1:=contr_pos (Cy_pull (O':=univ) (S':=univ) isOpen_univ h.cψ.continuousOn
    (fun y _ => h.mem y) (fun _ _ => trivial) hc)
  have h2:=Ex_pull (O:=univ) (S:=univ) (O':=O) (S':=univ) h.op h.cφ (fun _ _ => trivial)
    (fun _ _ => trivial) h1
  have:=add_mem (V_le_Ex O univ _ (h.pp c)) h2
  rwa [sub_add_cancel] at this
lemma Cell.H_zero (h: Cell O φ ψ) {c: Cochain X 0} (hc: c ∈ Cy O univ 0):
    ∃ γ: ℝ,c - γ • one ∈ V O:=by
  have h1:=contr (Cy_pull (O':=univ) (S':=univ) isOpen_univ h.cψ.continuousOn
    (fun y _ => h.mem y) (fun _ _ => trivial) hc)
  have h2:=V_pull (c:=_) h1 h.op h.cφ
  refine ⟨pull ψ c fun _ => 0,?_⟩
  have:=add_mem (h.pp c) (V_sub h2 fun x hx => ⟨hx,trivial⟩)
  convert this using 1
  rw [map_sub,sub_add_sub_cancel]
  congr 1
  funext s; exact mul_one _
end
variable [TopologicalSpace M] [ChartedSpace (E n) M]
def Pt (x: M) (w: Cochain M n): Prop:=w ∈ V (univ \ {x}) ∧ ∃ O',IsOpen O' ∧ x ∈ O' ∧
  w - Ω (fun y => chartAt (E n) x y - chartAt (E n) x x) ∈ Ex O' {x} n
lemma nhd [CompactSpace M] [T2Space M] {O: Set M} (hO: IsOpen O) {x: M} (hx: x ∈ O):
    ∃ A: Set M,{x} ⊆ interior A ∧ closure A ⊆ O:=by
  obtain ⟨A,h1,h2,h3⟩:=exists_mem_nhds_isClosed_subset (hO.mem_nhds hx)
  exact ⟨A,singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 h1),h2.closure_eq.trans_subset h3⟩
lemma Pt.exists [CompactSpace M] [T2Space M] (x: M): ∃ w: Cochain M n,Pt x w:=by
  obtain ⟨A,hA,hA'⟩:=nhd (chartAt (E n) x).open_source (mem_chart_source _ x)
  let f: M → E n:=fun y => chartAt (E n) x y - chartAt (E n) x x
  have hf: ContinuousOn f (chartAt (E n) x).source:=
    (chartAt (E n) x).continuousOn.sub continuousOn_const
  refine ⟨cut A (Ω f),V_cut' (V_sub (V_Ω (chartAt (E n) x).open_source hf) fun y hy =>
    ⟨hA' hy.2,fun h => hy.1.2 ?_⟩),interior A,isOpen_interior,hA rfl,V_le_Ex _ _ _ ?_⟩
  · exact (chartAt (E n) x).injOn (hA' hy.2) (mem_chart_source _ x) (sub_eq_zero.1 h)
  · have:=neg_mem (V_cut_int A (Ω f))
    convert this using 1
    conv_lhs => rw [← cut_compl A (Ω f)]
    simp only [cut_compl]
    rw [← sub_eq_zero]
    have h1:=cut_compl A (Ω f)
    rw [sub_neg_eq_add,sub_add_eq_add_sub,h1,sub_self]
lemma chart_change (ha: PositiveAtlas n M) {x b: M} (hx: x ∈ (chartAt (E n) b).source):
    ∃ O',IsOpen O' ∧ x ∈ O' ∧ Ω (fun y => chartAt (E n) b y - chartAt (E n) b x) -
      Ω (fun y => chartAt (E n) x y - chartAt (E n) x x) ∈ Ex O' {x} n:=by
  let e:=chartAt (E n) x
  let e':=chartAt (E n) b
  have hx': x ∈ e.source:=mem_chart_source _ x
  have h1: IsOpen (e.target ∩ e.symm ⁻¹' e'.source):=
    e.symm.continuousOn.isOpen_inter_preimage e.open_target e'.open_source
  have h2: ContinuousOn (fun z => e' (e.symm z) - e' x) (e.target ∩ e.symm ⁻¹' e'.source):=
    (e'.continuousOn.comp (e.symm.continuousOn.mono inter_subset_left) fun z hz => hz.2).sub
      continuousOn_const
  have hd: 0 < LinearMap.det (fderiv ℝ (fun z => e' (e.symm z)) (e x)).toLinearMap:=ha x b x hx' hx
  have h3: DifferentiableAt ℝ (fun z => e' (e.symm z)) (e x):=by
    by_contra h
    rw [fderiv_zero_of_not_differentiableAt h] at hd
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact h (hasFDerivAt_of_subsingleton _ _).differentiableAt
    · haveI: Nonempty (Fin n):=⟨⟨0,hn⟩⟩
      simp [LinearMap.det_zero] at hd
  obtain ⟨O₁,h4,h5,h6,h7⟩:=Ω_diff h1 (x₀:=e x) ⟨e.map_source hx',by
    rw [mem_preimage,e.left_inv hx']; exact hx⟩ h2 (by rw [e.left_inv hx',sub_self])
    (h3.hasFDerivAt.sub_const (e' x)) hd
  have h8: IsOpen (e.source ∩ e ⁻¹' O₁):=e.continuousOn.isOpen_inter_preimage e.open_source h5
  refine ⟨_,h8,⟨hx',h6⟩,?_⟩
  have h9:=Ex_pull (O:=O₁) (S:={e x}) (O':=e.source ∩ e ⁻¹' O₁) (S':={x}) h8 (e.continuousOn.mono inter_subset_left)
    (fun y hy => hy.2) (fun y hy => e.injOn hy.1.1 hx' hy.2) h7
  rw [map_sub,pull_Ω,pull_Ω] at h9
  have h10:=add_mem (V_le_Ex _ {x} n (Ω_congr h8 (f:=fun y => e' y - e' x)
    (f':=fun y => e' (e.symm (e y)) - e' x) fun y hy => by rw [e.left_inv hy.1])) h9
  rwa [sub_add_sub_cancel] at h10
structure PA (n: ℕ) [ChartedSpace (E n) M] (O: Set M): Prop where
  top: ∀ q,n < q → Cy univ O q ≤ Ex univ O q
  span: Cy univ O n ≤ Ex univ O n ⊔ Submodule.span ℝ {w | ∃ x ∈ O,Pt x w}
  ex: ∃ lam: Cochain M n →ₗ[ℝ] ℝ,(∀ c ∈ Ex univ O n,lam c = 0) ∧
    ∀ x ∈ O,∀ w,Pt x w → lam w = 1
structure OCell (O: Set M) (φ: M → E n) (ψ: E n → M): Prop extends Cell O φ ψ where
  nrm: ∀ x ∈ O,∀ w,Pt x w → ∃ a,pull ψ w - Ω (fun y: E n => y) ∈ Ex univ (bx n a) n
variable [CompactSpace M] [T2Space M]
lemma OCell.span {O: Set M} {φ: M → E n} {ψ: E n → M} (h: OCell O φ ψ) {z: Cochain M n}
    (hz: z ∈ Cy univ O n) {x: M} (hx: x ∈ O) {w: Cochain M n} (hw: Pt x w):
    ∃ r: ℝ,z - r • w ∈ Ex univ O n:=by
  obtain ⟨a,ha,h1⟩:=h.supp hz.1
  obtain ⟨a₁,ha₁,r,h2⟩:=box n n a ha (pull ψ z) ⟨h1,V_sub
    (V_pull (c:=δ z) hz.2 isOpen_univ h.cψ.continuousOn) fun _ _ => ⟨trivial,trivial⟩⟩
  obtain ⟨a₂,h3⟩:=h.nrm x hx w hw
  refine ⟨r,h.back (a:=max a₁ a₂) (sub_mem hz.1 (Submodule.smul_mem _ _ (V_sub hw.1 fun y hy =>
    ⟨trivial,fun h => hy.2 (by rw [mem_singleton_iff.1 h]; exact hx)⟩))) ?_⟩
  have h4:=sub_mem (Ex_mono (S':=bx n (max a₁ a₂)) (fun x hx => bx_mono (le_max_left _ _) hx.2) _ h2)
    (Submodule.smul_mem _ r (Ex_mono (fun x hx => bx_mono (le_max_right _ _) hx.2) _ h3))
  convert h4 using 1
  rw [ωq_self,map_sub,map_smul,smul_sub]; abel
lemma OCell.ne {O: Set M} {φ: M → E n} {ψ: E n → M} (h: OCell O φ ψ) (hq: q ≠ n):
    Cy univ O q ≤ Ex univ O q:=fun z hz => by
  obtain ⟨a,ha,h1⟩:=h.supp hz.1
  obtain ⟨a₁,ha₁,r,h2⟩:=box n q a ha (pull ψ z) ⟨h1,V_sub
    (V_pull (c:=δ z) hz.2 isOpen_univ h.cψ.continuousOn) fun _ _ => ⟨trivial,trivial⟩⟩
  refine h.back (a:=a₁) hz.1 ?_
  simpa [ωq,hq.symm] using h2
theorem OCell.pa {O: Set M} {φ: M → E n} {ψ: E n → M} (h: OCell O φ ψ): PA n O where
  top q hq:=h.ne hq.ne'
  span z hz:=by
    obtain ⟨w,hw⟩:=Pt.exists (n:=n) (ψ 0)
    obtain ⟨r,hr⟩:=h.span hz (h.mem 0) hw
    rw [← sub_add_cancel z (r • w)]
    exact Submodule.add_mem_sup hr (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,h.mem 0,hw⟩))
  ex:=by
    obtain ⟨Λ,h1,h2⟩:=exists_Λ n
    refine ⟨Λ ∘ₗ pull ψ,fun c hc => ?_,fun x hx w hw => ?_⟩
    · obtain ⟨a,-,h3⟩:=h.push hc
      exact h1 a _ h3
    · obtain ⟨a,h3⟩:=h.nrm x hx w hw
      have:=h1 a _ h3
      rw [map_sub,h2,sub_eq_zero] at this
      exact this
end MGe
namespace MGe
open OMA.S_mo_362233 MTo MSm Topology Set
variable {M X: Type} {p q m n k: ℕ}
lemma fac {C C': Type*} [AddCommGroup C] [Module ℝ C] [AddCommGroup C'] [Module ℝ C']
    (Z: Submodule ℝ C) (f: C →ₗ[ℝ] C') (ν: C →ₗ[ℝ] ℝ) (U: Submodule ℝ C')
    (h: ∀ z ∈ Z,f z ∈ U → ν z = 0):
    ∃ μ: C' →ₗ[ℝ] ℝ,(∀ u ∈ U,μ u = 0) ∧ ∀ z ∈ Z,μ (f z) = ν z:=by
  let g: Z →ₗ[ℝ] C' ⧸ U:=U.mkQ ∘ₗ f ∘ₗ Z.subtype
  obtain ⟨s,hs⟩:=g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict
  obtain ⟨t,ht⟩:=(ν ∘ₗ Z.subtype ∘ₗ s).exists_extend
  refine ⟨t ∘ₗ U.mkQ,fun u hu => by simp [(Submodule.Quotient.mk_eq_zero U).2 hu],fun z hz => ?_⟩
  have h1: t (g ⟨z,hz⟩) = ν (s (g.rangeRestrict ⟨z,hz⟩)):=
    LinearMap.congr_fun ht (g.rangeRestrict ⟨z,hz⟩)
  have h2: g (s (g.rangeRestrict ⟨z,hz⟩)) = g ⟨z,hz⟩:=
    congrArg Subtype.val (LinearMap.congr_fun hs (g.rangeRestrict ⟨z,hz⟩))
  have h3:=h _ (sub_mem (s (g.rangeRestrict ⟨z,hz⟩)).2 hz) ((Submodule.Quotient.mk_eq_zero U).1 (by
    have:=sub_eq_zero.2 h2
    rw [← map_sub] at this; exact this))
  rw [map_sub,sub_eq_zero] at h3
  exact h1.trans h3
variable [TopologicalSpace X]
lemma part [CompactSpace X] [TopologicalSpace.MetrizableSpace X] {O₁ O₂: Set X} (h₁: IsOpen O₁)
    (h₂: IsOpen O₂): ∃ A: Set X,(O₁ ∪ O₂) ∩ closure A ⊆ O₁ ∧ (O₁ ∪ O₂) ∩ closure Aᶜ ⊆ O₂:=by
  letI:=TopologicalSpace.metrizableSpaceMetric X
  have key: ∀ {O₁ O₂: Set X},IsOpen O₂ → (O₁ ∪ O₂) ∩
      {x | Metric.infEDist x O₂ᶜ ≤ Metric.infEDist x O₁ᶜ} ⊆ O₁:=by
    rintro O₁ O₂ h₂ x ⟨hx,h⟩
    by_contra h1
    have h3: Metric.infEDist x O₂ᶜ = 0:=le_antisymm
      (h.trans (Metric.infEDist_zero_of_mem h1).le) bot_le
    exact (Metric.mem_iff_infEDist_zero_of_closed h₂.isClosed_compl).2 h3 (hx.resolve_left h1)
  refine ⟨{x | Metric.infEDist x O₂ᶜ ≤ Metric.infEDist x O₁ᶜ},?_,?_⟩
  · rw [(isClosed_le Metric.continuous_infEDist Metric.continuous_infEDist).closure_eq]
    exact key h₂
  · refine Subset.trans (inter_subset_inter_right _ (closure_minimal (fun x hx => ?_)
      (isClosed_le Metric.continuous_infEDist Metric.continuous_infEDist))) (union_comm O₂ O₁ ▸ key h₁)
    exact (not_le.1 (show ¬ Metric.infEDist x O₂ᶜ ≤ Metric.infEDist x O₁ᶜ from hx)).le
variable {A O O₁ O₂: Set X}
lemma V_off (h: (O₁ ∪ O₂) ∩ closure A ⊆ O₁) {z: Cochain X q} (hz: z ∈ V (univ \ (O₁ ∪ O₂))):
    cut A z ∈ V (univ \ O₁):=
  V_cut' (V_sub hz fun _ hx => ⟨trivial,fun h' => hx.1.2 (h ⟨h',hx.2⟩)⟩)
lemma Cy_open {c: Cochain X p}: c ∈ Cy O univ p ↔ δ c ∈ V O:=
  ⟨fun h => h.2,fun h => ⟨fun _ hx => absurd trivial hx.2,h⟩⟩
lemma V_nil {c: Cochain X p}: c ∈ V (O \ univ):=fun _ hx => absurd trivial hx.2
lemma V_cap {c: Cochain X p} (h1: c ∈ V (univ \ O₁)) (h2: c ∈ V (univ \ O₂)):
    c ∈ V (univ \ (O₁ ∩ O₂)):=
  V_sub (V_union h1 h2) fun x hx => by
    by_cases h: x ∈ O₁
    exacts [Or.inr ⟨trivial,fun h' => hx.2 ⟨h,h'⟩⟩,Or.inl ⟨trivial,h⟩]
lemma V_sup {c: Cochain X p} (h1: c ∈ V O) (h2: c ∈ V (univ \ O)): c ∈ V univ:=
  V_sub (V_union h1 h2) fun x _ => by by_cases h: x ∈ O <;> simp [h]
lemma Ex_open {c: Cochain X (p+1)}: c ∈ Ex O univ (p+1) ↔ ∃ b,c - δ b ∈ V O:=
  mem_Ex.trans ⟨fun ⟨b,_,h⟩ => ⟨b,h⟩,fun ⟨b,h⟩ => ⟨b,V_nil,h⟩⟩
lemma Ex_cy {c: Cochain X p} (h: c ∈ Ex O univ p): δ c ∈ V O:=(Ex_le_Cy _ _ _ h).2
lemma split (h: (O₁ ∪ O₂) ∩ closure A ⊆ O₁) (h': (O₁ ∪ O₂) ∩ closure Aᶜ ⊆ O₂) {z: Cochain X q}
    (hz: z ∈ Cy univ (O₁ ∪ O₂) q): δ (cut A z) ∈ Cy univ (O₁ ∩ O₂) (q+1) ∧
    (δ (cut A z) ∈ Ex univ (O₁ ∩ O₂) (q+1) →
      ∃ z₁ ∈ Cy univ O₁ q,∃ z₂ ∈ Cy univ O₂ q,z = z₁ + z₂):=by
  have h1:=V_off h hz.1
  have h2: cut Aᶜ z ∈ V (univ \ O₂):=V_off (by rwa [union_comm]) (by rw [union_comm]; exact hz.1)
  have h3: δ (cut A z) = δ z - δ (cut Aᶜ z):=by
    rw [← map_sub]; congr 1; exact eq_sub_of_add_eq (cut_compl A z)
  have hz2: δ z ∈ V univ:=hz.2
  refine ⟨⟨V_cap (V_δ h1) ?_,by change δ _ ∈ V univ; rw [δδ]; exact zero_mem _⟩,fun h4 => ?_⟩
  · rw [h3]; exact sub_mem (V_mono (subset_univ _) hz2) (V_δ h2)
  · obtain ⟨w,hw,hw'⟩:=mem_Ex.1 h4
    refine ⟨cut A z - w,⟨sub_mem h1 (V_sub hw fun x hx => ⟨trivial,fun h => hx.2 h.1⟩),?_⟩,
      cut Aᶜ z + w,⟨add_mem h2 (V_sub hw fun x hx => ⟨trivial,fun h => hx.2 h.2⟩),?_⟩,?_⟩
    · change δ _ ∈ V univ; rw [map_sub]; exact hw'
    · change δ _ ∈ V univ
      have:=sub_mem hz2 hw'
      rw [map_add]; convert this using 1; rw [h3]; abel
    · conv_lhs => rw [← cut_compl A z]
      abel
lemma glue0 (h: (O₁ ∪ O₂) ∩ closure A ⊆ O₁) (h': (O₁ ∪ O₂) ∩ closure Aᶜ ⊆ O₂)
    {c₁ c₂: Cochain X p} (hc: c₁ - c₂ ∈ V (O₁ ∩ O₂)): ∃ c,c - c₁ ∈ V O₁ ∧ c - c₂ ∈ V O₂:=by
  refine ⟨cut A c₁ + cut Aᶜ c₂,?_,?_⟩
  · have h1: cut Aᶜ (c₁ - c₂) ∈ V O₁:=V_cut' (V_sub hc fun x hx => ⟨hx.1,h' ⟨Or.inl hx.1,hx.2⟩⟩)
    have:=neg_mem h1
    convert this using 1
    nth_rw 2 [← cut_compl A c₁]
    rw [map_sub]; abel
  · have h1: cut A (c₁ - c₂) ∈ V O₂:=V_cut' (V_sub hc fun x hx => ⟨h ⟨Or.inr hx.1,hx.2⟩,hx.1⟩)
    convert h1 using 1
    nth_rw 2 [← cut_compl A c₂]
    rw [map_sub]; abel
lemma glue1 (h: (O₁ ∪ O₂) ∩ closure A ⊆ O₁) (h': (O₁ ∪ O₂) ∩ closure Aᶜ ⊆ O₂)
    {c₁ c₂: Cochain X p} (hc: c₁ - c₂ ∈ Ex (O₁ ∩ O₂) univ p):
    ∃ c,c - c₁ ∈ Ex O₁ univ p ∧ c - c₂ ∈ Ex O₂ univ p:=by
  cases p with
  | zero => exact glue0 h h' hc
  | succ p =>
    obtain ⟨b,hb⟩:=Ex_open.1 hc
    obtain ⟨c,h1,h2⟩:=glue0 h h' (c₁:=c₁ - δ (cut Aᶜ b)) (c₂:=c₂ + δ (cut A b)) (by
      convert hb using 1
      nth_rw 3 [← cut_compl A b]
      rw [map_add]; abel)
    refine ⟨c,Ex_open.2 ⟨-cut Aᶜ b,?_⟩,Ex_open.2 ⟨cut A b,?_⟩⟩
    · convert h1 using 1; rw [map_neg]; abel
    · convert h2 using 1; abel
def Inj (lam: Cochain X n →ₗ[ℝ] ℝ) (O: Set X) (p q: ℕ): Prop:=∀ c: Cochain X p,δ c ∈ V O →
  (∀ z ∈ Cy univ O q,lam (cu n c z) = 0) → c ∈ Ex O univ p
def Sur (lam: Cochain X n →ₗ[ℝ] ℝ) (O: Set X) (p q: ℕ): Prop:=∀ μ: Cochain X q →ₗ[ℝ] ℝ,
  (∀ z ∈ Ex univ O q,μ z = 0) → ∃ c: Cochain X p,δ c ∈ V O ∧ ∀ z ∈ Cy univ O q,μ z = lam (cu n c z)
def DU (lam: Cochain X n →ₗ[ℝ] ℝ) (O: Set X): Prop:=∀ p q,p + q = n → Inj lam O p q ∧ Sur lam O p q
section pairing
variable {lam: Cochain X n →ₗ[ℝ] ℝ} (hl: ∀ c ∈ Ex univ univ n,lam c = 0)
include hl
lemma lam_V {c: Cochain X n} (h: c ∈ V univ): lam c = 0:=hl _ (V_le_Ex _ _ _ h)
lemma lam_l {c: Cochain X p} {z: Cochain X q} (hc: c ∈ V O) (hz: z ∈ V (univ \ O)):
    lam (cu n c z) = 0:=lam_V hl (V_sup (V_cul hc _) (V_cur _ hz))
lemma lam_congr {c c': Cochain X p} {z: Cochain X q} (hc: c - c' ∈ V O) (hz: z ∈ V (univ \ O)):
    lam (cu n c z) = lam (cu n c' z):=by
  have:=lam_l hl hc hz
  rwa [map_sub,LinearMap.sub_apply,map_sub,sub_eq_zero] at this
lemma lam_r {c: Cochain X p} {z z': Cochain X q} (hz: z - z' ∈ V univ):
    lam (cu n c z) = lam (cu n c z'):=by
  have:=lam_V hl (V_cur (n:=n) c hz)
  rwa [map_sub,map_sub,sub_eq_zero] at this
lemma stokes (hn: p + (q+1) = n) (a: Cochain X p) (b: Cochain X q):
    lam (cu n (δ a) b) = -(-1) ^ p * lam (cu n a (δ b)):=by
  obtain ⟨m,rfl⟩: ∃ m,n = m+1:=⟨p + q,by omega⟩
  have:=hl (δ (cu m a b)) (mem_Ex.2 ⟨cu m a b,V_nil,by simp⟩)
  rw [δ_cu (by omega),map_add,map_smul,smul_eq_mul] at this
  linarith
lemma lam_Exl (hn: p + q = n) {c: Cochain X p} {z: Cochain X q} (hc: c ∈ Ex O univ p)
    (hz: z ∈ Cy univ O q): lam (cu n c z) = 0:=by
  cases p with
  | zero => exact lam_l hl hc hz.1
  | succ p =>
    obtain ⟨b,hb⟩:=Ex_open.1 hc
    rw [lam_congr hl hb hz.1,stokes hl (by omega),lam_V hl (V_cur _ hz.2),mul_zero]
lemma lam_Exr (hn: p + q = n) {c: Cochain X p} {z: Cochain X q} (hc: δ c ∈ V O)
    (hz: z ∈ Ex univ O q): lam (cu n c z) = 0:=by
  cases q with
  | zero => exact lam_V hl (V_cur _ hz)
  | succ q =>
    obtain ⟨b,hb,hb'⟩:=mem_Ex.1 hz
    have h1:=stokes hl hn c b
    rw [lam_l hl hc hb] at h1
    rw [lam_r hl hb']
    exact (mul_eq_zero.1 h1.symm).resolve_left (neg_ne_zero.2 (pow_ne_zero _ (by norm_num)))
theorem DU.union (h: (O₁ ∪ O₂) ∩ closure A ⊆ O₁) (h': (O₁ ∪ O₂) ∩ closure Aᶜ ⊆ O₂)
    (h1: DU lam O₁) (h2: DU lam O₂) (h12: DU lam (O₁ ∩ O₂))
    (ht: Cy univ (O₁ ∩ O₂) (n+1) ≤ Ex univ (O₁ ∩ O₂) (n+1)): DU lam (O₁ ∪ O₂):=by
  have s1: ∀ {q},Cy univ O₁ q ≤ Cy univ (O₁ ∪ O₂) q:=fun {q} z hz =>
    ⟨V_sub hz.1 fun x hx => ⟨trivial,fun h => hx.2 (Or.inl h)⟩,hz.2⟩
  have s2: ∀ {q},Cy univ O₂ q ≤ Cy univ (O₁ ∪ O₂) q:=fun {q} z hz =>
    ⟨V_sub hz.1 fun x hx => ⟨trivial,fun h => hx.2 (Or.inr h)⟩,hz.2⟩
  have s3: ∀ {q},Cy univ (O₁ ∩ O₂) q ≤ Cy univ O₁ q:=fun {q} z hz =>
    ⟨V_sub hz.1 fun x hx => ⟨trivial,fun h => hx.2 h.1⟩,hz.2⟩
  have s4: ∀ {q},Cy univ (O₁ ∩ O₂) q ≤ Cy univ O₂ q:=fun {q} z hz =>
    ⟨V_sub hz.1 fun x hx => ⟨trivial,fun h => hx.2 h.2⟩,hz.2⟩
  intro p q hn
  constructor
  · intro c hc hcz
    have e1:=(h1 p q hn).1 c (V_mono subset_union_left hc) fun z hz => hcz z (s1 hz)
    have e2:=(h2 p q hn).1 c (V_mono subset_union_right hc) fun z hz => hcz z (s2 hz)
    cases p with
    | zero => exact V_union e1 e2
    | succ p =>
      obtain ⟨b₁,hb₁⟩:=Ex_open.1 e1
      obtain ⟨b₂,hb₂⟩:=Ex_open.1 e2
      have hn': p + (q+1) = n:=by omega
      let F:=lam ∘ₗ cu (q:=q+1) n (b₁ - b₂)
      obtain ⟨F₁,hF₁,hF₂⟩:=fac (Ex univ O₂ (q+1)) LinearMap.id F (Ex univ O₁ (q+1))
        fun y hy2 hy1 => by
          obtain ⟨w₁,hw₁,hw₁'⟩:=mem_Ex.1 hy1
          obtain ⟨w₂,hw₂,hw₂'⟩:=mem_Ex.1 hy2
          have e3:=hcz (w₁ - w₂) ⟨sub_mem
            (V_sub hw₁ fun x hx => ⟨trivial,fun h => hx.2 (Or.inl h)⟩)
            (V_sub hw₂ fun x hx => ⟨trivial,fun h => hx.2 (Or.inr h)⟩),by
              change δ _ ∈ V univ
              have:=sub_mem hw₂' hw₁'
              convert this using 1; rw [map_sub,LinearMap.id_apply]; abel⟩
          rw [map_sub,map_sub,lam_congr hl hb₁ hw₁,lam_congr hl hb₂ hw₂,stokes hl hn',
            stokes hl hn',← lam_r hl hw₁',← lam_r hl hw₂',← mul_sub] at e3
          have e4:=(mul_eq_zero.1 e3).resolve_left (neg_ne_zero.2 (pow_ne_zero _ (by norm_num)))
          simpa [F] using e4
      obtain ⟨a₁,ha₁,ha₁'⟩:=(h1 p (q+1) hn').2 F₁ hF₁
      obtain ⟨a₂,ha₂,ha₂'⟩:=(h2 p (q+1) hn').2 (F - F₁) fun z hz => by
        rw [LinearMap.sub_apply,sub_eq_zero]; exact (hF₂ z hz).symm
      have e5: δ (b₁ - b₂) ∈ V (O₁ ∩ O₂):=by
        have:=sub_mem (V_mono inter_subset_right hb₂) (V_mono inter_subset_left hb₁)
        convert this using 1; rw [map_sub]; abel
      obtain ⟨b,hb,hb'⟩:=glue1 h h' (c₁:=b₁ - a₁) (c₂:=b₂ + a₂) ((h12 p (q+1) hn').1 _ (by
          have:=sub_mem (sub_mem e5 (V_mono inter_subset_left ha₁)) (V_mono inter_subset_right ha₂)
          convert this using 1; simp only [map_sub,map_add]; abel) fun z hz => by
          have e6:=ha₁' z (s3 hz)
          have e7:=ha₂' z (s4 hz)
          simp only [F,LinearMap.sub_apply,LinearMap.comp_apply,map_sub,map_add,
            LinearMap.add_apply] at e6 e7 ⊢
          linarith)
      refine Ex_open.2 ⟨b,V_union ?_ ?_⟩
      · have:=sub_mem (add_mem hb₁ (neg_mem ha₁ |> neg_mem)) (Ex_cy hb)
        convert this using 1; simp only [map_sub]; abel
      · have:=sub_mem (sub_mem hb₂ ha₂) (Ex_cy hb')
        convert this using 1; simp only [map_sub,map_add]; abel
  · intro μ hμ
    obtain ⟨c₁,hc₁,hc₁'⟩:=(h1 p q hn).2 μ fun z hz =>
      hμ z (Ex_mono (fun x hx => Or.inl hx.2) _ hz)
    obtain ⟨c₂,hc₂,hc₂'⟩:=(h2 p q hn).2 μ fun z hz =>
      hμ z (Ex_mono (fun x hx => Or.inr hx.2) _ hz)
    obtain ⟨c,hc,hc'⟩:=glue1 h h' (c₁:=c₁) (c₂:=c₂) ((h12 p q hn).1 _ (by
        rw [map_sub]
        exact sub_mem (V_mono inter_subset_left hc₁) (V_mono inter_subset_right hc₂)) fun z hz => by
        rw [map_sub,LinearMap.sub_apply,map_sub,← hc₁' z (s3 hz),← hc₂' z (s4 hz),sub_self])
    have hcO: δ c ∈ V (O₁ ∪ O₂):=V_union
      (by have:=add_mem (Ex_cy hc) hc₁; rwa [map_sub,sub_add_cancel] at this)
      (by have:=add_mem (Ex_cy hc') hc₂; rwa [map_sub,sub_add_cancel] at this)
    let ν:=μ - lam ∘ₗ cu (q:=q) n c
    have hν1: ∀ z ∈ Cy univ O₁ q,ν z = 0:=fun z hz => by
      have:=lam_Exl hl hn hc hz
      rw [map_sub,LinearMap.sub_apply,map_sub,sub_eq_zero] at this
      simp only [ν,LinearMap.sub_apply,LinearMap.comp_apply]
      rw [this,hc₁' z hz,sub_self]
    have hν2: ∀ z ∈ Cy univ O₂ q,ν z = 0:=fun z hz => by
      have:=lam_Exl hl hn hc' hz
      rw [map_sub,LinearMap.sub_apply,map_sub,sub_eq_zero] at this
      simp only [ν,LinearMap.sub_apply,LinearMap.comp_apply]
      rw [this,hc₂' z hz,sub_self]
    have hν: ∀ z ∈ Cy univ (O₁ ∪ O₂) q,δ (cut A z) ∈ Ex univ (O₁ ∩ O₂) (q+1) → ν z = 0:=
      fun z hz hz' => by
        obtain ⟨z₁,hz₁,z₂,hz₂,rfl⟩:=(split h h' hz).2 hz'
        rw [map_add,hν1 _ hz₁,hν2 _ hz₂,add_zero]
    cases p with
    | zero =>
      obtain rfl: q = n:=by omega
      exact ⟨c,hcO,fun z hz => sub_eq_zero.1 (hν z hz (ht (split h h' hz).1))⟩
    | succ p =>
      have hn': p + (q+1) = n:=by omega
      obtain ⟨μ',hμ1,hμ2⟩:=fac _ (δ ∘ₗ cut A) ν _ hν
      obtain ⟨b,hb,hb'⟩:=(h12 p (q+1) hn').2 μ' hμ1
      obtain ⟨c₃,h3,h4⟩:=glue0 h h' (c₁:=δ (cut Aᶜ b)) (c₂:=-δ (cut A b)) (by
        convert hb using 1
        nth_rw 3 [← cut_compl A b]
        rw [map_add]; abel)
      have h5: δ c₃ ∈ V (O₁ ∪ O₂):=V_union (by simpa using V_δ h3) (by simpa using V_δ h4)
      refine ⟨c + (-(-1) ^ p: ℝ) • c₃,?_,fun z hz => ?_⟩
      · rw [map_add,map_smul]; exact add_mem hcO (Submodule.smul_mem _ _ h5)
      · have e1: lam (cu n c₃ z) = -(-1) ^ p * ν z:=by
          have e2: δ (cut Aᶜ z) - -δ (cut A z) ∈ V univ:=by
            have: δ z ∈ V univ:=hz.2
            convert this using 1
            nth_rw 3 [← cut_compl A z]
            rw [map_add]; abel
          rw [← hμ2 z hz,LinearMap.comp_apply,hb' _ (split h h' hz).1]
          nth_rw 1 [← cut_compl A z]
          rw [map_add,map_add,lam_congr hl h3 (V_off h hz.1),lam_congr hl h4 (V_off (by
            rwa [union_comm]) (by rw [union_comm]; exact hz.1)),stokes hl hn',map_neg,
            LinearMap.neg_apply,map_neg,stokes hl hn',lam_r hl e2,map_neg,map_neg]
          nth_rw 3 [← cut_compl A b]
          rw [map_add,LinearMap.add_apply,map_add]; ring
        have e3: ((-1: ℝ) ^ p) * (-1) ^ p = 1:=by rw [← mul_pow]; simp
        rw [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,e1,
          smul_eq_mul]
        simp only [ν,LinearMap.sub_apply,LinearMap.comp_apply]
        linear_combination (lam (cu n c z) - μ z) * e3
end pairing
end MGe
namespace MGe
open OMA.S_mo_362233 MTo MSm Topology Set
variable {M X: Type} {p q m n k: ℕ}
section
variable [TopologicalSpace X] {O: ℕ → Set X}
lemma glueN (hO: ∀ i,IsOpen (O i)) (hd: Pairwise fun i j => Disjoint (O i) (O j))
    (c: ℕ → Cochain X p): ∃ c',∀ i,c' - c i ∈ V (O i):=by
  classical
  refine ⟨fun s => if h: ∃ i,s (vtx 0) ∈ O i then c h.choose s else 0,fun i =>
    V_one (hO i) fun s hs => ?_⟩
  have h: ∃ i,s (vtx 0) ∈ O i:=⟨i,hs _⟩
  have h1: h.choose = i:=by
    by_contra h2
    exact (hd h2).le_bot ⟨h.choose_spec,hs _⟩
  rw [Pi.sub_apply,sub_eq_zero]
  simp only [dif_pos h,h1]
lemma cutO (hO: ∀ i,IsOpen (O i)) (hd: Pairwise fun i j => Disjoint (O i) (O j)) (i: ℕ)
    {z: Cochain X q} (hz: z ∈ V (univ \ ⋃ i,O i)):
    cut (O i) z ∈ V (univ \ O i) ∧ z - cut (O i) z ∈ V (O i) ∧
      δ (cut (O i) z) - cut (O i) (δ z) ∈ V univ:=by
  have h1: ∀ {q} {z: Cochain X q},z ∈ V (univ \ ⋃ i,O i) → cut (O i) z ∈ V (univ \ O i):=
    fun hz => V_cut' (V_sub hz fun x hx => ⟨trivial,fun h => by
      obtain ⟨j,hj⟩:=mem_iUnion.1 h
      have hij: j ≠ i:=by rintro rfl; exact hx.1.2 hj
      exact (((hd hij).closure_right (hO j)).le_bot ⟨hj,hx.2⟩)⟩)
  have h2: ∀ {q} (z: Cochain X q),z - cut (O i) z ∈ V (O i):=fun z => by
    have:=V_cut_int (O i) z
    rw [(hO i).interior_eq] at this
    convert this using 1
    exact sub_eq_of_eq_add' (cut_compl _ z).symm
  refine ⟨h1 hz,h2 z,V_sup (O:=O i) ?_ (sub_mem (V_δ (h1 hz)) (h1 (V_δ hz)))⟩
  have:=sub_mem (h2 (δ z)) (V_δ (h2 z))
  convert this using 1; rw [map_sub]; abel
lemma cut_Cy (hO: ∀ i,IsOpen (O i)) (hd: Pairwise fun i j => Disjoint (O i) (O j)) (i: ℕ)
    {z: Cochain X q} (hz: z ∈ Cy univ (⋃ i,O i) q): cut (O i) z ∈ Cy univ (O i) q:=by
  obtain ⟨h1,-,h3⟩:=cutO hO hd i hz.1
  refine ⟨h1,?_⟩
  have:=add_mem h3 (V_cut (O i) hz.2)
  rw [sub_add_cancel] at this; exact this
lemma cut_Ex (hO: ∀ i,IsOpen (O i)) (hd: Pairwise fun i j => Disjoint (O i) (O j)) (i: ℕ)
    {z: Cochain X q} (hz: z ∈ Ex univ (⋃ i,O i) q): cut (O i) z ∈ Ex univ (O i) q:=by
  cases q with
  | zero => exact V_cut _ hz
  | succ q =>
    obtain ⟨b,hb,hb'⟩:=mem_Ex.1 hz
    obtain ⟨h1,-,h3⟩:=cutO hO hd i hb
    refine mem_Ex.2 ⟨_,h1,?_⟩
    have:=sub_mem (V_cut (O i) hb') h3
    convert this using 1; rw [map_sub]; abel
lemma fin_sum [CompactSpace X] (hO: ∀ i,IsOpen (O i))
    (hd: Pairwise fun i j => Disjoint (O i) (O j)) {z: Cochain X q}
    (hz: z ∈ V (univ \ ⋃ i,O i)): ∃ F: Finset ℕ,z - ∑ i ∈ F,cut (O i) z ∈ V univ ∧
      ∀ i ∉ F,cut (O i) z ∈ V univ:=by
  classical
  obtain ⟨F,hF⟩:=(supp_closed z).isCompact.elim_finite_subcover O hO fun x hx => by
    by_contra h; exact hx (hz x ⟨trivial,h⟩)
  have h1: ∀ x ∉ ⋃ i ∈ F,O i,Van z x:=fun x hx => by
    by_contra h; exact hx (hF h)
  have h2: ∀ i ∉ F,cut (O i) z ∈ V univ:=fun i hi =>
    V_sup (V_cut _ fun x hx => h1 x fun h => by
      simp only [mem_iUnion] at h
      obtain ⟨j,hj,hxj⟩:=h
      exact (hd (show j ≠ i by rintro rfl; exact hi hj)).le_bot ⟨hxj,hx⟩) (cutO hO hd i hz).1
  refine ⟨F,fun x _ => ?_,h2⟩
  by_cases hx: x ∈ ⋃ i ∈ F,O i
  · simp only [mem_iUnion] at hx
    obtain ⟨j,hj,hxj⟩:=hx
    refine V_mono (singleton_subset_iff.2 hxj) ?_ x rfl
    rw [← Finset.add_sum_erase _ _ hj,← sub_sub]
    refine sub_mem (cutO hO hd j hz).2.1 (sum_mem fun i hi => V_sub (cutO hO hd i hz).1
      fun y hy => ⟨trivial,fun h => (hd (Finset.ne_of_mem_erase hi)).le_bot ⟨h,hy⟩⟩)
  · refine V_pt.1 (sub_mem (V_pt.2 (h1 x hx)) (sum_mem fun i _ => V_cut _ (V_pt.2 (h1 x hx))))
theorem DU.disj [CompactSpace X] {lam: Cochain X n →ₗ[ℝ] ℝ} (hl: ∀ c ∈ Ex univ univ n,lam c = 0)
    (hO: ∀ i,IsOpen (O i)) (hd: Pairwise fun i j => Disjoint (O i) (O j))
    (h: ∀ i,DU lam (O i)): DU lam (⋃ i,O i):=by
  have hV: ∀ {q} {c: Cochain X q},(∀ i,c ∈ V (O i)) → c ∈ V (⋃ i,O i):=fun h x hx => by
    obtain ⟨i,hi⟩:=mem_iUnion.1 hx; exact h i x hi
  have hm: ∀ i,O i ⊆ ⋃ i,O i:=fun i => subset_iUnion O i
  intro p q hn
  constructor
  · intro c hc hcz
    have h1:=fun i => (h i p q hn).1 c (V_mono (hm i) hc) fun z hz => hcz z
      ⟨V_sub hz.1 fun x hx => ⟨trivial,fun h => hx.2 (hm i h)⟩,hz.2⟩
    cases p with
    | zero => exact hV h1
    | succ p =>
      choose b hb using fun i => Ex_open.1 (h1 i)
      obtain ⟨b',hb'⟩:=glueN hO hd b
      refine Ex_open.2 ⟨b',hV fun i => ?_⟩
      have:=sub_mem (hb i) (V_δ (hb' i))
      convert this using 1; rw [map_sub]; abel
  · intro μ hμ
    choose c hc hc' using fun i => (h i p q hn).2 μ fun z hz =>
      hμ z (Ex_mono (fun x hx => hm i hx.2) _ hz)
    obtain ⟨c',h1⟩:=glueN hO hd c
    refine ⟨c',hV fun i => ?_,fun z hz => ?_⟩
    · have:=add_mem (V_δ (h1 i)) (hc i)
      rwa [map_sub,sub_add_cancel] at this
    · obtain ⟨F,hF,-⟩:=fin_sum hO hd hz.1
      have h2:=hμ _ (V_le_Ex _ _ _ hF)
      rw [map_sub,sub_eq_zero,map_sum] at h2
      rw [h2,lam_r hl hF,map_sum,map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h3:=cut_Cy hO hd i hz
      rw [hc' i _ h3,lam_congr hl (h1 i) h3.1]
lemma DU.empty {lam: Cochain X n →ₗ[ℝ] ℝ}: DU lam (∅: Set X):=fun p q _ =>
  ⟨fun c _ _ => V_le_Ex _ _ _ fun _ h => h.elim,fun μ hμ => ⟨0,fun _ h => h.elim,fun z hz => by
    rw [hμ z (V_le_Ex _ _ _ (V_sub hz.1 fun _ _ => ⟨trivial,fun h => h⟩)),map_zero,
      LinearMap.zero_apply,map_zero]⟩⟩
end
variable [TopologicalSpace M] [ChartedSpace (E n) M] [CompactSpace M] [T2Space M]
lemma Pt.cy {x: M} {w: Cochain M n} (h: Pt x w) {O: Set M} (hx: x ∈ O): w ∈ Cy univ O n:=by
  obtain ⟨h1,O',hO',hx',h2⟩:=h
  refine ⟨V_sub h1 fun y hy => ⟨trivial,fun h => hy.2 (by rw [mem_singleton_iff.1 h]; exact hx)⟩,?_⟩
  have h3: δ w ∈ V O':=by
    have:=(Ex_le_Cy _ _ _ h2).2
    change δ _ ∈ V O' at this
    rwa [map_sub,δ_ω,sub_zero] at this
  exact V_sup h3 (V_δ (V_sub h1 fun y hy => ⟨trivial,fun h => hy.2 (by
    rw [mem_singleton_iff.1 h]; exact hx')⟩))
lemma PA.empty: PA n (∅: Set M) where
  top q _ z hz:=V_le_Ex _ _ _ (V_sub hz.1 fun _ _ => ⟨trivial,fun h => h⟩)
  span z hz:=Submodule.mem_sup_left (V_le_Ex _ _ _ (V_sub hz.1 fun _ _ => ⟨trivial,fun h => h⟩))
  ex:=⟨0,fun _ _ => rfl,fun _ h => h.elim⟩
lemma span_mono {O O': Set M} (h: O ⊆ O'):
    Ex univ O n ⊔ Submodule.span ℝ {w | ∃ x ∈ O,Pt x w} ≤
      Ex univ O' n ⊔ Submodule.span ℝ {w | ∃ x ∈ O',Pt x w}:=
  sup_le_sup (Ex_mono (fun _ hx => h hx.2) _)
    (Submodule.span_mono fun _ ⟨x,hx,hw⟩ => ⟨x,h hx,hw⟩)
theorem PA.union {A O₁ O₂: Set M} (h: (O₁ ∪ O₂) ∩ closure A ⊆ O₁)
    (h': (O₁ ∪ O₂) ∩ closure Aᶜ ⊆ O₂) (h1: PA n O₁) (h2: PA n O₂) (h12: PA n (O₁ ∩ O₂)):
    PA n (O₁ ∪ O₂) where
  top q hq z hz:=by
    obtain ⟨z₁,hz₁,z₂,hz₂,rfl⟩:=(split h h' hz).2 (h12.top _ (by omega) (split h h' hz).1)
    exact add_mem (Ex_mono (fun x hx => Or.inl hx.2) _ (h1.top q hq hz₁))
      (Ex_mono (fun x hx => Or.inr hx.2) _ (h2.top q hq hz₂))
  span z hz:=by
    obtain ⟨z₁,hz₁,z₂,hz₂,rfl⟩:=(split h h' hz).2 (h12.top _ (by omega) (split h h' hz).1)
    exact add_mem (span_mono subset_union_left (h1.span hz₁))
      (span_mono subset_union_right (h2.span hz₂))
  ex:=by
    obtain ⟨l₁,h3,h4⟩:=h1.ex
    obtain ⟨l₂,h5,h6⟩:=h2.ex
    obtain ⟨l,h7,h8⟩:=fac (Cy univ O₂ n) LinearMap.id (l₂ - l₁) (Cy univ O₁ n) fun z hz2 hz1 => by
      obtain ⟨e,he,w,hw,rfl⟩:=Submodule.mem_sup.1 (h12.span ⟨V_cap hz1.1 hz2.1,hz1.2⟩)
      have h9: ∀ w ∈ Submodule.span ℝ {w | ∃ x ∈ O₁ ∩ O₂,Pt x w},(l₂ - l₁) w = 0:=fun w hw => by
        induction hw using Submodule.span_induction with
        | mem w hw =>
          obtain ⟨x,hx,hw⟩:=hw
          rw [LinearMap.sub_apply,h4 x hx.1 w hw,h6 x hx.2 w hw,sub_self]
        | zero => exact map_zero _
        | add x y _ _ hx hy => rw [map_add,hx,hy,add_zero]
        | smul a x _ hx => rw [map_smul,hx,smul_zero]
      rw [map_add,h9 w hw,LinearMap.sub_apply,h3 e (Ex_mono (fun x hx => hx.2.1) _ he),
        h5 e (Ex_mono (fun x hx => hx.2.2) _ he),sub_self,add_zero]
    have e1: ∀ z ∈ Cy univ O₁ n,(l₁ + l) z = l₁ z:=fun z hz => by
      rw [LinearMap.add_apply,h7 z hz,add_zero]
    have e2: ∀ z ∈ Cy univ O₂ n,(l₁ + l) z = l₂ z:=fun z hz => by
      have:=h8 z hz
      rw [LinearMap.id_apply,LinearMap.sub_apply] at this
      rw [LinearMap.add_apply,this]; ring
    refine ⟨l₁ + l,fun c hc => ?_,fun x hx w hw => ?_⟩
    · have e3: ∀ {c},c ∈ V univ → (l₁ + l) c = 0:=fun hc => by
        have:=V_le_Ex univ O₁ n hc
        rw [e1 _ (Ex_le_Cy _ _ _ this),h3 _ this]
      cases n with
      | zero => exact e3 hc
      | succ n =>
        obtain ⟨b,hb,hb'⟩:=mem_Ex.1 hc
        have e4: δ (cut A b) ∈ Ex univ O₁ (n+1):=mem_Ex.2 ⟨_,V_off h hb,by simp⟩
        have e5: δ (cut Aᶜ b) ∈ Ex univ O₂ (n+1):=mem_Ex.2 ⟨_,V_off (by rwa [union_comm])
          (by rw [union_comm]; exact hb),by simp⟩
        rw [← sub_add_cancel c (δ b),map_add,e3 hb']
        nth_rw 1 [← cut_compl A b]
        rw [map_add,map_add,e1 _ (Ex_le_Cy _ _ _ e4),e2 _ (Ex_le_Cy _ _ _ e5),h3 _ e4,h5 _ e5]
        simp
    · rcases hx with hx | hx
      · rw [e1 w (hw.cy hx),h4 x hx w hw]
      · rw [e2 w (hw.cy hx),h6 x hx w hw]
theorem PA.disj {O: ℕ → Set M} (hO: ∀ i,IsOpen (O i))
    (hd: Pairwise fun i j => Disjoint (O i) (O j)) (h: ∀ i,PA n (O i)): PA n (⋃ i,O i) where
  top q hq z hz:=by
    obtain ⟨F,hF,-⟩:=fin_sum hO hd hz.1
    rw [← sub_add_cancel z (∑ i ∈ F,cut (O i) z)]
    exact add_mem (V_le_Ex _ _ _ hF) (sum_mem fun i _ =>
      Ex_mono (fun x hx => subset_iUnion O i hx.2) _ ((h i).top q hq (cut_Cy hO hd i hz)))
  span z hz:=by
    obtain ⟨F,hF,-⟩:=fin_sum hO hd hz.1
    rw [← sub_add_cancel z (∑ i ∈ F,cut (O i) z)]
    exact add_mem (Submodule.mem_sup_left (V_le_Ex _ _ _ hF)) (sum_mem fun i _ =>
      span_mono (subset_iUnion O i) ((h i).span (cut_Cy hO hd i hz)))
  ex:=by
    choose l h1 h2 using fun i => (h i).ex
    have hV: ∀ i,∀ c ∈ V univ,l i c = 0:=fun i c hc => h1 i c (V_le_Ex _ _ _ hc)
    have hf: ∀ z ∈ Cy univ (⋃ i,O i) n,(Function.support fun i => l i (cut (O i) z)).Finite:=
      fun z hz => by
        obtain ⟨F,-,hF⟩:=fin_sum hO hd hz.1
        refine F.finite_toSet.subset fun i hi => ?_
        by_contra h; exact hi (hV i _ (hF i h))
    let g: Cy univ (⋃ i,O i) n →ₗ[ℝ] ℝ:=
      { toFun:=fun z => ∑ᶠ i,l i (cut (O i) z.1)
        map_add':=fun a b => by
          rw [← finsum_add_distrib (hf a.1 a.2) (hf b.1 b.2)]
          exact finsum_congr fun i => by rw [Submodule.coe_add,map_add,map_add]
        map_smul':=fun r a => by
          rw [RingHom.id_apply,smul_finsum' _ (hf a.1 a.2)]
          exact finsum_congr fun i => by rw [Submodule.coe_smul,map_smul,map_smul] }
    obtain ⟨lam,hlam⟩:=g.exists_extend
    have h3: ∀ z (hz: z ∈ Cy univ (⋃ i,O i) n),lam z = ∑ᶠ i,l i (cut (O i) z):=fun z hz =>
      LinearMap.congr_fun hlam ⟨z,hz⟩
    refine ⟨lam,fun c hc => ?_,fun x hx w hw => ?_⟩
    · rw [h3 c (Ex_le_Cy _ _ _ hc)]
      exact finsum_eq_zero_of_forall_eq_zero fun i => h1 i _ (cut_Ex hO hd i hc)
    · obtain ⟨i,hi⟩:=mem_iUnion.1 hx
      have h4:=cutO hO hd i (hw.cy hx).1
      rw [h3 w (hw.cy hx),finsum_eq_single _ i]
      · have h5:=hV i _ (V_sup h4.2.1 (sub_mem (hw.cy hi).1 h4.1))
        rw [map_sub,sub_eq_zero] at h5
        rw [← h5]; exact h2 i x hi w hw
      · intro j hj
        refine hV j _ (V_sup (O:=O j) (V_cut _ (V_sub hw.1 fun y hy => ⟨trivial,fun h => ?_⟩))
          (cutO hO hd j (hw.cy hx).1).1)
        rw [mem_singleton_iff.1 h] at hy
        exact (hd hj).le_bot ⟨hy,hi⟩
theorem OCell.du {O: Set M} {φ: M → E n} {ψ: E n → M} (h: OCell O φ ψ)
    {lam: Cochain M n →ₗ[ℝ] ℝ} (hl: ∀ c ∈ Ex univ univ n,lam c = 0)
    (hp: ∀ x w,Pt x w → lam w = 1): DU lam O:=by
  obtain ⟨w,hw⟩:=Pt.exists (n:=n) (ψ 0)
  intro p q hn
  cases p with
  | zero =>
    obtain rfl: q = n:=by omega
    refine ⟨fun c hc hcz => ?_,fun μ hμ => ⟨μ w • one,?_,fun z hz => ?_⟩⟩
    · obtain ⟨γ,hγ⟩:=h.H_zero (Cy_open.2 hc)
      have h1:=hcz w (hw.cy (h.mem 0))
      rw [lam_congr hl hγ (hw.cy (h.mem 0)).1,map_smul,LinearMap.smul_apply,map_smul,cu_one,
        hp _ w hw,smul_eq_mul,mul_one] at h1
      rwa [h1,zero_smul,sub_zero] at hγ
    · rw [map_smul,δ_one,smul_zero]; exact zero_mem _
    · obtain ⟨r,hr⟩:=h.span hz (h.mem 0) hw
      have h1:=hμ _ hr
      have h2:=hl _ (Ex_mono (fun _ _ => trivial) _ hr)
      rw [map_sub,map_smul,sub_eq_zero] at h1 h2
      rw [hp _ w hw] at h2
      rw [map_smul,LinearMap.smul_apply,map_smul,cu_one,h1,h2]
      simp only [smul_eq_mul]; ring
  | succ p =>
    exact ⟨fun c hc _ => h.H_pos (Cy_open.2 hc),fun μ hμ => ⟨0,by simp,fun z hz => by
      rw [hμ z (h.ne (by omega) hz),map_zero,LinearMap.zero_apply,map_zero]⟩⟩
end MGe
namespace MGe
open OMA.S_mo_362233 MTo MSm Topology Set
variable {M X: Type} {p q m n k: ℕ}
def uns (L: List (Set X)): Set X:=L.foldr (· ∪ ·) ∅
lemma uns_append (L L': List (Set X)): uns (L ++ L') = uns L ∪ uns L':=by
  induction L with
  | nil => simp [uns]
  | cons B L ih => change B ∪ uns (L ++ L') = B ∪ uns L ∪ uns L'; rw [ih,union_assoc]
lemma uns_map (B: Set X) (L: List (Set X)): uns (L.map (B ∩ ·)) = B ∩ uns L:=by
  induction L with
  | nil => simp [uns]
  | cons C L ih => change B ∩ C ∪ uns (L.map (B ∩ ·)) = B ∩ (C ∪ uns L); rw [ih,inter_union_distrib_left]
section
variable [TopologicalSpace X] (𝓑: Set (Set X)) (P: Set X → Prop)
structure Br: Prop where
  op: ∀ B ∈ 𝓑,IsOpen B
  i: ∀ B ∈ 𝓑,∀ B' ∈ 𝓑,B ∩ B' ∈ 𝓑
  e: P ∅
  b: ∀ B ∈ 𝓑,P B
  u: ∀ O₁ O₂,IsOpen O₁ → IsOpen O₂ → P O₁ → P O₂ → P (O₁ ∩ O₂) → P (O₁ ∪ O₂)
  d: ∀ O: ℕ → Set X,(∀ i,IsOpen (O i)) → (Pairwise fun i j => Disjoint (O i) (O j)) →
    (∀ i,P (O i)) → P (⋃ i,O i)
variable {𝓑 P} (h: Br 𝓑 P)
include h
lemma Br.un_op {L: List (Set X)} (hL: ∀ B ∈ L,B ∈ 𝓑): IsOpen (uns L):=by
  induction L with
  | nil => exact isOpen_empty
  | cons B L ih => exact (h.op B (hL B (by simp))).union (ih fun B hB => hL B (by simp [hB]))
lemma Br.un: ∀ (m: ℕ) (L: List (Set X)),L.length = m → (∀ B ∈ L,B ∈ 𝓑) → P (uns L):=by
  intro m
  induction m with
  | zero => intro L hL _; rw [List.length_eq_zero_iff.1 hL]; exact h.e
  | succ m ih =>
    intro L hL hB
    obtain ⟨B,L,rfl⟩:=List.exists_cons_of_length_eq_add_one hL
    have h1: ∀ C ∈ L,C ∈ 𝓑:=fun C hC => hB C (by simp [hC])
    have h2: L.length = m:=by simpa using hL
    have h3: B ∈ 𝓑:=hB B (by simp)
    refine h.u B (uns L) (h.op B h3) (h.un_op h1) (h.b B h3) (ih L h2 h1) ?_
    rw [← uns_map]
    refine ih _ (by simpa using h2) fun C hC => ?_
    obtain ⟨C',hC',rfl⟩:=List.mem_map.1 hC
    exact h.i _ h3 _ (h1 C' hC')
lemma Br.un_inter {L L': List (Set X)} (hL: ∀ B ∈ L,B ∈ 𝓑) (hL': ∀ B ∈ L',B ∈ 𝓑):
    ∃ L'',(∀ B ∈ L'',B ∈ 𝓑) ∧ uns L'' = uns L ∩ uns L':=by
  induction L with
  | nil => exact ⟨[],by simp,by simp [uns]⟩
  | cons B L ih =>
    obtain ⟨L₁,h1,h2⟩:=ih fun C hC => hL C (by simp [hC])
    refine ⟨L'.map (B ∩ ·) ++ L₁,fun C hC => ?_,?_⟩
    · rcases List.mem_append.1 hC with hC | hC
      · obtain ⟨C',hC',rfl⟩:=List.mem_map.1 hC
        exact h.i _ (hL B (by simp)) _ (hL' C' hC')
      · exact h1 C hC
    · rw [uns_append,uns_map,h2]; exact (union_inter_distrib_right _ _ _).symm
theorem Br.local [CompactSpace X] [TopologicalSpace.MetrizableSpace X] {O: Set X} (hO: IsOpen O)
    (hb: ∀ O' ⊆ O,IsOpen O' → ∀ x ∈ O',∃ B ∈ 𝓑,x ∈ B ∧ B ⊆ O'): P O:=by
  classical
  letI:=TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨K,hK0,hKc,hKi,hKO⟩: ∃ K: ℕ → Set X,K 0 = ∅ ∧ (∀ i,IsCompact (K i)) ∧
      (∀ i,K i ⊆ interior (K (i+1))) ∧ ⋃ i,K i = O:=by
    let f: X → ENNReal:=fun x => Metric.infEDist x Oᶜ
    have hf: Continuous f:=Metric.continuous_infEDist
    refine ⟨fun i => match i with | 0 => ∅ | i+1 => {x | ((i+1: ℕ): ENNReal)⁻¹ ≤ f x},rfl,
      fun i => ?_,fun i => ?_,?_⟩
    · cases i with
      | zero => exact isCompact_empty
      | succ i => exact (isClosed_le continuous_const hf).isCompact
    · cases i with
      | zero => exact empty_subset _
      | succ i =>
        refine Subset.trans (fun x (hx: _ ≤ f x) => ?_) (interior_maximal (t:={x |
          ((i+1 + 1: ℕ): ENNReal)⁻¹ < f x}) (fun x (hx: _ < f x) => (le_of_lt hx: _ ≤ f x))
          (isOpen_lt continuous_const hf))
        exact lt_of_lt_of_le (ENNReal.inv_lt_inv.2 (by exact_mod_cast Nat.lt_succ_self _)) hx
    · ext x
      rw [mem_iUnion]
      constructor
      · rintro ⟨i,hi⟩
        cases i with
        | zero => exact hi.elim
        | succ i =>
          by_contra hx
          have h1: f x = 0:=Metric.infEDist_zero_of_mem hx
          have h2: ((i+1: ℕ): ENNReal)⁻¹ ≤ f x:=hi
          rw [h1,nonpos_iff_eq_zero,ENNReal.inv_eq_zero] at h2
          exact ENNReal.natCast_ne_top _ h2
      · intro hx
        have h1: f x ≠ 0:=fun h1 =>
          ((Metric.mem_iff_infEDist_zero_of_closed hO.isClosed_compl).2 h1) hx
        obtain ⟨i,hi⟩:=ENNReal.exists_inv_nat_lt h1
        exact ⟨i+1,le_trans (ENNReal.inv_le_inv.2 (by exact_mod_cast Nat.le_succ i)) hi.le⟩
  have hKm: Monotone K:=monotone_nat_of_le_succ fun i => (hKi i).trans interior_subset
  let N: ℕ → Set X:=fun i => interior (K (i + 2)) \ K (i - 1)
  have hN: ∀ i,IsOpen (N i):=fun i => isOpen_interior.sdiff (hKc _).isClosed
  have hNO: ∀ i,N i ⊆ O:=fun i x hx => hKO ▸ mem_iUnion.2 ⟨_,interior_subset hx.1⟩
  have hNd: ∀ i j,i + 3 ≤ j → Disjoint (N i) (N j):=fun i j hij =>
    Set.disjoint_left.2 fun x hx hx' => hx'.2 (hKm (by omega) (interior_subset hx.1))
  have hU: ∀ i,∃ L: List (Set X),(∀ B ∈ L,B ∈ 𝓑) ∧ K (i+1) \ interior (K i) ⊆ uns L ∧
      uns L ⊆ N i:=by
    intro i
    have h1: IsCompact (K (i+1) \ interior (K i)):=(hKc _).diff isOpen_interior
    refine h1.induction_on (p:=fun S => ∃ L: List (Set X),(∀ B ∈ L,B ∈ 𝓑) ∧ S ⊆ uns L ∧ uns L ⊆ N i)
      ⟨[],by simp,by simp,by simp [uns]⟩ (fun S T hST ⟨L,h1,h2,h3⟩ => ⟨L,h1,hST.trans h2,h3⟩)
      (fun S T ⟨L,h1,h2,h3⟩ ⟨L',h1',h2',h3'⟩ => ⟨L ++ L',fun B hB =>
        (List.mem_append.1 hB).elim (h1 B) (h1' B),by
          rw [uns_append]; exact union_subset_union h2 h2',by
          rw [uns_append]; exact union_subset h3 h3'⟩) fun x hx => ?_
    obtain ⟨B,hB,hxB,hBN⟩:=hb (N i) (hNO i) (hN i) x ⟨hKi _ hx.1,fun h2 => by
      cases i with
      | zero => rw [Nat.zero_sub,hK0] at h2; exact h2
      | succ i => exact hx.2 (hKi i h2)⟩
    exact ⟨B,mem_nhdsWithin_of_mem_nhds ((h.op B hB).mem_nhds hxB),[B],by simpa using hB,
      by simp [uns],by simpa [uns] using hBN⟩
  choose L hL1 hL2 hL3 using hU
  have hUo: ∀ i,IsOpen (uns (L i)):=fun i => h.un_op (hL1 i)
  have hfin: ∀ (J: ℕ → Prop) (m: ℕ),∃ L': List (Set X),(∀ B ∈ L',B ∈ 𝓑) ∧
      uns L' = ⋃ j,⋃ (_: J j ∧ j < m),uns (L j):=by
    intro J m
    induction m with
    | zero => exact ⟨[],by simp,by simp [uns]⟩
    | succ m ih =>
      obtain ⟨L',h1,h2⟩:=ih
      by_cases hJ: J m
      · refine ⟨L m ++ L',fun B hB => (List.mem_append.1 hB).elim (hL1 m B) (h1 B),?_⟩
        rw [uns_append,h2]
        ext x
        simp only [mem_union,mem_iUnion,exists_prop]
        constructor
        · rintro (hx | ⟨j,hj,hx⟩)
          exacts [⟨m,⟨hJ,by omega⟩,hx⟩,⟨j,⟨hj.1,by omega⟩,hx⟩]
        · rintro ⟨j,hj,hx⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj.2 with h | rfl
          exacts [Or.inr ⟨j,⟨hj.1,h⟩,hx⟩,Or.inl hx]
      · refine ⟨L',h1,h2.trans ?_⟩
        ext x
        simp only [mem_iUnion,exists_prop]
        refine exists_congr fun j => and_congr_left fun _ => and_congr_right fun hj => ?_
        have: j ≠ m:=by rintro rfl; exact hJ hj
        omega
  let Z: (ℕ → Prop) → Set X:=fun J => ⋃ j,⋃ (_: J j),uns (L j)
  have hZo: ∀ J,IsOpen (Z J):=fun J => isOpen_iUnion fun j => isOpen_iUnion fun _ => hUo j
  have key: ∀ (r: ℕ) (J: ℕ → Prop),P (Z (fun j => j % 3 = r % 3) ∩ Z J):=by
    intro r J
    have h1: Z (fun j => j % 3 = r % 3) ∩ Z J = ⋃ k,uns (L (3 * k + r % 3)) ∩ Z J:=by
      rw [← iUnion_inter]
      congr 1
      ext x
      simp only [Z,mem_iUnion,exists_prop]
      constructor
      · rintro ⟨j,hj,hx⟩
        exact ⟨j / 3,by rwa [show 3 * (j / 3) + r % 3 = j by omega]⟩
      · rintro ⟨k,hx⟩; exact ⟨_,by omega,hx⟩
    rw [h1]
    refine h.d _ (fun k => (hUo _).inter (hZo J)) (fun i j hij => ?_) fun k => ?_
    · refine Disjoint.mono (inter_subset_left.trans (hL3 _)) (inter_subset_left.trans (hL3 _)) ?_
      rcases lt_or_gt_of_ne hij with h | h
      exacts [hNd _ _ (by omega),(hNd _ _ (by omega)).symm]
    · obtain ⟨L',h2,h3⟩:=hfin J (3 * k + r % 3 + 3)
      obtain ⟨L'',h4,h5⟩:=h.un_inter (hL1 (3 * k + r % 3)) h2
      have h6: uns (L (3 * k + r % 3)) ∩ Z J = uns L'':=by
        rw [h5,h3]
        ext x
        simp only [Z,mem_inter_iff,mem_iUnion,exists_prop]
        refine and_congr_right fun hx => exists_congr fun j => ⟨fun h => ⟨⟨h.1,?_⟩,h.2⟩,fun h =>
          ⟨h.1.1,h.2⟩⟩
        by_contra h7
        exact (hNd _ _ (not_lt.1 h7)).le_bot ⟨hL3 _ hx,hL3 _ h.2⟩
      rw [h6]; exact h.un _ L'' rfl h4
  have key': ∀ r,P (Z fun j => j % 3 = r % 3):=fun r => by
    have:=key r (fun j => j % 3 = r % 3); rwa [inter_self] at this
  have h2:=h.u _ _ (hZo _) (hZo _) (key' 0) (key' 1) (key 0 _)
  have h3:=h.u _ _ ((hZo _).union (hZo _)) (hZo _) h2 (key' 2) (by
    have:=key 2 (fun j => j % 3 ≠ 2)
    convert this using 1
    rw [inter_comm]
    congr 1
    ext x
    simp only [Z,mem_union,mem_iUnion,exists_prop]
    constructor
    · rintro (⟨j,hj,hx⟩ | ⟨j,hj,hx⟩) <;> exact ⟨j,by omega,hx⟩
    · rintro ⟨j,hj,hx⟩
      rcases (by omega: j % 3 = 0 % 3 ∨ j % 3 = 1 % 3) with h | h
      exacts [Or.inl ⟨j,h,hx⟩,Or.inr ⟨j,h,hx⟩])
  convert h3 using 1
  refine Subset.antisymm (fun x hx => ?_) ?_
  · have h4: ∃ i,x ∈ K i:=by rw [← hKO] at hx; exact mem_iUnion.1 hx
    have h5:=Nat.find_spec h4
    have h6: ∃ j,x ∈ uns (L j):=by
      cases h7: Nat.find h4 with
      | zero => rw [h7,hK0] at h5; exact h5.elim
      | succ i =>
        rw [h7] at h5
        exact ⟨i,hL2 i ⟨h5,fun h8 => Nat.find_min h4 (by omega) (interior_subset h8)⟩⟩
    obtain ⟨j,hj⟩:=h6
    have h7: ∀ r,j % 3 = r % 3 → x ∈ Z fun j => j % 3 = r % 3:=fun r hr => by
      simp only [Z,mem_iUnion,exists_prop]; exact ⟨j,hr,hj⟩
    rcases (by omega: j % 3 = 0 % 3 ∨ j % 3 = 1 % 3 ∨ j % 3 = 2 % 3) with h | h | h
    exacts [Or.inl (Or.inl (h7 0 h)),Or.inl (Or.inr (h7 1 h)),Or.inr (h7 2 h)]
  · have h8: ∀ J,Z J ⊆ O:=fun J => iUnion_subset fun j => iUnion_subset fun _ =>
      (hL3 j).trans (hNO j)
    exact union_subset (union_subset (h8 _) (h8 _)) (h8 _)
end
variable [TopologicalSpace M] [ChartedSpace (E n) M]
def bo (l r: E n): Set (E n):={x | ∀ i,x i ∈ Ioo (l i) (r i)}
lemma bo_open (l r: E n): IsOpen (bo l r):=by
  simp only [bo,setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)
def Bx (b: M): Set (Set M):={B | B = ∅ ∨ ∃ l r: E n,(∀ i,l i < r i) ∧
  bo l r ⊆ (chartAt (E n) b).target ∧ B = (chartAt (E n) b).source ∩ chartAt (E n) b ⁻¹' bo l r}
lemma Bx_inter {b: M} {B B': Set M} (h: B ∈ Bx (n:=n) b) (h': B' ∈ Bx (n:=n) b):
    B ∩ B' ∈ Bx (n:=n) b:=by
  rcases h with rfl | ⟨l,r,h1,h2,rfl⟩
  · exact Or.inl (empty_inter _)
  rcases h' with rfl | ⟨l',r',h1',h2',rfl⟩
  · exact Or.inl (inter_empty _)
  have h3: bo l r ∩ bo l' r' = bo (l ⊔ l') (r ⊓ r'):=by
    ext x
    simp only [bo,mem_inter_iff,mem_setOf_eq,← forall_and]
    refine forall_congr' fun i => ?_
    simp only [mem_Ioo,Pi.sup_apply,Pi.inf_apply,sup_lt_iff,lt_inf_iff]; tauto
  rw [← inter_inter_distrib_left,← preimage_inter,h3]
  by_cases h4: ∀ i,(l ⊔ l') i < (r ⊓ r') i
  · exact Or.inr ⟨_,_,h4,h3 ▸ inter_subset_left.trans h2,rfl⟩
  · left
    obtain ⟨i,hi⟩:=not_forall.1 h4
    refine eq_empty_of_forall_notMem fun x hx => hi ?_
    have:=hx.2 i
    exact this.1.trans this.2
lemma Bx_basis (b: M) {O: Set M} (hO: IsOpen O) (h: O ⊆ (chartAt (E n) b).source) {x: M}
    (hx: x ∈ O): ∃ B ∈ Bx (n:=n) b,x ∈ B ∧ B ⊆ O:=by
  let e:=chartAt (E n) b
  have h1: IsOpen (e.target ∩ e.symm ⁻¹' O):=e.symm.continuousOn.isOpen_inter_preimage e.open_target hO
  obtain ⟨ε,hε,h2⟩:=Metric.isOpen_iff.1 h1 (e x) ⟨e.map_source (h hx),by
    rw [mem_preimage,e.left_inv (h hx)]; exact hx⟩
  have h3: bo (fun i => e x i - ε) (fun i => e x i + ε) ⊆ Metric.ball (e x) ε:=fun y hy => by
    rw [Metric.mem_ball,dist_pi_lt_iff hε]
    intro i
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [(hy i).1,(hy i).2]
  refine ⟨_,Or.inr ⟨_,_,fun i => by linarith,(h3.trans h2).trans inter_subset_left,rfl⟩,
    ⟨h hx,fun i => ⟨by linarith,by linarith⟩⟩,fun y hy => ?_⟩
  have:=(h2 (h3 hy.2)).2
  rwa [mem_preimage,e.left_inv hy.1] at this
lemma Bx_cell [CompactSpace M] [T2Space M] (ha: PositiveAtlas n M) (b: M) {l r: E n}
    (h1: ∀ i,l i < r i) (h2: bo l r ⊆ (chartAt (E n) b).target):
    ∃ φ ψ,OCell (n:=n) ((chartAt (E n) b).source ∩ chartAt (E n) b ⁻¹' bo l r) φ ψ:=by
  let e:=chartAt (E n) b
  let g: ∀ _: Fin n,ℝ → ℝ:=fun i t => Real.tan (Real.pi * ((t - l i) / (r i - l i) - 1 / 2))
  let g': ∀ _: Fin n,ℝ → ℝ:=fun i t => l i + (r i - l i) * (Real.arctan t / Real.pi+1 / 2)
  have hr: ∀ i,0 < r i - l i:=fun i => sub_pos.2 (h1 i)
  have hπ:=Real.pi_pos
  have h3: ∀ i,∀ t ∈ Ioo (l i) (r i),Real.pi * ((t - l i) / (r i - l i) - 1 / 2) ∈
      Ioo (-(Real.pi / 2)) (Real.pi / 2):=fun i t ht => by
    have h4: 0 < (t - l i) / (r i - l i):=div_pos (sub_pos.2 ht.1) (hr i)
    have h5: (t - l i) / (r i - l i) < 1:=(div_lt_one (hr i)).2 (by linarith [ht.2])
    constructor <;> nlinarith
  have hg: ∀ i,ContinuousOn (g i) (Ioo (l i) (r i)):=fun i =>
    Real.continuousOn_tan_Ioo.comp (Continuous.continuousOn (by fun_prop)) (h3 i)
  have hg': ∀ i t,g' i t ∈ Ioo (l i) (r i):=fun i t => by
    have h4:=Real.arctan_lt_pi_div_two t
    have h5:=Real.neg_pi_div_two_lt_arctan t
    have h6: -(1 / 2) < Real.arctan t / Real.pi:=by rw [lt_div_iff₀ hπ]; linarith
    have h7: Real.arctan t / Real.pi < 1 / 2:=by rw [div_lt_iff₀ hπ]; linarith
    constructor <;> simp only [g'] <;> nlinarith [hr i]
  have hgg: ∀ i t,g i (g' i t) = t:=fun i t => by
    simp only [g,g']
    rw [add_sub_cancel_left,mul_div_cancel_left₀ _ (hr i).ne',add_sub_cancel_right,
      mul_div_cancel₀ _ hπ.ne',Real.tan_arctan]
  have hg'g: ∀ i,∀ t ∈ Ioo (l i) (r i),g' i (g i t) = t:=fun i t ht => by
    simp only [g,g']
    rw [Real.arctan_tan (h3 i t ht).1 (h3 i t ht).2,mul_div_cancel_left₀ _ hπ.ne',sub_add_cancel,
      mul_div_cancel₀ _ (hr i).ne',add_sub_cancel]
  have hmono: ∀ i,StrictMonoOn (g i) (Ioo (l i) (r i)):=fun i s hs t ht hst => by
    refine Real.strictMonoOn_tan (h3 i s hs) (h3 i t ht) ?_
    have:=(div_lt_div_iff_of_pos_right (hr i)).2 (sub_lt_sub_right hst (l i))
    nlinarith
  let O:=e.source ∩ e ⁻¹' bo l r
  let φ: M → E n:=fun x i => g i (e x i)
  let ψ: E n → M:=fun y => e.symm fun i => g' i (y i)
  have hO: IsOpen O:=e.continuousOn.isOpen_inter_preimage e.open_source (bo_open l r)
  have hc: Cell O φ ψ:=
    { op:=hO
      cφ:=continuousOn_pi.2 fun i => (hg i).comp (((continuous_apply i).comp_continuousOn
        e.continuousOn).mono inter_subset_left) fun x hx => hx.2 i
      cψ:=e.symm.continuousOn.comp_continuous (continuous_pi fun i => by
        simp only [g']; exact (continuous_const.add (continuous_const.mul
          (((Real.continuous_arctan.comp (continuous_apply i)).div_const _).add continuous_const))))
        fun y => h2 fun i => hg' i _
      mem:=fun y => ⟨e.map_target (h2 fun i => hg' i _),by
        rw [mem_preimage,e.right_inv (h2 fun i => hg' i _)]; exact fun i => hg' i _⟩
      l:=fun y => funext fun i => by
        simp only [φ,ψ]; rw [e.right_inv (h2 fun i => hg' i _)]; exact hgg i _
      r:=fun x hx => by
        have: (fun i => g' i (g i (e x i))) = e x:=funext fun i => hg'g i _ (hx.2 i)
        simp only [φ,ψ,this]; exact e.left_inv hx.1 }
  refine ⟨φ,ψ,hc,fun x hx w hw => ?_⟩
  obtain ⟨hw1,O₁,hO₁,hx₁,hw2⟩:=hw
  obtain ⟨O₂,hO₂,hx₂,hw3⟩:=chart_change ha (x:=x) (b:=b) hx.1
  have hO₃: IsOpen (O₁ ∩ O₂ ∩ O):=(hO₁.inter hO₂).inter hO
  have h4: Ω (fun y => φ y - φ x) - Ω (fun y => e y - e x) ∈ Ex (O₁ ∩ O₂ ∩ O) {x} n:=by
    refine Ω_same hO₃ ((hc.cφ.mono inter_subset_right).sub continuousOn_const)
      ((e.continuousOn.mono (inter_subset_right.trans inter_subset_left)).sub continuousOn_const)
      fun y hy hyx => ?_
    have h5: e y ≠ e x:=fun h => hyx (e.injOn hy.2.1 hx.1 h)
    obtain ⟨j,hj⟩:=Function.ne_iff.1 h5
    refine ⟨j,?_⟩
    rcases lt_or_gt_of_ne hj with h | h
    · exact mul_pos_of_neg_of_neg (sub_neg.2 (hmono j (hy.2.2 j) (hx.2 j) h)) (sub_neg.2 h)
    · exact mul_pos (sub_pos.2 (hmono j (hx.2 j) (hy.2.2 j) h)) (sub_pos.2 h)
  have h5: w - Ω (fun y => φ y - φ x) ∈ Ex (O₁ ∩ O₂ ∩ O) {x} n:=by
    have:=sub_mem (sub_mem (Ex_sub (inter_subset_left.trans inter_subset_left) _ hw2)
      (Ex_sub (inter_subset_left.trans inter_subset_right) _ hw3)) h4
    convert this using 1; abel
  have h6:=Ex_pull (O:=O₁ ∩ O₂ ∩ O) (S:={x}) (O':=ψ ⁻¹' (O₁ ∩ O₂ ∩ O)) (S':={φ x})
    (hO₃.preimage hc.cψ) hc.cψ.continuousOn (fun _ h => h) (fun y hy => by
      have: ψ y = x:=hy.2
      rw [mem_singleton_iff,← this,hc.l]) h5
  have h7: pull ψ (Ω fun y => φ y - φ x) = Ω fun y => y - φ x:=by
    rw [pull_Ω]; simp only [hc.l]
  rw [map_sub,h7] at h6
  have hx3: φ x ∈ ψ ⁻¹' (O₁ ∩ O₂ ∩ O):=by rw [mem_preimage,hc.r x hx]; exact ⟨⟨hx₁,hx₂⟩,hx⟩
  obtain ⟨A,hA1,hA2,hA3⟩:=exists_mem_nhds_isClosed_subset ((hO₃.preimage hc.cψ).mem_nhds hx3)
  have h8: pull ψ w - Ω (fun y => y - φ x) ∈ Ex univ {φ x} n:=by
    refine glob (singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 hA1))
      (hA2.closure_eq.trans_subset hA3) (V_sub (O':=univ \ {φ x}) (sub_mem ?_ ?_) fun y hy =>
        ⟨trivial,fun h => hy.2 (by rw [mem_singleton_iff.1 h]; exact hx3)⟩) h6
    · exact V_sub (V_pull hw1 isOpen_univ hc.cψ.continuousOn) fun y hy => ⟨trivial,trivial,fun h =>
        hy.2 (by rw [mem_singleton_iff,← hc.l y]; exact congrArg φ h)⟩
    · exact V_sub (V_Ω isOpen_univ (Continuous.continuousOn (by fun_prop))) fun y hy =>
        ⟨trivial,fun h => hy.2 (sub_eq_zero.1 h)⟩
  have h9: ∀ i,|φ x i| ≤ ‖φ x‖:=fun i => norm_le_pi_norm (φ x) i
  refine ⟨‖φ x‖,?_⟩
  have:=add_mem (Ex_mono (S':=bx n ‖φ x‖) (fun y hy => by
    rw [mem_singleton_iff.1 hy.2]; exact fun i => abs_le.1 (h9 i)) _ h8) (Ω_move (φ x) h9)
  rwa [sub_add_sub_cancel] at this
theorem bredon [CompactSpace M] [T2Space M] (ha: PositiveAtlas n M) (P: Set M → Prop) (h0: P ∅)
    (hc: ∀ O φ ψ,OCell (n:=n) O φ ψ → P O)
    (hu: ∀ O₁ O₂,IsOpen O₁ → IsOpen O₂ → P O₁ → P O₂ → P (O₁ ∩ O₂) → P (O₁ ∪ O₂))
    (hd: ∀ O: ℕ → Set M,(∀ i,IsOpen (O i)) → (Pairwise fun i j => Disjoint (O i) (O j)) →
      (∀ i,P (O i)) → P (⋃ i,O i)) {O: Set M} (hO: IsOpen O): P O:=by
  classical
  haveI: SecondCountableTopology M:=ChartedSpace.secondCountable_of_sigmaCompact (E n) M
  have h1: ∀ b: M,Br (Bx (n:=n) b) P:=fun b =>
    { op:=by
        rintro B (rfl | ⟨l,r,-,-,rfl⟩)
        exacts [isOpen_empty,(chartAt (E n) b).continuousOn.isOpen_inter_preimage
          (chartAt (E n) b).open_source (bo_open l r)]
      i:=fun B hB B' hB' => Bx_inter hB hB'
      e:=h0
      b:=by
        rintro B (rfl | ⟨l,r,h1,h2,rfl⟩)
        · exact h0
        · obtain ⟨φ,ψ,h⟩:=Bx_cell ha b h1 h2
          exact hc _ φ ψ h
      u:=hu
      d:=hd }
  have h2: ∀ (b: M) (O: Set M),IsOpen O → O ⊆ (chartAt (E n) b).source → P O:=fun b O hO h =>
    (h1 b).local hO fun O' h' hO' x hx => Bx_basis b hO' (h'.trans h) hx
  obtain ⟨F,hF⟩:=isCompact_univ.elim_finite_subcover (fun b: M => (chartAt (E n) b).source)
    (fun b => (chartAt (E n) b).open_source) fun x _ => mem_iUnion.2 ⟨x,mem_chart_source _ x⟩
  have h3: ∀ (F: Finset M) (O: Set M),IsOpen O → O ⊆ ⋃ b ∈ F,(chartAt (E n) b).source → P O:=by
    intro F
    induction F using Finset.induction_on with
    | empty => intro O _ h; rw [show O = ∅ by simpa using h]; exact h0
    | insert b F _ ih =>
      intro O hO h
      have h4: O = O ∩ (chartAt (E n) b).source ∪ O ∩ ⋃ b ∈ F,(chartAt (E n) b).source:=by
        rw [← inter_union_distrib_left]
        exact (inter_eq_left.2 (by rwa [Finset.set_biUnion_insert] at h)).symm
      have h5: IsOpen (O ∩ (chartAt (E n) b).source):=hO.inter (chartAt (E n) b).open_source
      have h6: IsOpen (O ∩ ⋃ b ∈ F,(chartAt (E n) b).source):=
        hO.inter (isOpen_biUnion fun b _ => (chartAt (E n) b).open_source)
      rw [h4]
      exact hu _ _ h5 h6 (h2 b _ h5 inter_subset_right) (ih _ h6 inter_subset_right)
        (h2 b _ (h5.inter h6) (inter_subset_left.trans inter_subset_right))
  exact h3 F O hO ((subset_univ _).trans hF)
theorem orient [CompactSpace M] [T2Space M] (ha: PositiveAtlas n M):
    ∃ lam: Cochain M n →ₗ[ℝ] ℝ,(∀ c ∈ Ex univ univ n,lam c = 0) ∧
      (∀ x w,Pt x w → lam w = 1) ∧ (∀ O: Set M,IsOpen O → DU lam O) ∧
      PA n (univ: Set M):=by
  haveI: SecondCountableTopology M:=ChartedSpace.secondCountable_of_sigmaCompact (E n) M
  have h1: ∀ O: Set M,IsOpen O → PA n O:=fun O hO => bredon ha (PA n) PA.empty
    (fun O φ ψ h => h.pa) (fun O₁ O₂ h₁ h₂ h1 h2 h12 => by
      obtain ⟨A,h,h'⟩:=part h₁ h₂; exact PA.union h h' h1 h2 h12)
    (fun O hO hd h => PA.disj hO hd h) hO
  obtain ⟨lam,h2,h3⟩:=(h1 univ isOpen_univ).ex
  have hp: ∀ x w,Pt x w → lam w = 1:=fun x w => h3 x trivial w
  refine ⟨lam,h2,hp,fun O hO => ?_,h1 _ isOpen_univ⟩
  exact bredon ha (DU lam) DU.empty (fun O φ ψ h => h.du h2 hp) (fun O₁ O₂ h₁ h₂ h3 h4 h34 => by
      obtain ⟨A,h,h'⟩:=part h₁ h₂
      exact DU.union h2 h h' h3 h4 h34 ((h1 _ (h₁.inter h₂)).top _ (Nat.lt_succ_self n)))
    (fun O hO hd h => DU.disj h2 hO hd h) hO
end MGe
namespace MGe
open OMA.S_mo_362233 MTo MSm Topology Set
open scoped Manifold ContDiff
variable {M X Y: Type} {p q m n k: ℕ}
section
variable [TopologicalSpace X] [TopologicalSpace Y]
theorem hom_loc {N: Set Y} (hN: IsOpen N) {F: Y × ℝ → X} (hF: ContinuousOn F (N ×ˢ univ))
    {G: Set X} (hG: ∀ y ∈ N,∀ t,F (y,t) ∈ G) {c: Cochain X p} (hc: δ c ∈ V G):
    pull (fun y => F (y,1)) c - pull (fun y => F (y,0)) c ∈ Ex N univ p:=by
  classical
  rcases N.eq_empty_or_nonempty with rfl | ⟨y₀,hy₀⟩
  · exact V_le_Ex _ _ _ fun _ h => h.elim
  let F': ↥N × ℝ → X:=fun y => F (y.1,y.2)
  have hF': Continuous F':=hF.comp_continuous (by fun_prop) fun y => ⟨y.1.2,trivial⟩
  have h1: pull F' c ∈ Cy univ (univ ×ˢ univ) p:=⟨fun x hx => absurd ⟨trivial,trivial⟩ hx.2,
    V_sub (V_pull (c:=δ c) hc isOpen_univ hF'.continuousOn) fun y _ => ⟨trivial,hG _ y.1.2 _⟩⟩
  have h2:=hom isClosed_univ h1 0 1
  let r: Y → ↥N:=fun y => if h: y ∈ N then ⟨y,h⟩ else ⟨y₀,hy₀⟩
  have hr: ∀ y (h: y ∈ N),r y = ⟨y,h⟩:=fun y h => dif_pos h
  have hrc: ContinuousOn r N:=by
    rw [continuousOn_iff_continuous_restrict]
    exact (continuous_id (X:=↥N)).congr fun y => (hr y.1 y.2).symm
  have h3:=Ex_pull (O:=univ) (S:=univ) (O':=N) (S':=univ) hN hrc (fun _ _ => trivial)
    (fun _ _ => trivial) h2
  have h4: ∀ t: ℝ,pull (fun y => F (y,t)) c - pull r (pull (fun y => (y,t)) (pull F' c)) ∈ V N:=
    fun t => V_one hN fun s hs => sub_eq_zero.2 (congrArg c (funext fun x => by
      change F (s x,t) = F ((r (s x)).1,t); rw [hr _ (hs x)]))
  have:=add_mem h3 (V_le_Ex N univ p (sub_mem (h4 1) (h4 0)))
  convert this using 1
  rw [map_sub]; abel
end
noncomputable def cl (t: ℝ): ℝ:=max 0 (min 1 t)
lemma cl_c: Continuous cl:=by unfold cl; fun_prop
lemma cl0: cl 0 = 0:=by simp [cl]
lemma cl1: cl 1 = 1:=by simp [cl]
lemma cl_nn (t: ℝ): 0 ≤ cl t:=le_max_left _ _
lemma cl_le (t: ℝ): cl t ≤ 1:=max_le zero_le_one (min_le_left _ _)
end MGe
namespace MGe
open OMA.S_mo_362233 MTo MSm Topology Set
open scoped Manifold ContDiff
variable {W X Y: Type} {p q m n k d: ℕ}
variable [TopologicalSpace X] [ChartedSpace (E d) X]
theorem top1 [CompactSpace X] [T2Space X] [ConnectedSpace X] (ha: PositiveAtlas d X)
    {lX: Cochain X d →ₗ[ℝ] ℝ} (hD: DU lX univ) {z: Cochain X d} (hz: δ z ∈ V univ) (h0: lX z = 0)
    (hX: ∀ c ∈ Ex univ univ d,lX c = 0): z ∈ Ex univ univ d:=by
  refine (hD d 0 (add_zero d)).1 z hz fun c hc => ?_
  let f: X → ℝ:=fun x => c fun _ => x
  have h1: ∀ x: X,∃ O,IsOpen O ∧ x ∈ O ∧ ∃ γ: ℝ,c - γ • one ∈ V O:=fun x => by
    obtain ⟨B,hB,hxB,-⟩:=Bx_basis (n:=d) x (chartAt (E d) x).open_source subset_rfl
      (mem_chart_source _ x)
    rcases hB with rfl | ⟨l,r,h1,h2,rfl⟩
    · exact hxB.elim
    · obtain ⟨φ,ψ,h3⟩:=Bx_cell ha x h1 h2
      obtain ⟨γ,hγ⟩:=h3.H_zero (Cy_open.2 (V_mono (subset_univ _) hc.2))
      exact ⟨_,h3.op,hxB,γ,hγ⟩
  have h2: ∀ {O: Set X} {γ: ℝ},c - γ • one ∈ V O → ∀ x ∈ O,f x = γ:=fun h x hx => by
    obtain ⟨U,_,hU,h3⟩:=h x hx
    have:=h3 (fun _ => x) continuous_const fun _ => hU
    rw [Pi.sub_apply,sub_eq_zero] at this
    simpa [f,one] using this
  have h3: IsLocallyConstant f:=(IsLocallyConstant.iff_exists_open f).2 fun x => by
    obtain ⟨O,hO,hx,γ,hγ⟩:=h1 x
    exact ⟨O,hO,hx,fun y hy => by rw [h2 hγ y hy,h2 hγ x hx]⟩
  obtain ⟨x₀⟩:=(inferInstance: Nonempty X)
  have h4: c - f x₀ • one ∈ V univ:=fun x _ => by
    obtain ⟨O,hO,hx,γ,hγ⟩:=h1 x
    have: f x₀ = γ:=by rw [← h2 hγ x hx]; exact h3.apply_eq_of_isPreconnected isPreconnected_univ trivial trivial
    rw [this]; exact hγ x hx
  rw [lam_r hX h4,map_smul,one_cu,map_smul,h0,smul_zero]
end MGe
noncomputable section
namespace MGa
open OMA.S_mo_362233 Function Set MGe
open scoped Manifold
variable {X: Type} [TopologicalSpace X] {n: ℕ}
lemma ev_sub (a b: Cochain X n) (z: Ch X n):
    ev (a-b) z = ev a z - ev b z:=by
  suffices ev (a-b) = ev a - ev b from LinearMap.congr_fun this z
  exact sx_ext fun s ↦ by simp
lemma ev_smul (r: ℝ) (a: Cochain X n) (z: Ch X n):
    ev (r • a) z = r * ev a z:=by
  suffices ev (r • a) = r • ev a from LinearMap.congr_fun this z
  exact sx_ext fun s ↦ by simp
lemma cocycle_mod {a b: Cochain X n} (ha: Cocycle a) (hb: Cocycle b) (r: ℝ):
    Cocycle (a - r • b):=by
  rw [cocycle_iff] at *
  intro z
  rw [ev_sub,ev_smul,ha,hb,mul_zero,sub_zero]
lemma exact_germ {a: Cochain X (n+1)} (ha: Cocycle a):
    ExactC a ↔ a ∈ Ex univ univ (n+1):=by
  constructor
  · rintro ⟨b,hb⟩
    refine Ex_open.2 ⟨b,fun x _ ↦ ⟨univ,isOpen_univ,trivial,fun s hs _ ↦ ?_⟩⟩
    exact sub_eq_zero.mpr (hb s hs)
  · intro h
    obtain ⟨b,hb⟩:=Ex_open.1 h
    let c:=a - δ b
    have hc: Cocycle c:=fun s hs ↦ by
      change δ (a - δ b) s = 0
      rw [map_sub,δδ,sub_zero]
      exact ha s hs
    obtain ⟨b',-,hb'⟩:=MSm.small_acyclic
      (𝒰:={O | IsOpen O ∧ ∀ s,Continuous s → (∀ t,s t ∈ O) → c s = 0})
      (fun O hO ↦ hO.1) (fun x ↦ by
        obtain ⟨O,hO,hx,h3⟩:=hb x trivial
        exact ⟨O,⟨hO,h3⟩,hx⟩) hc fun s hs ⟨O,hO,h3⟩ ↦ hO.2 s hs h3
    refine ⟨b + b',fun s hs ↦ ?_⟩
    have h4: delta b' s = a s - δ b s:=hb' s hs
    have h5: delta (b + b') s = δ b s + delta b' s:=congrFun (map_add δ b b') s
    rw [h5,h4,add_sub_cancel]
omit [TopologicalSpace X] in
lemma rat_ω (p: ℕ) (A: Fin p → Set X) (s: Simplex X p):
    ∃ q: ℚ,ω p (fun i ↦ chi (A i)) s = (q: ℝ):=by
  classical
  induction p with
  | zero => exact ⟨1,(Rat.cast_one).symm⟩
  | succ m ih =>
    rw [ω,cu_apply]
    obtain ⟨q,hq⟩:=ih (fun i ↦ A i.succ) _
    have h: ∀ s: Simplex X 1,∃ r: ℚ,δ (chi (A 0)) s = (r: ℝ):=by
      intro σ
      refine ⟨∑ i: Fin 2,(-1: ℚ) ^ i.val *
        (if σ (stdSimplex.map i.succAbove (MSm.vtx 0)) ∈ A 0 then 1 else 0),?_⟩
      rw [δ_apply,Rat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [chi,cut_apply,indicator,apply_ite]
      exact fun h1 h2 ↦ (h2 h1).elim
    obtain ⟨r,hr⟩:=h _
    refine ⟨r*q,?_⟩
    rw [Rat.cast_mul,← hr,← hq]
def pr (f: ℝ →ₗ[ℚ] ℝ) (c: Cochain X n): Cochain X n:=fun s ↦ f (c s)
omit [TopologicalSpace X] in
lemma pr_delta (f: ℝ →ₗ[ℚ] ℝ) (a: Cochain X n): pr f (δ a) = δ (pr f a):=by
  funext s
  unfold pr
  rw [δ_apply,δ_apply,map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (-1: ℝ)^i.val = ((↑((-1: ℚ)^i.val)): ℝ) by simp,
    ← Rat.smul_def,map_smul,Rat.smul_def]
lemma pr_V (f: ℝ →ₗ[ℚ] ℝ) {O: Set X} {a: Cochain X n} (ha: a ∈ V O):
    pr f a ∈ V O:=fun x hx ↦ by
  obtain ⟨U,hU,hxU,h⟩:=ha x hx
  exact ⟨U,hU,hxU,fun s hs hu ↦ (congrArg f (h s hs hu)).trans (map_zero _)⟩
omit [TopologicalSpace X] in
lemma pr_sub (f: ℝ →ₗ[ℚ] ℝ) (a b: Cochain X n): pr f (a - b) = pr f a - pr f b:=
  funext fun _ ↦ map_sub _ _ _
lemma pr_Ex (f: ℝ →ₗ[ℚ] ℝ) {O S: Set X} {a: Cochain X (n+1)}
    (ha: a ∈ Ex O S _): pr f a ∈ Ex O S _:=by
  obtain ⟨b,hb,h⟩:=mem_Ex.1 ha
  refine mem_Ex.2 ⟨_,pr_V f hb,?_⟩
  rw [← pr_delta,← pr_sub]
  exact pr_V f h
lemma pr_ev (f: ℝ →ₗ[ℚ] ℝ) (a: Cochain X n) (z: Ch X n):
    ev (pr f a) z = f (ev a z):=by
  suffices ev (pr f a) = f ∘ₗ ev a from LinearMap.congr_fun this z
  exact sx_ext fun s ↦ by rw [ev_sx,LinearMap.comp_apply,ev_sx]; rfl
lemma rat_pr: ∃ f: ℝ →ₗ[ℚ] ℝ,(∀ q: ℚ,f q = q) ∧ ∀ x: ℝ,∃ q: ℚ,f x = q:=by
  let i:=Algebra.linearMap ℚ ℝ
  obtain ⟨g,hg⟩:=i.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (show Injective i from Rat.cast_injective))
  exact ⟨i ∘ₗ g,fun q ↦ congrArg i (LinearMap.congr_fun hg q),fun x ↦ ⟨g x,rfl⟩⟩
variable [ChartedSpace (E (n+1)) X]
lemma pr_Pt {f: ℝ →ₗ[ℚ] ℝ} (hf: ∀ q: ℚ,f q = q) {a: Cochain X (n+1)}
    {x: X} (ha: Pt x a): Pt x (pr f a):=by
  obtain ⟨h1,O,hO,hx,h2⟩:=ha
  refine ⟨pr_V f h1,O,hO,hx,?_⟩
  have he: ∀ u: X → E (n+1),pr f (Ω u) = Ω u:=by
    intro u
    funext s
    obtain ⟨q,hq⟩:=rat_ω (n+1) (fun i ↦ po fun y ↦ u y i) s
    exact (congrArg f hq).trans ((hf q).trans hq.symm)
  have e:=pr_Ex f h2
  rwa [pr_sub,he] at e
variable [CompactSpace X] [T2Space X] [ConnectedSpace X]
structure Integral (l: Cochain X (n+1) →ₗ[ℝ] ℝ): Prop where
  ex: ∀ c ∈ Ex univ univ (n+1),l c = 0
  pt: ∀ x w,Pt x w → l w = 1
  du: DU l univ
omit [ConnectedSpace X] in
lemma integral_exists (ha: PositiveAtlas (n+1) X): ∃ l,Integral (n:=n) (X:=X) l:=by
  obtain ⟨l,hl,hp,hd,-⟩:=orient ha
  exact ⟨l,hl,hp,hd _ isOpen_univ⟩
variable {l: Cochain X (n+1) →ₗ[ℝ] ℝ}
open scoped ContDiff
variable [IsManifold 𝓘(ℝ,E (n+1)) ∞ X]
lemma Integral.detect (hl: Integral l) (ha: PositiveAtlas (n+1) X) {a: Cochain X (n+1)}
    (hc: Cocycle a): ExactC a ↔ l a = 0:=by
  rw [exact_germ hc]
  exact ⟨hl.ex a,fun h ↦ top1 ha hl.du (fun _ _ ↦
    ⟨univ,isOpen_univ,trivial,fun s hs _ ↦ hc s hs⟩) h hl.ex⟩
omit [IsManifold 𝓘(ℝ,E (n+1)) ∞ X] in
lemma Integral.unit (hl: Integral l):
    ∃ a: Cochain X (n+1),Cocycle a ∧ l a = 1 ∧ ∀ z,∃ q: ℚ,ev a z = (q: ℝ):=by
  obtain ⟨x⟩:=(inferInstance: Nonempty X)
  obtain ⟨w,hw⟩:=Pt.exists (n:=n+1) x
  obtain ⟨a,ha,-,he⟩:=MGe.lift isClosed_univ (hw.cy (mem_univ x))
  obtain ⟨f,hf,hr⟩:=rat_pr
  refine ⟨pr f a,?_,?_,fun z ↦ (pr_ev f a z) ▸ ?_⟩
  · intro s hs
    change δ (pr f a) s = 0
    rw [← pr_delta]
    exact (congrArg f (ha s hs)).trans (map_zero _)
  · have h:=hl.ex _ (pr_Ex f he)
    rwa [pr_sub,map_sub,sub_eq_zero,hl.pt _ _ (pr_Pt hf hw)] at h
  · exact hr _
theorem Integral.fund (hl: Integral l) (ha: PositiveAtlas (n+1) X):
    ∃ z: Ch X (n+1),bd z = 0 ∧ ∀ a,Cocycle a → ev a z = l a:=by
  obtain ⟨a,hc,h1,hq⟩:=hl.unit
  have hne: ¬ ExactC a:=by rw [hl.detect ha hc,h1]; exact one_ne_zero
  rw [exact_iff] at hne
  push Not at hne
  obtain ⟨z,hz,he⟩:=hne
  obtain ⟨q,rq⟩:=hq z
  have nz: (q: ℝ) ≠ 0:=rq ▸ he
  let v:=q⁻¹ • z
  have hv: bd v = 0:=by simp [v,hz]
  have hv1: ev a v = 1:=by rw [show v = _ from rfl,map_smul,Rat.smul_def,rq,
    Rat.cast_inv,inv_mul_cancel₀ nz]
  refine ⟨v,hv,fun b hb ↦ ?_⟩
  have hex:=(hl.detect ha (cocycle_mod hb hc (l b))).2
    (by rw [map_sub,map_smul,h1,smul_eq_mul,mul_one,sub_self])
  have he:=(exact_iff _).1 hex v hv
  rwa [ev_sub,ev_smul,hv1,mul_one,sub_eq_zero] at he
theorem Integral.pairing (hl: Integral l) (ha: PositiveAtlas (n+1) X)
    {v: Ch X (n+1)} (hv: ∀ a,Cocycle a → ev a v = l a)
    {Y: Type} [TopologicalSpace Y] (g: C(X,Y)) (b: Cochain Y (n+1)) (hb: Cocycle b):
    ExactC (pre g b) ↔ ev b (push g v) = 0:=by
  have hc:=cocycle_pre g b hb
  rw [ev_push,hv _ hc,hl.detect ha hc]
end MGa
end
noncomputable section
namespace MGa
open OMA.S_mo_362233 Function Set
open scoped Manifold ContDiff
abbrev D (d: ℕ):=E (4*d+4)
abbrev G (d: ℕ):={p: D d →L[ℝ] D d // p ∘L p = p}
def Realized {d: ℕ} {X: Type} [TopologicalSpace X] [ChartedSpace (E d) X]
    (g: C(X,G d)): Prop:=
  ∃ j: ℝ × X → D d,ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E d)) 𝓘(ℝ,D d) ∞ j ∧
    ∀ x, let f:=mfderiv (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E d)) 𝓘(ℝ,D d) j (0,x)
         Injective f ∧ range (g x).1 = range f
def Test {n: ℕ} (X: Type) [TopologicalSpace X] [ChartedSpace (E (n+1)) X]
    (c: Cochain (G (n+1)) (n+1)): Prop:=
  ∀ j: ℝ × X → D (n+1),
    ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E (n+1))) 𝓘(ℝ,D (n+1)) ∞ j →
    ∀ g: C(X,G (n+1)),
      (∀ x, let f:=mfderiv (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E (n+1))) 𝓘(ℝ,D (n+1)) j (0,x)
            Injective f ∧ range (g x).1 = range f) → ExactC (pre g c)
abbrev ZG (n: ℕ):=Ch (G (n+1)) (n+1)
def Images (n: ℕ) (X: Type) [TopologicalSpace X] [ChartedSpace (E (n+1)) X]:
    Set (ZG n):=
  {z | ∃ g: C(X,G (n+1)),Realized g ∧ ∃ v: Ch X (n+1),bd v = 0 ∧
    (∃ l,Integral (n:=n) (X:=X) l ∧ ∀ a,Cocycle a → ev a v = l a) ∧ push g v = z}
def Examples (n k: ℕ): Set (ZG n):=
  {v | ∃ (Z: Type) (_: TopologicalSpace Z) (_: T2Space Z) (_: CompactSpace Z)
    (_: ConnectedSpace Z) (_: ChartedSpace (E (n+1)) Z)
    (_: IsManifold 𝓘(ℝ,E (n+1)) ∞ Z),PositiveAtlas (n+1) Z ∧
    FiberedPart (d:=n) k (fun _ ↦ 0) (univ: Set Z) ∧ v ∈ Images n Z}
variable {n k: ℕ}
variable {X Y: Type} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace (E (n+1)) X] [ChartedSpace (E (n+1)) Y]
lemma Test.for_g {c: Cochain (G (n+1)) (n+1)} (h: Test X c)
    (g: C(X,G (n+1))) (hg: Realized g): ExactC (pre g c):=by
  obtain ⟨j,hj,hf⟩:=hg
  exact h j hj g hf
lemma Test.zero {c: Cochain (G (n+1)) (n+1)} (h: Test X c)
    {z: ZG n} (hz: z ∈ Images n X): ev c z = 0:=by
  obtain ⟨g,hg,v,hv,-,rfl⟩:=hz
  rw [ev_push]
  exact (exact_iff _).1 (h.for_g g hg) _ hv
variable [CompactSpace X] [T2Space X] [ConnectedSpace X] [IsManifold 𝓘(ℝ,E (n+1)) ∞ X]
lemma Images.of_realized (ha: PositiveAtlas (n+1) X)
    {g: C(X,G (n+1))} (hg: Realized g): (Images n X).Nonempty:=by
  obtain ⟨l,hl⟩:=integral_exists ha
  obtain ⟨v,hv,he⟩:=hl.fund ha
  exact ⟨_,g,hg,v,hv,⟨l,hl,he⟩,rfl⟩
lemma test_iff (ha: PositiveAtlas (n+1) X)
    {c: Cochain (G (n+1)) (n+1)} (hc: Cocycle c):
    Test X c ↔ ∀ z ∈ Images n X,ev c z = 0:=by
  refine ⟨fun h _ hz ↦ h.zero hz,fun h j hj g hg ↦ ?_⟩
  obtain ⟨l,hl⟩:=integral_exists ha
  obtain ⟨v,hv,he⟩:=hl.fund ha
  exact (hl.pairing ha he g c hc).2 (h _ ⟨g,⟨j,hj,hg⟩,v,hv,⟨l,hl,he⟩,rfl⟩)
def Tests (k: ℕ) (c: Cochain (G (n+1)) (n+1)): Prop:=
  ∀ (Z: Type) [TopologicalSpace Z] [T2Space Z] [CompactSpace Z] [ConnectedSpace Z]
    [ChartedSpace (E (n+1)) Z] [IsManifold 𝓘(ℝ,E (n+1)) ∞ Z],PositiveAtlas (n+1) Z →
    FiberedPart (d:=n) k (fun _ ↦ 0) (univ: Set Z) → Test Z c
lemma tests_iff {c: Cochain (G (n+1)) (n+1)} (hc: Cocycle c):
    Tests k c ↔ ∀ v ∈ Examples n k,ev c v = 0:=by
  constructor
  · rintro h v ⟨Z,t,s,c0,co,at0,man,ha,hf,hv⟩
    exact (h Z ha hf).zero hv
  · intro h Z t s c0 co at0 man ha hf
    exact (test_iff ha hc).2 fun v hv ↦ h v ⟨Z,t,s,c0,co,at0,man,ha,hf,hv⟩
section Signed
variable {V: Type*} [AddCommGroup V]
def signed (u: List (ℤ × V)): V:=(u.map fun x ↦ x.1 • x.2).sum
lemma to_signed {S: Set V} {z: V} (hz: z ∈ AddSubgroup.closure S):
    ∃ u: List (ℤ × V),(∀ x ∈ u,x.2 ∈ S) ∧ signed u = z:=by
  induction hz using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨[(1,x)],by simpa,by simp [signed]⟩
  | zero => exact ⟨[],by simp,rfl⟩
  | add x y _ _ ih jh =>
    obtain ⟨s,hs,rfl⟩:=ih
    obtain ⟨t,ht,rfl⟩:=jh
    exact ⟨s++t,fun x hx ↦ (List.mem_append.1 hx).elim (hs x) (ht x),by simp [signed]⟩
  | neg x hx ih =>
    obtain ⟨s,hs,rfl⟩:=ih
    refine ⟨s.map (fun p ↦ (-p.1,p.2)),?_,?_⟩
    · intro x hx
      obtain ⟨p,hp,rfl⟩:=List.mem_map.1 hx
      exact hs p hp
    · clear hs hx
      induction s with
      | nil => simp [signed]
      | cons a s ih =>
        simp only [signed,List.map_cons,List.sum_cons] at *
        rw [neg_smul,ih,neg_add]
end Signed
variable [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [IsManifold 𝓘(ℝ,E (n+1)) ∞ Y]
def Detects (n k: ℕ) (X Y: Type) [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (E (n+1)) X] [ChartedSpace (E (n+1)) Y]: Prop:=
  ∀ c: Cochain (G (n+1)) (n+1),Cocycle c → Test Y c → Tests k c → Test X c
omit [CompactSpace X] [T2Space X] [ConnectedSpace X] [IsManifold 𝓘(ℝ,E (n+1)) ∞ X] in
theorem integer_relation (hb: PositiveAtlas (n+1) Y) (h: Detects n k X Y)
    {z: ZG n} (hz: z ∈ Images n X):
    ∃ (m: ℕ) (_: 0 < m) (u v: List (ℤ × ZG n)),
      (∀ x ∈ u,x.2 ∈ Images n Y) ∧ (∀ x ∈ v,x.2 ∈ Examples n k) ∧
      ∃ w,bd w = m • z - (signed u + signed v):=by
  obtain ⟨m,hm,w,hw⟩:=integer_detection (Images n Y ∪ Examples n k) z
    (fun c hc h0 ↦ (h c hc ((test_iff hb hc).2 fun v hv ↦ h0 v (Or.inl hv))
      ((tests_iff hc).2 fun v hv ↦ h0 v (Or.inr hv))).zero hz)
  rw [AddSubgroup.closure_union,AddSubgroup.mem_sup] at hw
  obtain ⟨a,ha,b,hb,e⟩:=hw
  obtain ⟨u,hu,rfl⟩:=to_signed ha
  obtain ⟨v,hv,rfl⟩:=to_signed hb
  exact ⟨m,hm,u,v,hu,hv,w,by rw [e,sub_sub_cancel]⟩
def UniqueImage (n: ℕ) (Y: Type) [TopologicalSpace Y] [ChartedSpace (E (n+1)) Y]: Prop:=
  ∀ v ∈ Images n Y,∀ w ∈ Images n Y,∃ u,bd u = v - w
omit [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [IsManifold 𝓘(ℝ,E (n+1)) ∞ Y] in
theorem sum_image (hy: UniqueImage n Y) {v: ZG n} (hv: v ∈ Images n Y)
    (u: List (ℤ × ZG n)) (hu: ∀ x ∈ u,x.2 ∈ Images n Y):
    ∃ p: ℤ,∃ w,bd w = signed u - p • v:=by
  induction u with
  | nil => exact ⟨0,0,by simp [signed]⟩
  | cons a s ih =>
    obtain ⟨p,w,hw⟩:=ih fun x hx ↦ hu x (by simp [hx])
    obtain ⟨t,ht⟩:=hy _ (hu a (by simp)) _ hv
    refine ⟨a.1+p,a.1 • t + w,?_⟩
    rw [map_add,map_zsmul,ht,hw,smul_sub,add_smul]
    simp only [signed,List.map_cons,List.sum_cons]
    abel
omit [CompactSpace X] [T2Space X] [ConnectedSpace X] [IsManifold 𝓘(ℝ,E (n+1)) ∞ X] in
theorem integer_single (hb: PositiveAtlas (n+1) Y) (h: Detects n k X Y)
    {z y: ZG n} (hz: z ∈ Images n X) (hy: y ∈ Images n Y) (hu: UniqueImage n Y):
    ∃ (m: ℕ) (_: 0 < m) (p: ℤ) (v: List (ℤ × ZG n)),(∀ x ∈ v,x.2 ∈ Examples n k) ∧
      ∃ w,bd w = m • z - (p • y + signed v):=by
  obtain ⟨m,hm,u,v,huy,hv,w,hw⟩:=integer_relation hb h hz
  obtain ⟨p,t,ht⟩:=sum_image hu hy u huy
  exact ⟨m,hm,p,v,hv,w+t,by rw [map_add,hw,ht]; abel⟩
end MGa
end
noncomputable section
namespace MGa
open OMA.S_mo_362233 Function Set
open scoped Manifold ContDiff Topology
open MeasureTheory
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8824649b30c0d17088b5efd16199a0f5dfe11be3/proofs/mo-300802.lean#L385-L619 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8824649b30c0d17088b5efd16199a0f5dfe11be3/statements/mo-300802.lean
lemma measure_image_eq_zero_of_lt {d D: ℕ} (hdD: d < D)
    {s: Set (Fin d → ℝ)} {f: (Fin d → ℝ) → (Fin D → ℝ)}
    (hf: ∀ x ∈ s,DifferentiableAt ℝ f x):
    volume (f '' s) = 0:=by
  let projL: (Fin D → ℝ) →ₗ[ℝ] (Fin d → ℝ):=
    { toFun:=fun v i => v ⟨i.1,Nat.lt_trans i.2 hdD⟩
      map_add':=fun _ _ => rfl
      map_smul':=fun _ _ => rfl }
  let proj: (Fin D → ℝ) →L[ℝ] (Fin d → ℝ):=projL.toContinuousLinearMap
  let F: (Fin D → ℝ) → (Fin D → ℝ):=fun v => f (proj v)
  let S: Set (Fin D → ℝ):=proj ⁻¹' s
  have hImg: f '' s = F '' S:=by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      let v: Fin D → ℝ:=fun k => if hk: k.1 < d then x ⟨k.1,hk⟩ else 0
      have hpv: proj v = x:=by
        ext i
        change (if hk: i.1 < d then x ⟨i.1,hk⟩ else 0) = x i
        simp [i.2]
      exact ⟨v,by simpa [S,hpv] using hx,by simp [F,hpv]⟩
    · rintro ⟨v,hv,rfl⟩
      exact ⟨proj v,hv,rfl⟩
  rw [hImg]
  refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f':=fun v => (fderiv ℝ f (proj v)).comp proj)
    (fun v hv => ((hf (proj v) hv).hasFDerivAt.comp v proj.hasFDerivAt).hasFDerivWithinAt)
    (fun v _ => ?_)
  let e: Fin D → ℝ:=Pi.single (M:=fun _: Fin D => ℝ) ⟨d,hdD⟩ (1: ℝ)
  have hpe: proj e = 0:=by
    ext i
    change Pi.single (M:=fun _: Fin D => ℝ) (⟨d,hdD⟩: Fin D) (1: ℝ) ⟨i.1,Nat.lt_trans i.2 hdD⟩ = 0
    have hne: (⟨i.1,Nat.lt_trans i.2 hdD⟩: Fin D) ≠ ⟨d,hdD⟩:=by
      intro h
      have:=congrArg Fin.val h
      exact Nat.ne_of_lt i.2 this
    simp [Pi.single_eq_of_ne hne]
  have hker: ((fderiv ℝ f (proj v)).comp proj) e = 0:=by
    simp [hpe]
  change LinearMap.det (((fderiv ℝ f (proj v)).comp proj).toLinearMap) = 0
  rw [← LinearMap.det_toMatrix' (((fderiv ℝ f (proj v)).comp proj).toLinearMap)]
  refine Matrix.det_eq_zero_of_column_eq_zero ⟨d,hdD⟩ fun i => ?_
  rw [LinearMap.toMatrix'_apply]
  exact congrFun hker i
noncomputable def applyLin {R r: ℕ} (L: Fin R → E r): (Fin R → ℝ) →L[ℝ] E r:=
  LinearMap.toContinuousLinearMap
    { toFun:=fun w => ∑ k: Fin R,w k • L k
      map_add':=fun u v => by
        simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
      map_smul':=fun c u => by
        simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply] }
lemma applyLin_apply {R r: ℕ} (L: Fin R → E r) (w: Fin R → ℝ):
    applyLin L w = ∑ k: Fin R,w k • L k:=rfl
lemma measure_image_prod_eq_zero_of_lt {d D: ℕ} (hdD: d < D)
    {V: Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e: V ≃L[ℝ] (Fin d → ℝ))
    {s: Set V} {f: V → (Fin D → ℝ)}
    (hf: ∀ x ∈ s,DifferentiableAt ℝ f x):
    volume (f '' s) = 0:=by
  have hImg: f '' s = (f ∘ e.symm) '' (e '' s):=by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨e x,⟨x,hx,rfl⟩,by simp⟩
    · rintro ⟨u,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨x,hx,by simp⟩
  rw [hImg]
  refine measure_image_eq_zero_of_lt hdD fun u hu => ?_
  rcases hu with ⟨x,hx,rfl⟩
  have h1: DifferentiableAt ℝ f (e.symm (e x)):=by simpa using hf x hx
  exact h1.comp (e x) e.symm.differentiableAt
lemma solve_column {R' r: ℕ} (i: Fin (R' + 1)) (L: Fin (R' + 1) → E r)
    (w: Fin (R' + 1) → ℝ) (v: E r) (hwi: w i ≠ 0)
    (heq: applyLin L w = v):
    L = Fin.insertNth i
      ((w i)⁻¹ • (v - ∑ k: Fin R',w (i.succAbove k) • (Fin.removeNth i L) k))
      (Fin.removeNth i L):=by
  have hsum: applyLin L w = w i • L i + ∑ k: Fin R',w (i.succAbove k) • (Fin.removeNth i L) k:=by
    rw [applyLin_apply,Fin.sum_univ_succAbove _ i]
    rfl
  have hLi: L i = (w i)⁻¹ • (v - ∑ k: Fin R',w (i.succAbove k) • (Fin.removeNth i L) k):=by
    have h1: w i • L i = v - ∑ k: Fin R',w (i.succAbove k) • (Fin.removeNth i L) k:=by
      rw [← heq,hsum,add_sub_cancel_right]
    rw [← h1,inv_smul_smul₀ hwi]
  rw [← hLi]
  exact (Fin.insertNth_self_removeNth i L).symm
lemma differentiableAt_insertNth {R' r: ℕ} (i: Fin (R' + 1))
    {V: Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g: V → E r} {h: V → (Fin R' → E r)} {x: V}
    (hg: DifferentiableAt ℝ g x) (hh: DifferentiableAt ℝ h x):
    DifferentiableAt ℝ (fun p => Fin.insertNth (α:=fun _ => E r) i (g p) (h p)) x:=by
  refine differentiableAt_pi.2 fun k => ?_
  refine Fin.succAboveCases i ?_ ?_ k
  · simpa using hg
  · intro j
    simpa using (differentiableAt_pi.1 hh j)
section
variable {ι: Type} [Countable ι] {r R: ℕ}
variable {P: Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
lemma low_image {V: Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (h: Module.finrank ℝ V < r) {s: Set V} {f: V → E r}
    (hf: ∀ x ∈ s,DifferentiableAt ℝ f x): volume (f '' s) = 0:=by
  obtain ⟨e⟩: Nonempty (V ≃L[ℝ] E (Module.finrank ℝ V)):=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by simp [E])
  exact measure_image_prod_eq_zero_of_lt h e hf
theorem linear_avoidance (hd: Module.finrank ℝ P < r)
    (s: ι → Set P) (w: ι → P → E R) (v: ι → P → E r)
    (hw: ∀ a,∀ x ∈ s a,DifferentiableAt ℝ (w a) x)
    (hv: ∀ a,∀ x ∈ s a,DifferentiableAt ℝ (v a) x):
    ∃ L: E R →L[ℝ] E r,∀ a,∀ x ∈ s a,w a x ≠ 0 → L (w a x) ≠ v a x:=by
  cases R with
  | zero => exact ⟨0,fun _ _ _ h ↦ (h (Subsingleton.elim _ _)).elim⟩
  | succ R =>
    obtain ⟨e⟩: Nonempty ((Fin (R+1) → E r) ≃L[ℝ] E ((R+1)*r)):=
      FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
        (by simp [E,Module.finrank_pi_fintype])
    let U (a: ι) (i: Fin (R+1)): Set ((Fin R → E r) × P):=
      {z | z.2 ∈ s a ∧ w a z.2 i ≠ 0}
    let φ (a: ι) (i: Fin (R+1)) (z: (Fin R → E r) × P):=
      e (Fin.insertNth i ((w a z.2 i)⁻¹ •
        (v a z.2 - ∑ k: Fin R,w a z.2 (i.succAbove k) • z.1 k)) z.1)
    let Bad:=⋃ a,⋃ i,φ a i '' U a i
    have hBad: volume Bad = 0:=by
      refine measure_iUnion_null fun a ↦ measure_iUnion_null fun i ↦ low_image ?_ ?_
      · simp only [Module.finrank_prod,E,Module.finrank_pi_fintype,Module.finrank_self,
          Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Nat.cast_id,mul_one]
        rw [add_mul,one_mul]
        omega
      · intro z hz
        have hwz: DifferentiableAt ℝ (fun x: (Fin R → E r) × P ↦ w a x.2) z:=
          (hw a _ hz.1).comp z differentiableAt_snd
        have hvz: DifferentiableAt ℝ (fun x: (Fin R → E r) × P ↦ v a x.2) z:=
          (hv a _ hz.1).comp z differentiableAt_snd
        have hsum: DifferentiableAt ℝ (fun x: (Fin R → E r) × P ↦
            ∑ k: Fin R,w a x.2 (i.succAbove k) • x.1 k) z:=
          DifferentiableAt.fun_sum fun k _ ↦
            (differentiableAt_pi.1 hwz (i.succAbove k)).smul
              (differentiableAt_pi.1 differentiableAt_fst k)
        exact e.differentiableAt.comp z (differentiableAt_insertNth i
          (((differentiableAt_pi.1 hwz i).inv hz.2).smul (hvz.sub hsum)) differentiableAt_fst)
    have hc: Badᶜ.Nonempty:=by
      by_contra h
      rw [not_nonempty_iff_eq_empty,compl_empty_iff] at h
      rw [h] at hBad
      exact isOpen_univ.measure_ne_zero volume univ_nonempty hBad
    obtain ⟨A,hA⟩:=hc
    let L:=e.symm A
    refine ⟨applyLin L,fun a x hx hn he ↦ hA ?_⟩
    obtain ⟨i,hi⟩:=Function.ne_iff.mp hn
    change w a x i ≠ 0 at hi
    refine mem_iUnion.2 ⟨a,mem_iUnion.2 ⟨i,(Fin.removeNth i L,x),⟨hx,hi⟩,?_⟩⟩
    dsimp only [φ]
    rw [← solve_column i L (w a x) (v a x) hi he]
    exact e.apply_symm_apply A
end
end MGa
end
noncomputable section
namespace MGa
open OMA.S_mo_362233 Function Set
open scoped Manifold ContDiff Topology
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8824649b30c0d17088b5efd16199a0f5dfe11be3/proofs/mo-300802.lean#L385-L619 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8824649b30c0d17088b5efd16199a0f5dfe11be3/statements/mo-300802.lean
lemma mfderiv_chartAt_bijective {B: Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {M: Type*} [TopologicalSpace M]
    [ChartedSpace B M] [IsManifold (𝓘(ℝ,B)) ∞ M]
    (p x: M) (hx: x ∈ (chartAt B p).source):
    Bijective (mfderiv (𝓘(ℝ,B)) (𝓘(ℝ,B)) (chartAt B p) x):=by
  let φ:=chartAt B p
  have hφ: MDifferentiableAt (𝓘(ℝ,B)) (𝓘(ℝ,B)) φ x:=
    ((contMDiffOn_chart (I:=𝓘(ℝ,B)) (n:=∞) (x:=p)).contMDiffAt (φ.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hφs: MDifferentiableAt (𝓘(ℝ,B)) (𝓘(ℝ,B)) φ.symm (φ x):=
    ((contMDiffOn_chart_symm (I:=𝓘(ℝ,B)) (n:=∞) (x:=p)).contMDiffAt
      (φ.open_target.mem_nhds (φ.map_source hx))).mdifferentiableAt (by simp)
  have hleft: ∀ u: TangentSpace (𝓘(ℝ,B)) x,
      mfderiv (𝓘(ℝ,B)) (𝓘(ℝ,B)) φ.symm (φ x) (mfderiv (𝓘(ℝ,B)) (𝓘(ℝ,B)) φ x u) = u:=by
    intro u
    have h1:=mfderiv_comp_apply x hφs hφ u
    have hev: (φ.symm ∘ φ) =ᶠ[𝓝 x] id:=by
      filter_upwards [φ.open_source.mem_nhds hx] with y hy
      exact φ.left_inv hy
    rw [← h1,hev.mfderiv_eq,mfderiv_id]
    rfl
  have hright: ∀ v: TangentSpace (𝓘(ℝ,B)) (φ x),
      mfderiv (𝓘(ℝ,B)) (𝓘(ℝ,B)) φ x (mfderiv (𝓘(ℝ,B)) (𝓘(ℝ,B)) φ.symm (φ x) v) = v:=by
    intro v
    have h1:=mfderiv_comp_apply_of_eq (φ x) hφ hφs (φ.left_inv hx) v
    have hev: (φ ∘ φ.symm) =ᶠ[𝓝 (φ x)] id:=by
      filter_upwards [φ.open_target.mem_nhds (φ.map_source hx)] with y hy
      exact φ.right_inv hy
    rw [← h1,hev.mfderiv_eq,mfderiv_id]
    rfl
  exact ⟨fun u v huv => by rw [← hleft u,← hleft v,huv],
    fun v => ⟨mfderiv (𝓘(ℝ,B)) (𝓘(ℝ,B)) φ.symm (φ x) v,hright v⟩⟩
lemma mfderiv_eq_fderiv_comp_chart {B: Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {M: Type*} [TopologicalSpace M]
    [ChartedSpace B M] [IsManifold (𝓘(ℝ,B)) ∞ M]
    {F: Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f: M → F} (hf: ContMDiff (𝓘(ℝ,B)) 𝓘(ℝ,F) ∞ f)
    (p x: M) (hx: x ∈ (chartAt B p).source):
    mfderiv (𝓘(ℝ,B)) 𝓘(ℝ,F) f x =
      (fderiv ℝ (f ∘ (chartAt B p).symm) (chartAt B p x)).comp
        (mfderiv (𝓘(ℝ,B)) (𝓘(ℝ,B)) (chartAt B p) x):=by
  let φ:=chartAt B p
  have hφ: MDifferentiableAt (𝓘(ℝ,B)) (𝓘(ℝ,B)) φ x:=
    ((contMDiffOn_chart (I:=𝓘(ℝ,B)) (n:=∞) (x:=p)).contMDiffAt (φ.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hφs: MDifferentiableAt (𝓘(ℝ,B)) (𝓘(ℝ,B)) φ.symm (φ x):=
    ((contMDiffOn_chart_symm (I:=𝓘(ℝ,B)) (n:=∞) (x:=p)).contMDiffAt
      (φ.open_target.mem_nhds (φ.map_source hx))).mdifferentiableAt (by simp)
  have hf_diff: MDifferentiableAt (𝓘(ℝ,B)) 𝓘(ℝ,F) f (φ.symm (φ x)):=by
    rw [φ.left_inv hx]; exact (hf x).mdifferentiableAt (by simp)
  have hcomp_diff: MDifferentiableAt (𝓘(ℝ,B)) 𝓘(ℝ,F) (f ∘ φ.symm) (φ x):=
    hf_diff.comp (φ x) hφs
  have hev: f =ᶠ[𝓝 x] (f ∘ φ.symm) ∘ φ:=by
    filter_upwards [φ.open_source.mem_nhds hx] with y hy
    simp [φ.left_inv hy]
  rw [hev.mfderiv_eq,mfderiv_comp x hcomp_diff hφ,mfderiv_eq_fderiv]
  rfl
lemma contDiffOn_comp_chart_symm {B: Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {M: Type*} [TopologicalSpace M]
    [ChartedSpace B M] [IsManifold (𝓘(ℝ,B)) ∞ M]
    {F: Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f: M → F} (hf: ContMDiff (𝓘(ℝ,B)) 𝓘(ℝ,F) ∞ f) (p: M):
    ContDiffOn ℝ ∞ (f ∘ (chartAt B p).symm) (chartAt B p).target:=by
  let φ:=chartAt B p
  have hmd: ContMDiffOn (𝓘(ℝ,B)) 𝓘(ℝ,F) ∞ (f ∘ φ.symm) φ.target:=
    hf.comp_contMDiffOn (contMDiffOn_chart_symm (I:=𝓘(ℝ,B)) (x:=p))
  exact (contMDiffOn_iff_contDiffOn.1 hmd)
lemma contDiffAt_comp_chart_symm {B: Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {M: Type*} [TopologicalSpace M]
    [ChartedSpace B M] [IsManifold (𝓘(ℝ,B)) ∞ M]
    {F: Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f: M → F} (hf: ContMDiff (𝓘(ℝ,B)) 𝓘(ℝ,F) ∞ f) (p: M)
    {y: B} (hy: y ∈ (chartAt B p).target):
    ContDiffAt ℝ ∞ (f ∘ (chartAt B p).symm) y:=
  (contDiffOn_comp_chart_symm hf p).contDiffAt ((chartAt B p).open_target.mem_nhds hy)
lemma differentiableAt_fderiv_apply_of_contDiffAt
    {E F: Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g: E → F} {y v: E} (hg: ContDiffAt ℝ ∞ g y):
    DifferentiableAt ℝ (fun p: E × E => fderiv ℝ g p.1 p.2) (y,v):=by
  have hfd: DifferentiableAt ℝ (fderiv ℝ g) y:=
    (hg.fderiv_right (m:=(1: ℕ∞)) (by norm_cast)).differentiableAt (by simp)
  exact (hfd.comp (y,v) differentiableAt_fst).clm_apply differentiableAt_snd
section
variable {B: Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    {M: Type} [TopologicalSpace M] [ChartedSpace B M] [IsManifold 𝓘(ℝ,B) ∞ M]
    {s: Set M} {R r: ℕ} {ι: Type} [Countable ι]
theorem avoid_jet (hs: IsCompact s) (hd: 2 * Module.finrank ℝ B+1 < r)
    {f: M → E R} (hf: ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,E R) ∞ f)
    {g: ι → M → E r} (hg: ∀ i,ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,E r) ∞ (g i)):
    ∃ L: E R →L[ℝ] E r,∀ x ∈ s,∀ u,
      mfderiv 𝓘(ℝ,B) 𝓘(ℝ,E R) f x u ≠ 0 →
      ∀ i (a: ℝ),L (mfderiv 𝓘(ℝ,B) 𝓘(ℝ,E R) f x u) ≠
        a • mfderiv 𝓘(ℝ,B) 𝓘(ℝ,E r) (g i) x u:=by
  obtain ⟨t,ht⟩:=hs.elim_finite_subcover (fun x ↦ (chartAt B x).source)
    (fun x ↦ (chartAt B x).open_source) (fun x _ ↦ mem_iUnion.2 ⟨x,mem_chart_source B x⟩)
  let U (p: ↥t × ι): Set ((B × B) × ℝ):=
    {z | z.1.1 ∈ (chartAt B p.1.val).target}
  let F (p: ↥t × ι) (z: (B × B) × ℝ):=
    fderiv ℝ (f ∘ (chartAt B p.1.val).symm) z.1.1 z.1.2
  let H (p: ↥t × ι) (z: (B × B) × ℝ):=
    z.2 • fderiv ℝ (g p.2 ∘ (chartAt B p.1.val).symm) z.1.1 z.1.2
  have hdim: Module.finrank ℝ ((B × B) × ℝ) < r:=by
    rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_self,← two_mul]
    exact hd
  obtain ⟨L,hL⟩:=linear_avoidance hdim U F H
    (by
      intro p z hz
      have hv:=differentiableAt_fderiv_apply_of_contDiffAt (v:=z.1.2)
        (contDiffAt_comp_chart_symm hf p.1.val (y:=z.1.1) hz)
      have h0:=hv.comp (f:=Prod.fst) z (show DifferentiableAt ℝ Prod.fst z from differentiableAt_fst)
      exact h0)
    (by
      intro p z hz
      have hv:=differentiableAt_fderiv_apply_of_contDiffAt (v:=z.1.2)
        (contDiffAt_comp_chart_symm (hg p.2) p.1.val (y:=z.1.1) hz)
      have h0:=hv.comp (f:=Prod.fst) z (show DifferentiableAt ℝ Prod.fst z from differentiableAt_fst)
      exact (show DifferentiableAt ℝ Prod.snd z from differentiableAt_snd).smul h0)
  refine ⟨L,fun x hx u hu i a ↦ ?_⟩
  obtain ⟨y,hy,hxy⟩:=mem_iUnion₂.1 (ht hx)
  rw [mfderiv_eq_fderiv_comp_chart hf y x hxy] at hu ⊢
  rw [mfderiv_eq_fderiv_comp_chart (hg i) y x hxy]
  exact hL (⟨y,hy⟩,i) ((chartAt B y x,mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) (chartAt B y) x u),a)
    ((chartAt B y).map_source hxy) hu
lemma post_mfderiv {P Q: Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {f: M → P} (hf: ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,P) ∞ f)
    (L: P →L[ℝ] Q) (x: M):
    mfderiv 𝓘(ℝ,B) 𝓘(ℝ,Q) (L ∘ f) x = L.comp (mfderiv 𝓘(ℝ,B) 𝓘(ℝ,P) f x):=by
  rw [mfderiv_comp x (L.contMDiff.mdifferentiable (by simp: (∞: WithTop ℕ∞) ≠ 0) _)
    (hf.mdifferentiable (by simp) _),mfderiv_eq_fderiv,L.fderiv]
  rfl
lemma jet_project (hs: IsCompact s) (hd: 2 * Module.finrank ℝ B+1 < r)
    {F: Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f: M → F} (hf: ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,F) ∞ f)
    (hi: ∀ x ∈ s,Injective (mfderiv 𝓘(ℝ,B) 𝓘(ℝ,F) f x)):
    ∃ j: M → E r,ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,E r) ∞ j ∧
      ∀ x ∈ s,Injective (mfderiv 𝓘(ℝ,B) 𝓘(ℝ,E r) j x):=by
  let e: F ≃L[ℝ] E (Module.finrank ℝ F):=
    ContinuousLinearEquiv.ofFinrankEq (by simp [E])
  have he:=e.toContinuousLinearMap.contMDiff.comp hf
  obtain ⟨L,hL⟩:=avoid_jet hs hd he (g:=fun _: Unit ↦ fun _ ↦ (0: E r))
    (fun _ ↦ contMDiff_const)
  refine ⟨_,L.contMDiff.comp he,fun x hx ↦ ?_⟩
  rw [post_mfderiv he]
  intro u v huv
  by_contra h
  have hn: mfderiv 𝓘(ℝ,B) 𝓘(ℝ,E (Module.finrank ℝ F))
      (e.toContinuousLinearMap ∘ f) x (u - v) ≠ 0:=by
    erw [post_mfderiv hf,map_sub]
    exact sub_ne_zero.mpr fun ee ↦ h (hi x hx (e.injective ee))
  apply hL x hx (u-v) hn () 0
  erw [zero_smul,map_sub,map_sub,sub_eq_zero]
  exact huv
end
theorem jet_exists {d: ℕ} (X: Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (E d) X] [IsManifold 𝓘(ℝ,E d) ∞ X]:
    ∃ j: ℝ × X → D d,ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E d)) 𝓘(ℝ,D d) ∞ j ∧
      ∀ x,Injective (mfderiv (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E d)) 𝓘(ℝ,D d) j (0,x)):=by
  obtain ⟨n,e,he,-,hi⟩:=exists_embedding_euclidean_of_compact (I:=𝓘(ℝ,E d)) (M:=X)
  have hp: ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E d)) 𝓘(ℝ,ℝ × EuclideanSpace ℝ (Fin n)) ∞
      (fun x: ℝ × X ↦ (x.1,e x.2)):=
    contMDiff_fst.prodMk_space (he.comp contMDiff_snd)
  letI: ChartedSpace (ℝ × E d) (ℝ × X):=prodChartedSpace ℝ ℝ (E d) X
  have hm: IsManifold 𝓘(ℝ,ℝ × E d) ∞ (ℝ × X):=by
    rw [modelWithCornersSelf_prod]
    exact inferInstanceAs (IsManifold (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E d)) ∞ (ℝ × X))
  have hd: 2 * Module.finrank ℝ (ℝ × E d)+1 < 4*d+4:=by
    simp [Module.finrank_prod,E]
    omega
  have hs:=isCompact_range (show Continuous (fun x: X ↦ ((0: ℝ),x)) by fun_prop)
  have hp': ContMDiff 𝓘(ℝ,ℝ × E d) 𝓘(ℝ,ℝ × EuclideanSpace ℝ (Fin n)) ∞
      (fun x: ℝ × X ↦ (x.1,e x.2)):=by
    rw [modelWithCornersSelf_prod]
    exact hp
  obtain ⟨j,hj,hij⟩:=jet_project hs hd hp' (by
    intro x _ u v huv
    have aux (P: Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
        (L: (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] P):
        mfderiv 𝓘(ℝ,ℝ × E d) 𝓘(ℝ,P) (L ∘ fun y: ℝ × X ↦ (y.1,e y.2)) x u =
        mfderiv 𝓘(ℝ,ℝ × E d) 𝓘(ℝ,P) (L ∘ fun y: ℝ × X ↦ (y.1,e y.2)) x v:=by
      rw [post_mfderiv hp']
      exact congrArg L huv
    have h₁:=aux _ (ContinuousLinearMap.fst ℝ _ _)
    have h₂:=aux _ (ContinuousLinearMap.snd ℝ _ _)
    rw [modelWithCornersSelf_prod] at h₁ h₂
    change mfderiv (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E d)) 𝓘(ℝ,ℝ) Prod.fst x u =
      mfderiv (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E d)) 𝓘(ℝ,ℝ) Prod.fst x v at h₁
    change mfderiv (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E d)) 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) (e ∘ Prod.snd) x u =
      mfderiv (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E d)) 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) (e ∘ Prod.snd) x v at h₂
    rw [mfderiv_fst] at h₁
    rw [mfderiv_comp x (he.mdifferentiable (by simp) _) mdifferentiableAt_snd,mfderiv_snd] at h₂
    exact Prod.ext h₁ (hi x.2 h₂))
  rw [← modelWithCornersSelf_prod]
  exact ⟨j,hj,fun x ↦ hij _ ⟨x,rfl⟩⟩
end MGa
end
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8824649b30c0d17088b5efd16199a0f5dfe11be3/proofs/PoincareConjecture.poincare_conjecture.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.lean#L347-L355 (via LTS Wiki)
-- Source: PoincareMT/Proofs/M76/Mathlib/OrthogonalKernelProjection.lean
section
open Set
namespace ContinuousLinearMap
variable {E F: Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
theorem isInvertible_self_comp_adjoint_of_surjective (Q: E →L[ℝ] F)
    (hQ: Function.Surjective Q): (Q.comp (adjoint Q)).IsInvertible:=by
  have hker: (Q.comp (adjoint Q)).ker = ⊥:=by
    rw [ker_self_comp_adjoint,← orthogonal_range,
      LinearMap.range_eq_top.mpr hQ,Submodule.top_orthogonal_eq_bot]
  have hinj: Function.Injective (Q.comp (adjoint Q)):=LinearMap.ker_eq_bot.mp hker
  have hsurj: Function.Surjective (Q.comp (adjoint Q)):=
    LinearMap.injective_iff_surjective.mp hinj
  exact ⟨ContinuousLinearEquiv.ofBijective (Q.comp (adjoint Q)) hker
    (LinearMap.range_eq_top.mpr hsurj),rfl⟩
noncomputable def kernelProjectionFormula (Q: E →L[ℝ] F): E →L[ℝ] E:=
  ContinuousLinearMap.id ℝ E - ((adjoint Q).comp (Q.comp (adjoint Q)).inverse).comp Q
theorem starProjection_ker_eq_formula (Q: E →L[ℝ] F) (hQ: Function.Surjective Q):
    Q.ker.starProjection = Q.kernelProjectionFormula:=by
  have hS:=Q.isInvertible_self_comp_adjoint_of_surjective hQ
  ext x
  change Q.ker.starProjection x = x - (adjoint Q) ((Q.comp (adjoint Q)).inverse (Q x))
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · change Q (x - (adjoint Q) ((Q.comp (adjoint Q)).inverse (Q x))) = 0
    have he:=hS.self_apply_inverse (Q x)
    change Q ((adjoint Q) ((Q.comp (adjoint Q)).inverse (Q x))) = Q x at he
    rw [map_sub,he,sub_self]
  · intro w hw
    have hw': Q w = 0:=hw
    rw [sub_sub_cancel,adjoint_inner_left,hw',inner_zero_right]
theorem continuousAt_kernelProjectionFormula (Q: E →L[ℝ] F) (hQ: Function.Surjective Q):
    ContinuousAt (kernelProjectionFormula: (E →L[ℝ] F) → E →L[ℝ] E) Q:=by
  have hadj: ContinuousAt (adjoint: (E →L[ℝ] F) → F →L[ℝ] E) Q:=
    adjoint.continuous.continuousAt
  have hS: ContinuousAt (fun R: E →L[ℝ] F => R.comp (adjoint R)) Q:=
    continuousAt_id.clm_comp hadj
  have hinverse: ContinuousAt (inverse: (F →L[ℝ] F) → F →L[ℝ] F)
      (Q.comp (adjoint Q)):=
    (Q.isInvertible_self_comp_adjoint_of_surjective hQ).contDiffAt_map_inverse
      (n:=0) |>.continuousAt
  have hi: ContinuousAt (fun R: E →L[ℝ] F => (R.comp (adjoint R)).inverse) Q:=
    hinverse.comp (f:=fun R: E →L[ℝ] F => R.comp (adjoint R)) hS
  exact continuousAt_const.sub ((hadj.clm_comp hi).clm_comp continuousAt_id)
theorem continuous_kernel_starProjection:
    Continuous (fun Q: {Q: E →L[ℝ] F // Function.Surjective Q} => Q.val.ker.starProjection):=by
  have he: (fun Q: {Q: E →L[ℝ] F // Function.Surjective Q} => Q.val.ker.starProjection) =
      (fun Q => Q.val.kernelProjectionFormula):=
    funext (fun Q => Q.val.starProjection_ker_eq_formula Q.property)
  rw [he]
  exact continuous_iff_continuousAt.mpr (fun Q =>
    (Q.val.continuousAt_kernelProjectionFormula Q.property).comp
      continuous_subtype_val.continuousAt)
end ContinuousLinearMap
end
noncomputable section
namespace MGa
open OMA.S_mo_362233 Function Set
open scoped Manifold ContDiff Topology
section
open ContinuousLinearMap
variable {B F: Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ B] [FiniteDimensional ℝ F]
set_option maxHeartbeats 650000 in
theorem star_range_continuous:
    Continuous (fun Q: {Q: B →L[ℝ] F // Function.Injective Q} ↦
      Q.val.range.starProjection):=by
  have hs (Q: {Q: B →L[ℝ] F // Function.Injective Q}): Surjective (adjoint Q.val):=by
    change Surjective (adjoint Q.val).toLinearMap
    rw [← LinearMap.range_eq_top,← Submodule.orthogonal_eq_bot_iff,orthogonal_range,
      adjoint_adjoint,LinearMap.ker_eq_bot]
    exact Q.2
  have h:=(continuous_kernel_starProjection (E:=F) (F:=B)).comp
    (show Continuous (fun Q: {Q: B →L[ℝ] F // Injective Q} ↦ (⟨adjoint Q.val,hs Q⟩: {Q: F →L[ℝ] B // Surjective Q})) from
      (adjoint.continuous.comp continuous_subtype_val).subtype_mk _)
  have e (Q: {Q: B →L[ℝ] F // Injective Q}):
      Q.val.range.starProjection = ContinuousLinearMap.id ℝ F -
        (adjoint Q.val).ker.starProjection:=by
    have hq:=congrArg (fun W: Submodule ℝ F ↦ W.starProjection)
      (orthogonal_range Q.val)
    rw [← hq,Submodule.starProjection_orthogonal,sub_sub_cancel]
  simp_rw [e]
  exact continuous_const.sub h
end
variable {d: ℕ}
abbrev EC (d: ℕ):=EuclideanSpace ℝ (Fin (4*d+4))
abbrev ec (d: ℕ): D d ≃L[ℝ] EC d:=(EuclideanSpace.equiv _ ℝ).symm
def project (W: Submodule ℝ (D d)): D d →L[ℝ] D d:=
  (ec d).symm.toContinuousLinearMap.comp
    ((W.map (ec d).toLinearEquiv.toLinearMap).starProjection.comp
      (ec d).toContinuousLinearMap)
lemma project_mem (W: Submodule ℝ (D d)) (x: D d): project W x ∈ W:=by
  obtain ⟨y,hy,e⟩:=Submodule.mem_map.1
    ((W.map (ec d).toLinearEquiv.toLinearMap).starProjection_apply_mem (ec d x))
  change ec d y = _ at e
  change (ec d).symm ((W.map (ec d).toLinearEquiv.toLinearMap).starProjection (ec d x)) ∈ W
  rw [← e,ContinuousLinearEquiv.symm_apply_apply]
  exact hy
lemma project_fixes {W: Submodule ℝ (D d)} {x: D d} (hx: x ∈ W):
    project W x = x:=by
  have h: ec d x ∈ W.map (ec d).toLinearEquiv.toLinearMap:=
    Submodule.mem_map.2 ⟨_,hx,rfl⟩
  change (ec d).symm ((W.map (ec d).toLinearEquiv.toLinearMap).starProjection (ec d x)) = _
  rw [Submodule.starProjection_eq_self_iff.2 h,ContinuousLinearEquiv.symm_apply_apply]
def plane (W: Submodule ℝ (D d)): G d:=
  ⟨project W,ContinuousLinearMap.ext (fun x ↦ project_fixes (project_mem W x))⟩
lemma plane_range (W: Submodule ℝ (D d)): range (plane W).val = W:=by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact project_mem _ _
  · intro h
    exact ⟨x,project_fixes (W:=W) h⟩
section
variable {A B: Type} [TopologicalSpace A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [FiniteDimensional ℝ B]
lemma map_range_basis {U H V: Type}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T: B →L[ℝ] U) (e: H ≃L[ℝ] B) (u: U ≃L[ℝ] V):
    T.range.map u.toLinearEquiv.toLinearMap =
      (u.toContinuousLinearMap.comp (T.comp e.toContinuousLinearMap)).range:=by
  ext y
  constructor
  · intro hy
    obtain ⟨w,hw,hw'⟩:=Submodule.mem_map.1 hy
    obtain ⟨z,hz⟩:=LinearMap.mem_range.1 hw
    change T z = w at hz
    change u w = y at hw'
    exact LinearMap.mem_range.2 ⟨e.symm z,show u (T (e (e.symm z))) = y by
      rw [e.apply_symm_apply,hz,hw']⟩
  · intro hy
    obtain ⟨w,hw⟩:=LinearMap.mem_range.1 hy
    exact Submodule.mem_map.2 ⟨T (e w),LinearMap.mem_range.2 ⟨_,rfl⟩,hw⟩
lemma star_map_cont {U H V: Type}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {f: A → B →L[ℝ] U} (hf: Continuous f) (hi: ∀ x,Injective (f x))
    (e: H ≃L[ℝ] B) (u: U ≃L[ℝ] V):
    Continuous (fun x ↦ ((f x).range.map u.toLinearEquiv.toLinearMap).starProjection):=by
  let J:=fun x ↦ u.toContinuousLinearMap.comp ((f x).comp e.toContinuousLinearMap)
  have hj: Continuous J:=
    (continuous_const (y:=u.toContinuousLinearMap)).clm_comp
      (hf.clm_comp (continuous_const (y:=e.toContinuousLinearMap)))
  have hJ (x: A): Injective (J x):=u.injective.comp ((hi x).comp e.injective)
  have he (x: A): (f x).range.map u.toLinearEquiv.toLinearMap = (J x).range:=by
    exact map_range_basis (f x) e u
  have hd: Continuous (fun x ↦ (⟨J x,hJ x⟩: {L: H →L[ℝ] V // Injective L})):=
    hj.subtype_mk _
  have hc:=(star_range_continuous (B:=H) (F:=V)).comp hd
  refine hc.congr fun x ↦ ?_
  exact congrArg (fun W: Submodule ℝ V ↦ W.starProjection) (he x).symm
lemma cont_plane {f: A → B →L[ℝ] D d} (hf: Continuous f) (hi: ∀ x,Injective (f x)):
    Continuous (fun x ↦ plane (d:=d) (f x).range):=by
  let H:=EuclideanSpace ℝ (Fin (Module.finrank ℝ B))
  let e: H ≃L[ℝ] B:=ContinuousLinearEquiv.ofFinrankEq (by simp [H])
  have hc:=star_map_cont hf hi e (ec d)
  have ht:=(continuous_const (y:=(ec d).symm.toContinuousLinearMap)).clm_comp
    (hc.clm_comp (continuous_const (y:=(ec d).toContinuousLinearMap)))
  exact ht.subtype_mk _
end
end MGa
end
noncomputable section
namespace MGa
open OMA.S_mo_362233 Function Set
open scoped Manifold ContDiff Topology
section
variable {A B M: Type} [TopologicalSpace A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace M] [ChartedSpace B M] [IsManifold 𝓘(ℝ,B) ∞ M] {d: ℕ}
omit [FiniteDimensional ℝ B] in
lemma fderiv_cont {f: M → D d} (hf: ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,D d) ∞ f)
    (p: M) {x: A → M} (hx: Continuous x) (hs: ∀ a,x a ∈ (chartAt B p).source):
    Continuous fun a ↦ fderiv ℝ (f ∘ (chartAt B p).symm) (chartAt B p (x a)):=by
  have hc:=(chartAt B p).continuousOn.comp_continuous hx hs
  refine continuous_iff_continuousAt.2 fun a ↦ ?_
  exact ((contDiffAt_comp_chart_symm hf p ((chartAt B p).map_source (hs a))).fderiv_right
    (m:=(1: ℕ∞)) (by norm_cast)).continuousAt.comp (f:=(chartAt B p) ∘ x) hc.continuousAt
abbrev jet (B: Type) [NormedAddCommGroup B] [NormedSpace ℝ B]
    {N: Type} [TopologicalSpace N] [ChartedSpace B N] (f: N → D d) (x: N):
    TangentSpace 𝓘(ℝ,B) x →L[ℝ] D d:=
  mfderiv 𝓘(ℝ,B) 𝓘(ℝ,D d) f x
theorem plane_linear {f g: M → D d} (hf: ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,D d) ∞ f)
    (hg: ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,D d) ∞ g)
    {x: A → M} (hx: Continuous x) {u v: A → ℝ} (hu: Continuous u) (hv: Continuous v)
    (hi: ∀ a,Injective (u a • jet B f (x a) +
      v a • jet B g (x a))):
    Continuous (fun a ↦ plane (u a • jet B f (x a) +
      v a • jet B g (x a)).range):=by
  refine continuous_iff_continuousAt.2 fun b ↦ ?_
  let p:=x b
  let U:=x ⁻¹' (chartAt B p).source
  have hU: U ∈ 𝓝 b:=
    ((chartAt B p).open_source.preimage hx).mem_nhds (mem_chart_source B p)
  refine ContinuousOn.continuousAt ?_ hU
  rw [continuousOn_iff_continuous_domRestrict]
  let T (a: U):=u a • fderiv ℝ (f ∘ (chartAt B p).symm) (chartAt B p (x a)) +
    v a • fderiv ℝ (g ∘ (chartAt B p).symm) (chartAt B p (x a))
  have hx': Continuous (fun a: U ↦ x a):=hx.comp continuous_subtype_val
  have hs (a: U): x a ∈ (chartAt B p).source:=a.prop
  have hT: Continuous T:=
    ((hu.comp continuous_subtype_val).smul (fderiv_cont hf p hx' hs)).add
      ((hv.comp continuous_subtype_val).smul (fderiv_cont hg p hx' hs))
  have he (a: U): u a • jet B f (x a) +
      v a • jet B g (x a) =
      (T a).comp (mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) (chartAt B p) (x a)):=by
    unfold jet
    rw [mfderiv_eq_fderiv_comp_chart hf p _ (hs a),mfderiv_eq_fderiv_comp_chart hg p _ (hs a)]
    rfl
  have hi' (a: U): Injective (T a):=by
    have he':=hi a
    rw [he a] at he'
    intro z w h
    obtain ⟨y,rfl⟩:=(mfderiv_chartAt_bijective p _ (hs a)).2 z
    obtain ⟨q,rfl⟩:=(mfderiv_chartAt_bijective p _ (hs a)).2 w
    rw [he' h]
  refine (cont_plane hT hi').congr fun a ↦ ?_
  dsimp only [domRestrict]
  rw [he a]
  congr 1
  symm
  ext w
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨y,rfl⟩:=(mfderiv_chartAt_bijective p _ (hs a)).2 z
    exact ⟨y,rfl⟩
theorem plane_cont {f: M → D d} (hf: ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,D d) ∞ f)
    {x: A → M} (hx: Continuous x)
    (hi: ∀ a,Injective (jet B f (x a))):
    Continuous (fun a ↦ plane (jet B f (x a)).range):=by
  simpa using plane_linear hf hf hx (continuous_const (y:=(1:ℝ))) (continuous_const (y:=(0:ℝ)))
    (fun a ↦ by simpa using hi a)
lemma plane_hom {f g: M → D d} (hf: ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,D d) ∞ f)
    (hg: ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,D d) ∞ g)
    {x: A → M} (hx: Continuous x)
    (hi: ∀ a,Injective (jet B f (x a)))
    (hj: ∀ a,Injective (jet B g (x a)))
    (hne: ∀ a w,w ≠ 0 → ∀ t: ℝ,jet B g (x a) w ≠
      t • jet B f (x a) w):
    ContinuousMap.Homotopic ⟨_,plane_cont hf hx hi⟩ ⟨_,plane_cont hg hx hj⟩:=by
  let u:=fun z: unitInterval × A ↦ 1 - (z.1: ℝ)
  let v:=fun z: unitInterval × A ↦ (z.1: ℝ)
  have H:=plane_linear hf hg (hx.comp continuous_snd) (show Continuous u by unfold u; fun_prop)
    (show Continuous v by unfold v; fun_prop)
  refine ⟨⟨⟨_,H ?_⟩,?_,?_⟩⟩
  · intro z p q e
    by_cases h: v z = 0
    · have he: u z = 1:=by change 1 - v z = 1; rw [h,sub_zero]
      simpa [he,h] using hi z.2 (by simpa [he,h] using e)
    by_contra hn
    apply hne z.2 (p-q) (sub_ne_zero.mpr hn) (-(u z) / v z)
    have he:=(map_sub _ p q).trans (sub_eq_zero.mpr e)
    rw [add_apply,smul_apply,
      smul_apply] at he
    apply (smul_right_inj h).mp
    rw [smul_smul,mul_div_cancel₀ _ h,neg_smul]
    exact eq_neg_of_add_eq_zero_right he
  · intro a
    dsimp only [u,v,comp_apply]
    simp
  · intro a
    dsimp only [u,v,comp_apply]
    simp
end
section
variable {A B M: Type} [TopologicalSpace A] {d: ℕ}
lemma idemp_mix {P Q: G d} (h: range P.val = range Q.val) (t: ℝ):
    let K:=(1-t) • P.val + t • Q.val
    K.comp K = K:=by
  have hp (x: D d): P.val (Q.val x) = Q.val x:=by
    obtain ⟨z,hz⟩:=(show Q.val x ∈ range P.val from h.symm ▸ mem_range_self x)
    rw [← hz]
    exact congrArg (fun T: D d →L[ℝ] D d ↦ T z) P.prop
  have hq (x: D d): Q.val (P.val x) = P.val x:=by
    obtain ⟨z,hz⟩:=(show P.val x ∈ range Q.val from h ▸ mem_range_self x)
    rw [← hz]
    exact congrArg (fun T: D d →L[ℝ] D d ↦ T z) Q.prop
  have ha (x: D d): P.val (P.val x) = P.val x:=
    congrArg (fun T: D d →L[ℝ] D d ↦ T x) P.prop
  have hb (x: D d): Q.val (Q.val x) = Q.val x:=
    congrArg (fun T: D d →L[ℝ] D d ↦ T x) Q.prop
  intro K
  ext1 x
  simp only [K,ContinuousLinearMap.comp_apply,add_apply,smul_apply,map_add,
    map_smul,ha,hb,hp,hq,← add_smul,sub_add_cancel,one_smul]
lemma hom_of_range {p q: C(A,G d)} (h: ∀ a,range (p a).val = range (q a).val):
    p.Homotopic q:=by
  let K:=fun z: unitInterval × A ↦ (1 - (z.1: ℝ)) • (p z.2).val + (z.1: ℝ) • (q z.2).val
  have hc: Continuous K:=by unfold K; fun_prop
  refine ⟨⟨⟨_,hc.subtype_mk (fun z ↦ idemp_mix (h z.2) z.1)⟩,?_,?_⟩⟩
  · intro a
    apply Subtype.ext
    simp [K]
  · intro a
    apply Subtype.ext
    simp [K]
variable [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace M] [ChartedSpace B M] [IsManifold 𝓘(ℝ,B) ∞ M]
lemma jets_homotopic [CompactSpace A] {x: A → M} (hx: Continuous x)
    (hd: 2 * Module.finrank ℝ B+1 < 4*d+4)
    {f g: M → D d} (hf: ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,D d) ∞ f)
    (hg: ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,D d) ∞ g)
    (hi: ∀ a,Injective (jet B f (x a))) (hj: ∀ a,Injective (jet B g (x a))):
    ContinuousMap.Homotopic ⟨_,plane_cont hf hx hi⟩ ⟨_,plane_cont hg hx hj⟩:=by
  let b:=fun i: Bool ↦ if i then f else g
  have hb (i: Bool): ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,D d) ∞ (b i):=by
    cases i
    · exact hg
    · exact hf
  obtain ⟨L,hL⟩:=avoid_jet (isCompact_range hx) hd hf hb
  have hL' (a: A) (w: TangentSpace 𝓘(ℝ,B) (x a)) (hw: w ≠ 0) (i: Bool) (t: ℝ):
      jet B (L ∘ f) (x a) w ≠ t • jet B (b i) (x a) w:=by
    have hw': jet B f (x a) w ≠ 0:=fun e ↦ hw (hi a (e.trans (map_zero _).symm))
    unfold jet
    rw [post_mfderiv hf]
    exact hL (x a) (mem_range_self a) w hw' i t
  have hJ (a: A): Injective (jet B (L ∘ f) (x a)):=by
    intro p q e
    by_contra hn
    apply hL' a (p-q) (sub_ne_zero.mpr hn) true 0
    rw [map_sub,e,sub_self,zero_smul]
  exact (plane_hom hf (L.contMDiff.comp hf) hx hi hJ (fun a w hw ↦ hL' a w hw true)).trans
    (plane_hom hg (L.contMDiff.comp hf) hx hj hJ (fun a w hw ↦ hL' a w hw false)).symm
end
section
variable {d: ℕ} {X: Type} [TopologicalSpace X] [CompactSpace X]
  [ChartedSpace (E d) X] [IsManifold 𝓘(ℝ,E d) ∞ X]
theorem realized_exists [T2Space X]: ∃ g: C(X,G d),Realized g:=by
  obtain ⟨j,hj,hij⟩:=jet_exists (d:=d) X
  let: ChartedSpace (ℝ × E d) (ℝ × X):=prodChartedSpace ℝ ℝ (E d) X
  have hm: IsManifold 𝓘(ℝ,ℝ × E d) ∞ (ℝ × X):=by
    rw [modelWithCornersSelf_prod]
    exact inferInstanceAs (IsManifold (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E d)) ∞ (ℝ × X))
  unfold Realized
  rw [← modelWithCornersSelf_prod] at hj hij ⊢
  have hc:=plane_cont hj (show Continuous (fun x: X ↦ ((0:ℝ),x)) by fun_prop) hij
  exact ⟨⟨_,hc⟩,j,hj,fun x ↦ ⟨hij x,plane_range _⟩⟩
theorem Realized.homotopic {p q: C(X,G d)} (hp: Realized p) (hq: Realized q):
    p.Homotopic q:=by
  obtain ⟨f,hf,hi⟩:=hp
  obtain ⟨g,hg,hj⟩:=hq
  let: ChartedSpace (ℝ × E d) (ℝ × X):=prodChartedSpace ℝ ℝ (E d) X
  have hm: IsManifold 𝓘(ℝ,ℝ × E d) ∞ (ℝ × X):=by
    rw [modelWithCornersSelf_prod]
    exact inferInstanceAs (IsManifold (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E d)) ∞ (ℝ × X))
  rw [← modelWithCornersSelf_prod] at hf hi hg hj
  have hd: 2 * Module.finrank ℝ (ℝ × E d)+1 < 4*d+4:=by
    simp [Module.finrank_prod,E]
    omega
  have he:=jets_homotopic (show Continuous (fun x: X ↦ ((0:ℝ),x)) by fun_prop)
    hd hf hg (fun a ↦ (hi a).1) (fun a ↦ (hj a).1)
  refine (hom_of_range ?_).trans (he.trans (hom_of_range ?_))
  · exact fun a ↦ (hi a).2.trans (plane_range (jet (ℝ × E d) f (0,a)).range).symm
  · exact fun a ↦ (plane_range (jet (ℝ × E d) g (0,a)).range).trans (hj a).2.symm
end
end MGa
end
noncomputable section
namespace MGa
open OMA.S_mo_362233 Function Set
open scoped Manifold ContDiff Topology
open MGe
variable {n k: ℕ}
variable {X Y: Type} [TopologicalSpace X] [TopologicalSpace Y]
lemma homotopic_ex {p q: C(X,Y)} (he: p.Homotopic q) {a: Cochain Y n} (ha: Cocycle a):
    pre q a - pre p a ∈ Ex univ univ n:=by
  obtain ⟨H⟩:=he
  let F:=fun u: X × ℝ ↦ H (projIcc 0 1 zero_le_one u.2,u.1)
  have hF: Continuous F:=H.continuous.comp
    ((continuous_projIcc.comp continuous_snd).prodMk continuous_fst)
  have h:=hom_loc isOpen_univ hF.continuousOn (G:=univ) (fun _ _ _ ↦ trivial)
    (show δ a ∈ V univ from fun _ _ ↦ ⟨univ,isOpen_univ,trivial,fun s hs _ ↦ ha s hs⟩)
  have h0: (fun x ↦ F (x,0)) = p:=funext fun x ↦ by
    dsimp only [F]
    rw [projIcc_left]
    exact H.apply_zero x
  have h1: (fun x ↦ F (x,1)) = q:=funext fun x ↦ by
    dsimp only [F]
    rw [projIcc_right]
    exact H.apply_one x
  rw [h1,h0] at h
  exact h
variable [ChartedSpace (E (n+1)) X] [CompactSpace X] [T2Space X]
  [ConnectedSpace X] [IsManifold 𝓘(ℝ,E (n+1)) ∞ X]
theorem Integral.agree {l r: Cochain X (n+1) →ₗ[ℝ] ℝ} (hl: Integral l) (hr: Integral r)
    (ha: PositiveAtlas (n+1) X) {a: Cochain X (n+1)} (hc: Cocycle a): l a = r a:=by
  obtain ⟨x⟩:=(inferInstance: Nonempty X)
  obtain ⟨w,hw⟩:=Pt.exists (n:=n+1) x
  have hm: a - l a • w ∈ Cy univ univ (n+1):=
    sub_mem (Cy_open.2 fun _ _ ↦ ⟨univ,isOpen_univ,trivial,fun s hs _ ↦ hc s hs⟩)
      (Submodule.smul_mem _ _ (hw.cy (mem_univ x)))
  have h:=hr.ex _ (top1 ha hl.du (Cy_open.1 hm) (by simp [hl.pt x w hw]) hl.ex)
  rw [map_sub,map_smul,hr.pt x w hw,smul_eq_mul,mul_one,sub_eq_zero] at h
  exact h.symm
theorem image_nonempty (ha: PositiveAtlas (n+1) X): (Images n X).Nonempty:=by
  obtain ⟨g,hg⟩:=realized_exists (X:=X) (d:=n+1)
  exact Images.of_realized ha hg
theorem unique_image (ha: PositiveAtlas (n+1) X): UniqueImage n X:=by
  rintro _ ⟨p,hp,v,hv,⟨l,hl,hev⟩,rfl⟩ _ ⟨q,hq,w,hw,⟨r,hr,hew⟩,rfl⟩
  refine (bd_detection _).2 fun a hc ↦ ?_
  rw [map_sub,ev_push,ev_push,hev _ (cocycle_pre _ _ hc),hew _ (cocycle_pre _ _ hc),
    ← hl.agree hr ha (cocycle_pre _ _ hc),← map_sub]
  exact hl.ex _ (homotopic_ex (hq.homotopic hp) hc)
theorem test_single (ha: PositiveAtlas (n+1) X) {z: ZG n} (hz: z ∈ Images n X)
    {c: Cochain (G (n+1)) (n+1)} (hc: Cocycle c):
    Test X c ↔ ev c z = 0:=by
  refine ⟨fun h ↦ h.zero hz,fun h ↦ (test_iff ha hc).2 fun w hw ↦ ?_⟩
  have he:=(bd_detection _).1 (unique_image ha w hw z hz) c hc
  rwa [map_sub,h,sub_zero] at he
variable [ChartedSpace (E (n+1)) Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] [IsManifold 𝓘(ℝ,E (n+1)) ∞ Y]
def Relation (n k: ℕ) (z y: ZG n): Prop:=
  ∃ (m: ℕ) (_: 0 < m) (p: ℤ) (v: List (ℤ × ZG n)),(∀ x ∈ v,x.2 ∈ Examples n k) ∧
    ∃ w,bd w = m • z - (p • y + signed v)
theorem ev_signed_zero {c: Cochain (G (n+1)) (n+1)} {v: List (ℤ × ZG n)}
    (hv: ∀ x ∈ v,ev c x.2 = 0): ev c (signed v) = 0:=by
  rw [signed,map_list_sum]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨w,hw,rfl⟩:=List.mem_map.1 hx
  obtain ⟨u,hu,rfl⟩:=List.mem_map.1 hw
  rw [map_zsmul,hv u hu,smul_zero]
theorem detects_iff_relation (ha: PositiveAtlas (n+1) X) (hb: PositiveAtlas (n+1) Y)
    {z y: ZG n} (hz: z ∈ Images n X) (hy: y ∈ Images n Y):
    Detects n k X Y ↔ Relation n k z y:=by
  refine ⟨fun h ↦ integer_single hb h hz hy (unique_image hb),?_⟩
  rintro ⟨m,hm,p,v,hv,w,hw⟩ c hc hcy hce
  apply (test_single ha hz hc).2
  have he:=(cocycle_iff _).1 hc w
  have hv0:=ev_signed_zero (c:=c) (v:=v) fun u hu ↦ (tests_iff hc).1 hce _ (hv u hu)
  rw [hw,map_sub,map_add,map_nsmul,map_zsmul,hv0,hcy.zero hy,smul_zero,add_zero,
    sub_zero,nsmul_eq_mul] at he
  exact (mul_eq_zero.1 he).resolve_left (by positivity)
end MGa
end
noncomputable section
namespace MGa
open OMA.S_mo_362233 Function Set
open scoped Manifold ContDiff Topology
variable {n k: ℕ}
variable {X W: Type} [TopologicalSpace X] [TopologicalSpace W]
  [ChartedSpace (E (n+1)) X] [ChartedSpace (E (n+2)) W]
abbrev BallV (k: ℕ):=EuclideanSpace ℝ (Fin (k+1))
def SmoothSlice {n: ℕ} {X W: Type} [TopologicalSpace X] [TopologicalSpace W]
    [ChartedSpace (E (n+1)) X] [ChartedSpace (E (n+2)) W]
    (h: W → ℝ) (e: X → W): Prop:=
  ContMDiff 𝓘(ℝ,E (n+1)) 𝓘(ℝ,E (n+2)) ∞ e ∧
  (∀ x,h (e x) = 0) ∧
  ∃ (U: Set W) (ρ: W → X),IsOpen U ∧ range e ⊆ U ∧
    ContMDiffOn 𝓘(ℝ,E (n+2)) 𝓘(ℝ,E (n+1)) ∞ ρ U ∧ LeftInverse ρ e
def Ready (n k: ℕ) {W: Type} [TopologicalSpace W] [ChartedSpace (E (n+2)) W]
    (h: W → ℝ) (S: Set W): Prop:=
  ∃ U: Set W,IsOpen U ∧ S ⊆ U ∧ ∃ p: W → BallV k,
    ContMDiffOn 𝓘(ℝ,E (n+2)) 𝓘(ℝ,BallV k) ∞ p U ∧
    ∀ y ∈ S,‖p y‖ = 1 ∧
      ∀ v,inner ℝ (p y) v = 0 → ∃ w,
        mfderiv 𝓘(ℝ,E (n+2)) 𝓘(ℝ,ℝ) h y w = 0 ∧
        mfderiv 𝓘(ℝ,E (n+2)) 𝓘(ℝ,BallV k) p y w = v
variable {h: W → ℝ} {e: X → W}
lemma SmoothSlice.inj (he: SmoothSlice (n:=n) h e): Injective e:=by
  obtain ⟨-,-,_,ρ,-,-,-,hinv⟩:=he
  exact hinv.injective
theorem SmoothSlice.ready (he: SmoothSlice (n:=n) h e)
    (hh: ContMDiff 𝓘(ℝ,E (n+2)) 𝓘(ℝ,ℝ) ∞ h)
    (hb: FiberedPart (d:=n) k (fun _ ↦ 0) (univ: Set X)): Ready n k h (range e):=by
  obtain ⟨p,hp,hp0⟩:=hb
  rw [contMDiffOn_univ] at hp
  obtain ⟨hs,he0,U,ρ,hU,hsub,hρ,hl⟩:=he
  have ht: ContMDiffOn 𝓘(ℝ,E (n+2)) 𝓘(ℝ,BallV k) ∞ (p ∘ ρ) U:=
    hp.comp_contMDiffOn hρ
  refine ⟨U,hU,hsub,p ∘ ρ,ht,?_⟩
  rintro _ ⟨x,rfl⟩
  have hxe:=hp0 x trivial rfl
  have heq: (p ∘ ρ) (e x) = p x:=congrArg p (hl x)
  refine ⟨heq.symm ▸ hxe.1,fun v hv ↦ ?_⟩
  rw [heq] at hv
  obtain ⟨u,-,hu⟩:=hxe.2 v hv
  have hde:=hs.contMDiffAt (x:=x) |>.mdifferentiableAt (by simp)
  refine ⟨mfderiv 𝓘(ℝ,E (n+1)) 𝓘(ℝ,E (n+2)) e x u,?_,?_⟩
  · have hd:=mfderiv_comp x (hh.contMDiffAt.mdifferentiableAt (by simp)) hde
    have hz: h ∘ e = fun _ ↦ (0: ℝ):=funext he0
    rw [hz,mfderiv_const] at hd
    rw [← ContinuousLinearMap.comp_apply,← hd]
    rfl
  · have hd:=mfderiv_comp x ((ht.contMDiffAt (hU.mem_nhds (hsub (mem_range_self x)))).mdifferentiableAt (by simp)) hde
    have hz: (p ∘ ρ) ∘ e = p:=funext fun z ↦ congrArg p (hl z)
    rw [hz] at hd
    rw [← ContinuousLinearMap.comp_apply,← hd]
    exact hu
theorem disjoint_refinement {ι: Type} [Finite ι] [NormalSpace W]
    {S U: ι → Set W} (hc: ∀ i,IsClosed (S i)) (ho: ∀ i,IsOpen (U i))
    (hs: ∀ i,S i ⊆ U i) (hd: univ.PairwiseDisjoint S):
    ∃ V: ι → Set W,(∀ i,IsOpen (V i)) ∧ (∀ i,S i ⊆ V i) ∧
      (∀ i,V i ⊆ U i) ∧ univ.PairwiseDisjoint V:=by
  have hn: univ.PairwiseDisjoint (fun i ↦ 𝓝ˢ (S i)):=
    fun i hi j hj hij ↦ disjoint_nhdsSet_nhdsSet (hc i) (hc j) (hd hi hj hij)
  obtain ⟨T,hT,hD⟩:=hn.exists_mem_filter Set.finite_univ
  choose P hop hsp hpt using fun i ↦ mem_nhdsSet_iff_exists.1 (hT i)
  exact ⟨fun i ↦ P i ∩ U i,fun i ↦ (hop i).inter (ho i),fun i ↦ subset_inter (hsp i) (hs i),
    fun _ ↦ inter_subset_right,hD.mono_on fun i _ ↦ inter_subset_left.trans (hpt i)⟩
omit [TopologicalSpace W] in
theorem disjoint_glue {ι: Type} {V: ι → Set W} (hd: univ.PairwiseDisjoint V)
    (p: ι → W → BallV k): ∃ g: W → BallV k,∀ i,EqOn g (p i) (V i):=by
  classical
  let g:=fun x ↦ if h: ∃ i,x ∈ V i then p h.choose x else 0
  refine ⟨g,fun i x hx ↦ ?_⟩
  have h: ∃ i,x ∈ V i:=⟨i,hx⟩
  have he: h.choose = i:=pairwiseDisjoint_iff.1 hd trivial trivial ⟨x,h.choose_spec,hx⟩
  simp only [g,dif_pos h,he]
section
variable [NormalSpace W]
lemma ready_union {ι: Type} [Finite ι] {S: ι → Set W}
    (hc: ∀ i,IsClosed (S i)) (hd: univ.PairwiseDisjoint S)
    (hr: ∀ i,Ready n k h (S i)): Ready n k h (⋃ i,S i):=by
  choose U ho hs p hp h0 using hr
  obtain ⟨V,hov,hsv,hvu,hD⟩:=disjoint_refinement hc ho hs hd
  obtain ⟨g,hg⟩:=disjoint_glue hD p
  have he: ∀ i,∀ x ∈ S i,g =ᶠ[𝓝 x] p i:=
    fun i _ hx ↦ Filter.eventually_of_mem ((hov i).mem_nhds (hsv i hx))
      (fun _ hy ↦ hg i hy)
  refine ⟨⋃ i,V i,isOpen_iUnion hov,iUnion_mono hsv,g,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩:=mem_iUnion.1 hx
    exact (((hp i).congr_mono (hg i) (hvu i)).contMDiffAt
      ((hov i).mem_nhds hi)).contMDiffWithinAt
  · intro x hx
    obtain ⟨i,hi⟩:=mem_iUnion.1 hx
    rw [(he i x hi).eq_of_nhds,(he i x hi).mfderiv_eq]
    exact h0 i x hi
end
lemma Ready.fibered {S A: Set W} (hr: Ready n k h S) (hc: IsClosed A)
    (he: ∀ y,h y = 0 → (y ∈ S ↔ y ∉ A)):
    ∃ U,IsOpen U ∧ (∀ y,h y = 0 → (y ∈ U ↔ y ∉ A)) ∧ FiberedPart (d:=n+1) k h U:=by
  obtain ⟨V,ho,hv,p,hp,h0⟩:=hr
  refine ⟨V ∩ Aᶜ,ho.inter hc.isOpen_compl,?_,p,hp.mono inter_subset_left,?_⟩
  · intro y hy
    exact ⟨fun h ↦ h.2,fun h ↦ ⟨hv ((he y hy).2 h),h⟩⟩
  · exact fun y hy h0y ↦ h0 y ((he y h0y).2 hy.2)
def rim {X W: Type} {r: ℕ} (e: Fin (r+1) → ℝ × X → W) (z: Fin (r+1) × X):=
  e z.1 (0,z.2)
def Sheets (n: ℕ) {W: Type} [TopologicalSpace W] [ChartedSpace (E (n+2)) W]
    (h: W → ℝ) (S: Set W) (X: Type) [TopologicalSpace X] [ChartedSpace (E (n+1)) X]
    (a: ℤ): Prop:=
  (a = 0 ∧ S = ∅) ∨
  (a ≠ 0 ∧ ∃ (r: ℕ) (e: Fin (r+1) → ℝ × X → W),
    Injective (rim e) ∧ range (rim e) = S ∧
    (∀ i,SmoothSlice (n:=n) h (fun x ↦ e i (0,x))) ∧
    (0 < a → ∀ i,PositiveCollar (d:=n+1) h (e i)) ∧
    ∃ (_: ChartedSpace (E (n+1)) X) (_: IsManifold 𝓘(ℝ,E (n+1)) ∞ X),
      PositiveAtlas (n+1) X ∧ ∀ i,PositiveCollar (d:=n+1) h (e i))
lemma Sheets.zero {S: Set W} (hs: Sheets n h S X 0): S = ∅:=
  hs.elim And.right fun h ↦ (h.1 rfl).elim
lemma Sheets.pos {S: Set W} {a: ℤ} (hs: Sheets n h S X a) (ha: 0 < a):
    ∃ (r: ℕ) (e: Fin (r+1) → ℝ × X → W),Injective (rim e) ∧ range (rim e) = S ∧
      ∀ i,PositiveCollar (d:=n+1) h (e i):=by
  obtain ⟨-,r,e,hi,he,-,hp,-⟩:=hs.resolve_left fun t ↦ ha.ne' t.1
  exact ⟨r,e,hi,he,hp ha⟩
lemma Sheets.ne_zero {S: Set W} {a: ℤ} (hs: Sheets n h S X a) (ha: a ≠ 0):
    ∃ (_: ChartedSpace (E (n+1)) X) (_: IsManifold 𝓘(ℝ,E (n+1)) ∞ X),
      PositiveAtlas (n+1) X ∧ ∃ (r: ℕ) (e: Fin (r+1) → ℝ × X → W),
      Injective (rim e) ∧ range (rim e) = S ∧ ∀ i,PositiveCollar (d:=n+1) h (e i):=by
  obtain ⟨-,r,e,hi,he,-,-,c,m,hx,hp⟩:=hs.resolve_left fun t ↦ ha t.1
  exact ⟨c,m,hx,r,e,hi,he,hp⟩
variable [T2Space W] [CompactSpace X]
omit [TopologicalSpace X] [TopologicalSpace W] [T2Space W] [CompactSpace X] in
lemma rim_union {r: ℕ} (f: Fin (r+1) → ℝ × X → W):
    range (rim f) = ⋃ i,range (fun x ↦ f i (0,x)):=by
  ext y
  simp only [mem_range,Prod.exists,rim,mem_iUnion]
lemma Sheets.closed {S: Set W} {a: ℤ} (hs: Sheets n h S X a): IsClosed S:=by
  rcases hs with ⟨-,rfl⟩ | ⟨-,r,f,-,rfl,he,-⟩
  · exact isClosed_empty
  · rw [rim_union]
    exact isClosed_iUnion_of_finite fun i ↦ (isCompact_range (he i).1.continuous).isClosed
lemma Sheets.ready [NormalSpace W] {S: Set W} {a: ℤ} (hs: Sheets n h S X a)
    (hh: ContMDiff 𝓘(ℝ,E (n+2)) 𝓘(ℝ,ℝ) ∞ h)
    (hb: FiberedPart (d:=n) k (fun _ ↦ 0) (univ: Set X)): Ready n k h S:=by
  rcases hs with ⟨-,rfl⟩ | ⟨-,r,f,hi,rfl,he,-⟩
  · exact ⟨∅,isOpen_empty,subset_rfl,0,fun _ hz ↦ hz.elim,fun _ hz ↦ hz.elim⟩
  rw [rim_union]
  refine ready_union (fun i ↦ (isCompact_range (he i).1.continuous).isClosed)
    (pairwiseDisjoint_iff.2 ?_) (fun i ↦ (he i).ready hh hb)
  rintro i _ j _ ⟨_,⟨x,rfl⟩,⟨y,hy⟩⟩
  exact congrArg Prod.fst (hi (a₁:=(i,x)) (a₂:=(j,y)) hy.symm)
end MGa
end
noncomputable section
namespace MGa
open OMA.S_mo_362233 Function Set
open scoped Manifold ContDiff Topology
structure ClosedM (n: ℕ) where
  X: Type
  [top: TopologicalSpace X]
  [t2: T2Space X]
  [cmp: CompactSpace X]
  [cnn: ConnectedSpace X]
  [cht: ChartedSpace (E (n+1)) X]
  [mfd: IsManifold 𝓘(ℝ,E (n+1)) ∞ X]
  pos: PositiveAtlas (n+1) X
  z: ZG n
  im: z ∈ Images n X
instance {n} (M: ClosedM n): TopologicalSpace M.X:=M.top
instance {n} (M: ClosedM n): T2Space M.X:=M.t2
instance {n} (M: ClosedM n): CompactSpace M.X:=M.cmp
instance {n} (M: ClosedM n): ConnectedSpace M.X:=M.cnn
instance {n} (M: ClosedM n): ChartedSpace (E (n+1)) M.X:=M.cht
instance {n} (M: ClosedM n): IsManifold 𝓘(ℝ,E (n+1)) ∞ M.X:=M.mfd
def ClosedM.fibered {n} (M: ClosedM n) (k: ℕ): Prop:=
  FiberedPart (d:=n) k (fun _ ↦ 0) (univ: Set M.X)
def Bounds {n} {ι: Type} (M: ι → ClosedM n) (a: ι → ℤ): Prop:=
  ∃ (W: Type) (_: TopologicalSpace W) (_: T2Space W) (_: CompactSpace W)
    (_: ChartedSpace (E (n+2)) W) (_: IsManifold 𝓘(ℝ,E (n+2)) ∞ W),
    PositiveAtlas (n+2) W ∧ ∃ h: W → ℝ,
    ContMDiff 𝓘(ℝ,E (n+2)) 𝓘(ℝ,ℝ) ∞ h ∧
    (∀ y,h y = 0 → Surjective (mfderiv 𝓘(ℝ,E (n+2)) 𝓘(ℝ,ℝ) h y)) ∧
    ∃ S: ι → Set W,univ.PairwiseDisjoint S ∧
      (∀ i,Sheets n h (S i) (M i).X (a i)) ∧ (∀ y,h y = 0 → ∃ i,y ∈ S i)
def Thom: Prop:=
  ∀ (n: ℕ) (ι: Type) [Fintype ι] (M: ι → ClosedM n) (a: ι → ℤ),
    (∃ w,bd w = ∑ i,a i • (M i).z) → Bounds M a
variable {n k: ℕ}
lemma closed_of_example {v: ZG n} (hv: v ∈ Examples n k):
    ∃ M: ClosedM n,M.z = v ∧ M.fibered k:=by
  obtain ⟨Z,t,s,c,d,a,f,hZ,hb,hv⟩:=hv
  exact ⟨{ X:=Z,pos:=hZ,z:=v,im:=hv },rfl,hb⟩
def prefixTwo {ι α: Type*} (x y: α) (s: ι → α): Option (Option ι) → α
  | none => x
  | some none => y
  | some (some i) => s i
lemma signed_fin {α: Type*} [AddCommGroup α] (v: List (ℤ × α)):
    signed v = ∑ i: Fin v.length,(v.get i).1 • (v.get i).2:=by
  unfold signed
  have e:=List.map_ofFn (f:=v.get) (g:=fun z ↦ z.1 • z.2)
  rw [List.ofFn_get] at e
  rw [e,List.sum_ofFn]
  rfl
theorem bounds_of_relation (t: Thom) (A B: ClosedM n) (h: Relation n k A.z B.z):
    ∃ (m: ℤ) (_: 0 < m) (p: ℤ) (b: ℕ) (F: Fin b → ClosedM n) (u: Fin b → ℤ),
      (∀ i,(F i).fibered k) ∧ Bounds (prefixTwo A B F) (prefixTwo m p u):=by
  obtain ⟨m,hm,p,v,hv,w,hw⟩:=h
  choose F hF hf using fun i ↦ closed_of_example (hv _ (List.get_mem v i))
  refine ⟨m,by exact_mod_cast hm,-p,v.length,F,fun i ↦ -(v.get i).1,hf,?_⟩
  apply t
  refine ⟨w,?_⟩
  rw [hw,signed_fin,Fintype.sum_option,Fintype.sum_option]
  simp only [prefixTwo,hF,neg_smul,Finset.sum_neg_distrib,natCast_zsmul]
  abel
theorem lastPieces {ι W: Type} {S: Option (Option ι) → Set W} {h: W → ℝ}
    (hd: univ.PairwiseDisjoint S) (ha: ∀ y,h y = 0 → ∃ i,y ∈ S i):
    ∀ y,h y = 0 → (y ∈ ⋃ i,S (some (some i)) ↔ y ∉ S none ∪ S (some none)):=by
  intro y hy
  constructor
  · intro h0 h1
    obtain ⟨i,hi⟩:=mem_iUnion.1 h0
    rcases h1 with h2|h2
    · have e:=pairwiseDisjoint_iff.1 hd (mem_univ _) (mem_univ _) ⟨y,hi,h2⟩
      cases e
    · have e:=pairwiseDisjoint_iff.1 hd (mem_univ _) (mem_univ _) ⟨y,hi,h2⟩
      cases e
  · intro h0
    obtain ⟨_|(_|i),hi⟩:=ha y hy
    · exact (h0 (Or.inl hi)).elim
    · exact (h0 (Or.inr hi)).elim
    · exact mem_iUnion.2 ⟨i,hi⟩
theorem lastReady {ι W: Type} [Finite ι] [TopologicalSpace W] [T2Space W] [CompactSpace W]
    [ChartedSpace (E (n+2)) W] {h: W → ℝ} {S: Option (Option ι) → Set W}
    (A B: ClosedM n) (F: ι → ClosedM n) (m p: ℤ) (u: ι → ℤ)
    (hf: ∀ i,(F i).fibered k) (hh: ContMDiff 𝓘(ℝ,E (n+2)) 𝓘(ℝ,ℝ) ∞ h)
    (hd: univ.PairwiseDisjoint S)
    (hs: ∀ i,Sheets n h (S i) (prefixTwo A B F i).X (prefixTwo m p u i))
    (ha: ∀ y,h y = 0 → ∃ i,y ∈ S i):
    ∃ U,IsOpen U ∧ (∀ y,h y = 0 → (y ∈ U ↔ y ∉ S none ∪ S (some none))) ∧
      FiberedPart (d:=n+1) k h U:=by
  have hS: ∀ i,Sheets n h (S (some (some i))) (F i).X (u i):=
    fun i ↦ hs (some (some i))
  have hD: univ.PairwiseDisjoint (fun i ↦ S (some (some i))):=by
    intro i _ j _ hij
    exact hd trivial trivial (by simpa)
  have hR:=ready_union (fun i ↦ (hS i).closed) hD (fun i ↦ (hS i).ready hh (hf i))
  exact hR.fibered ((hs none).closed.union (hs (some none)).closed) (lastPieces hd ha)
theorem of_thom (t: Thom): OMA.R_mo_362233_R1_H2_R1.H2:=by
  intro n k _ d D₀ G₀ I J P X Y tX tY sX sY cX cY dX dY aX aY mX mY hx hy h
  obtain ⟨x,hzx⟩:=image_nonempty hx
  obtain ⟨y,hzy⟩:=image_nonempty hy
  let A: ClosedM n:={ X:=X,pos:=hx,z:=x,im:=hzx }
  let B: ClosedM n:={ X:=Y,pos:=hy,z:=y,im:=hzy }
  have hr: Relation n k A.z B.z:=(detects_iff_relation hx hy hzx hzy).1 h
  obtain ⟨m,hm,p,b,F,u,hf,W,tW,sW,cW,aW,mW,hW,g,hg,hg0,S,hd,hs,ha⟩:=
    bounds_of_relation t A B hr
  have hA: Sheets n g (S none) X m:=hs none
  have hB: Sheets n g (S (some none)) Y p:=hs (some none)
  obtain ⟨r,e,hi,he,hc⟩:=hA.pos hm
  obtain ⟨U,hU,hu,hb⟩:=lastReady A B F m p u hf hg hd hs ha
  by_cases hp: p = 0
  · left
    subst p
    refine ⟨W,tW,sW,cW,aW,mW,hW,g,hg,hg0,r,e,hc,hi,U,hU,?_,hb⟩
    intro z hz
    rw [hu z hz,hB.zero,union_empty,← he]
    simp only [mem_range,Prod.exists,rim]
  · right
    obtain ⟨aY',mY',hpY,s,f,hj,he',hc'⟩:=hB.ne_zero hp
    have hAB: Disjoint (S none) (S (some none)):=hd trivial trivial (by simp)
    rw [← he,← he'] at hAB
    have hin: Injective (Sum.elim (rim e) (rim f)):=hi.sumElim hj
      fun i j h ↦ disjoint_left.1 hAB (mem_range_self i) ⟨j,h.symm⟩
    refine ⟨aY',mY',hpY,W,tW,sW,cW,aW,mW,hW,g,hg,hg0,r,s,e,f,hc,hc',hin,U,hU,?_,hb⟩
    intro z hz
    change z ∈ U ↔ z ∉ range (Sum.elim (rim e) (rim f))
    rw [Sum.elim_range,he,he',hu z hz]
end MGa
end
noncomputable section
namespace MGa
open OMA.S_mo_362233 Function Set Filter
open scoped Manifold ContDiff Topology
variable {X Y: Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A B C: Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
def Up (f: A → A) (x: A): Prop:=
  ContDiffAt ℝ ∞ f x ∧ 0 < (fderiv ℝ f x).det
variable {x: A} {f g: A → A}
lemma Up.congr (h: Up f x) (e: g =ᶠ[𝓝 x] f): Up g x:=
  ⟨h.1.congr_of_eventuallyEq e,by rw [e.fderiv_eq]; exact h.2⟩
lemma Up.id (x: A): Up (fun a ↦ a) x:=by
  refine ⟨contDiffAt_id,?_⟩
  change 0 < LinearMap.det (fderiv ℝ _root_.id x).toLinearMap
  rw [fderiv_id]
  change 0 < LinearMap.det (LinearMap.id: A →ₗ[ℝ] A)
  simp
lemma Up.diff (h: Up f x): DifferentiableAt ℝ f x:=h.1.differentiableAt (by simp)
lemma Up.comp (h: Up g (f x)) (hf: Up f x): Up (g ∘ f) x:=by
  refine ⟨h.1.comp x hf.1,?_⟩
  rw [fderiv_comp _ h.diff hf.diff]
  change 0 < LinearMap.det ((fderiv ℝ g (f x)).toLinearMap.comp (fderiv ℝ f x).toLinearMap)
  rw [LinearMap.det_comp]
  exact mul_pos h.2 hf.2
lemma Up.trans (h: Up f x) {y: A} (hg: Up g y) (e: f x = y): Up (g ∘ f) x:=
  (e.symm ▸ hg: Up g (f x)).comp h
lemma Up.prod [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    {k: B → B} {y: B} (h: Up f x) (hk: Up k y):
    Up (Prod.map f k) (x,y):=by
  refine ⟨h.1.prodMap hk.1,?_⟩
  have d:=HasFDerivAt.prodMap (x,y) h.diff.hasFDerivAt hk.diff.hasFDerivAt
  rw [d.fderiv]
  change 0 < LinearMap.det ((fderiv ℝ f x).toLinearMap.prodMap (fderiv ℝ k y).toLinearMap)
  rw [LinearMap.det_prodMap]
  exact mul_pos h.2 hk.2
lemma Up.model (h: Up f x) (L: A ≃L[ℝ] B):
    Up (L ∘ f ∘ L.symm) (L x):=by
  have hf: Up f (L.symm (L x)):=by simpa using h
  refine ⟨L.contDiff.contDiffAt.comp _ (hf.1.comp _ L.symm.contDiff.contDiffAt),?_⟩
  rw [(L.hasFDerivAt.comp _ (hf.diff.hasFDerivAt.comp (L x) L.symm.hasFDerivAt)).fderiv]
  let P:=(fderiv ℝ f (L.symm (L x))).toLinearMap
  change 0 < LinearMap.det (L.toLinearEquiv.toLinearMap.comp
    (P.comp L.toLinearEquiv.symm.toLinearMap))
  rw [LinearMap.det_conj]
  exact hf.2
def Shift (a b: OpenPartialHomeomorph X A) (p: X): Prop:=
  Up (b ∘ a.symm) (a p)
variable {a b c: OpenPartialHomeomorph X A} {p: X}
lemma Shift.refl (ha: p ∈ a.source): Shift a a p:=
  (Up.id _).congr (a.eventually_right_inverse (a.map_source ha))
lemma Shift.trans (ha: p ∈ a.source) (hb: p ∈ b.source)
    (h: Shift a b p) (h': Shift b c p): Shift a c p:=by
  have e:=(show Up _ _ from h).trans h' (by simp [a.left_inv ha])
  refine e.congr ?_
  have h1:=a.continuousAt_symm (a.map_source ha)
  rw [ContinuousAt,a.left_inv ha] at h1
  filter_upwards [h1.eventually (b.eventually_left_inverse hb)] with u hu
  simp [hu]
lemma Shift.prod [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    {u v: OpenPartialHomeomorph Y B} {q: Y} (h: Shift a b p) (h': Shift u v q):
    Shift (a.prod u) (b.prod v) (p,q):=Up.prod h h'
lemma Shift.model (h: Shift a b p) (L: A ≃L[ℝ] B):
    Shift (a.transHomeomorph L.toHomeomorph) (b.transHomeomorph L.toHomeomorph) p:=
  Up.model h L
structure AtlasF (X A: Type) [TopologicalSpace X] [NormedAddCommGroup A] [NormedSpace ℝ A] where
  e: X → OpenPartialHomeomorph X A
  mem: ∀ p,p ∈ (e p).source
  shift: ∀ i j p,p ∈ (e i).source → p ∈ (e j).source → Shift (e i) (e j) p
namespace AtlasF
variable (P: AtlasF X A)
abbrev chart: ChartedSpace A X:=⟨range P.e,P.e,P.mem,fun _ ↦ mem_range_self _⟩
theorem mfd: letI:=P.chart; IsManifold 𝓘(ℝ,A) ∞ X:=by
  let:=P.chart
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ x hx
  have hx₁: x ∈ (P.e i).target:=hx.1.1
  have hx₂: (P.e i).symm x ∈ (P.e j).source:=hx.1.2
  have h:=(P.shift i j _ ((P.e i).map_target hx₁) hx₂).1
  rw [(P.e i).right_inv hx₁] at h
  exact h.contDiffWithinAt
lemma pos {d: ℕ} (P: AtlasF X (E d)): letI:=P.chart; PositiveAtlas d X:=by
  let:=P.chart
  exact fun a b x hx hy ↦ (P.shift a b x hx hy).2
def ofPos {d: ℕ} [ChartedSpace (E d) X] [IsManifold 𝓘(ℝ,E d) ∞ X]
    (hp: PositiveAtlas d X): AtlasF X (E d) where
  e:=chartAt (E d)
  mem:=mem_chart_source (E d)
  shift i j p hi hj:=by
    refine ⟨?_,hp i j p hi hj⟩
    have h:=(contMDiffOn_chart (I:=𝓘(ℝ,E d)) (n:=∞) (x:=j)).contMDiffAt
      ((chartAt (E d) j).open_source.mem_nhds hj)
    have h':=(contMDiffOn_chart_symm (I:=𝓘(ℝ,E d)) (n:=∞) (x:=i)).contMDiffAt
      ((chartAt (E d) i).open_target.mem_nhds ((chartAt (E d) i).map_source hi))
    exact contMDiffAt_iff_contDiffAt.mp
      (h.comp_of_eq h' ((chartAt (E d) i).left_inv hi))
def model (L: A ≃L[ℝ] B): AtlasF X B where
  e x:=(P.e x).transHomeomorph L.toHomeomorph
  mem:=P.mem
  shift i j p hi hj:=(P.shift i j p hi hj).model L
def prod [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] (Q: AtlasF Y B):
    AtlasF (X × Y) (A × B) where
  e p:=(P.e p.1).prod (Q.e p.2)
  mem p:=⟨P.mem p.1,Q.mem p.2⟩
  shift i j p hi hj:=
    (P.shift i.1 j.1 p.1 hi.1 hj.1).prod (Q.shift i.2 j.2 p.2 hi.2 hj.2)
def flat (A: Type) [NormedAddCommGroup A] [NormedSpace ℝ A]: AtlasF A A where
  e _:=OpenPartialHomeomorph.refl _
  mem _:=trivial
  shift _ _ p _ _:=Up.id p
def Mate (a: OpenPartialHomeomorph X A) (p: X): Prop:=
  Shift a (P.e p) p ∧ Shift (P.e p) a p
lemma mate_e (i: X) (h: p ∈ (P.e i).source): P.Mate (P.e i) p:=
  ⟨P.shift _ _ _ h (P.mem p),P.shift _ _ _ (P.mem p) h⟩
variable {P}
lemma Mate.shift (h: P.Mate a p) (h': P.Mate b p) (ha: p ∈ a.source):
    Shift a b p:=Shift.trans ha (P.mem p) h.1 h'.2
lemma Mate.prod [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    {Q: AtlasF Y B} {b: OpenPartialHomeomorph Y B} {q: Y}
    (h: P.Mate a p) (h': Q.Mate b q): (P.prod Q).Mate (a.prod b) (p,q):=
  ⟨h.1.prod h'.1,h.2.prod h'.2⟩
lemma Mate.model (h: P.Mate a p) (L: A ≃L[ℝ] B):
    (P.model L).Mate (a.transHomeomorph L.toHomeomorph) p:=
  ⟨h.1.model L,h.2.model L⟩
variable (P)
def Smooth (f: X → B) (x: X): Prop:=ContDiffAt ℝ ∞ (f ∘ (P.e x).symm) (P.e x x)
lemma smooth_iff (f: X → B) (x: X):
    let:=P.chart
    P.Smooth f x ↔ ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ f x:=by
  let:=P.chart
  let:=P.mfd
  constructor
  · intro h
    have h':=contMDiffAt_iff_contDiffAt.mpr h
    have k:=(contMDiffOn_chart (I:=𝓘(ℝ,A)) (n:=∞) (x:=x)).contMDiffAt
      ((P.e x).open_source.mem_nhds (P.mem x))
    exact (h'.comp x k).congr_of_eventuallyEq
      (((P.e x).eventually_left_inverse (P.mem x)).mono fun y hy ↦ (congrArg f hy).symm)
  · intro h
    have k:=(contMDiffOn_chart_symm (I:=𝓘(ℝ,A)) (n:=∞) (x:=x)).contMDiffAt
      ((P.e x).open_target.mem_nhds ((P.e x).map_source (P.mem x)))
    exact contMDiffAt_iff_contDiffAt.mp (h.comp_of_eq k ((P.e x).left_inv (P.mem x)))
end AtlasF
lemma shear_det (u: A →ₗ[ℝ] B):
    LinearMap.det ((LinearEquiv.refl ℝ A).skewProd
      (LinearEquiv.refl ℝ B) u).toLinearMap = 1:=by
  let S:=(LinearEquiv.refl ℝ A).skewProd (LinearEquiv.refl ℝ B) u
  let R:=(LinearEquiv.refl ℝ A).prodCongr
    (LinearEquiv.smulOfUnit (M:=B) (Units.mk0 (2:ℝ) (by norm_num)))
  have e: R.toLinearMap.comp S.toLinearMap =
      (S.toLinearMap.comp S.toLinearMap).comp R.toLinearMap:=by
    apply LinearMap.ext
    rintro ⟨x,y⟩
    change (x,(2:ℝ) • (y + u x)) = (x,(2:ℝ) • y + u x + u x)
    simp [two_smul]
    abel
  have h:=congrArg LinearMap.det e
  rw [LinearMap.det_comp,LinearMap.det_comp,LinearMap.det_comp,mul_comm] at h
  exact (mul_right_cancel₀ S.isUnit_det'.ne_zero
    ((mul_right_cancel₀ R.isUnit_det'.ne_zero h).symm.trans (one_mul _).symm)).trans rfl
variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
lemma block_det (L: A × B →L[ℝ] A × B) (h: ∀ x,(L x).1 = x.1):
    L.det = ((ContinuousLinearMap.snd ℝ A B).comp
      (L.comp (ContinuousLinearMap.inr ℝ A B))).det:=by
  let u:=(LinearMap.snd ℝ A B).comp (L.toLinearMap.comp (LinearMap.inl ℝ A B))
  let v:=(LinearMap.snd ℝ A B).comp (L.toLinearMap.comp (LinearMap.inr ℝ A B))
  let S:=(LinearEquiv.refl ℝ A).skewProd (LinearEquiv.refl ℝ B) u
  have e: L.toLinearMap = S.toLinearMap.comp ((LinearMap.id: A →ₗ[ℝ] A).prodMap v):=by
    apply LinearMap.ext
    rintro ⟨x,y⟩
    apply Prod.ext
    · exact h (x,y)
    · change (L (x,y)).2 = (L (0,y)).2 + (L (x,0)).2
      rw [← Prod.snd_add,← map_add]
      simp
  change LinearMap.det L.toLinearMap = LinearMap.det v
  rw [e,LinearMap.det_comp,shear_det,LinearMap.det_prodMap,LinearMap.det_id,one_mul,one_mul]
lemma slice_up {F: A × B → A × B} {p: A × B}
    (hf: ContDiffAt ℝ ∞ F p) (he: ∀ᶠ x in 𝓝 p,(F x).1 = x.1):
    Up F p ↔ Up (fun b ↦ (F (p.1,b)).2) p.2:=by
  have d:=(hf.differentiableAt (by simp)).hasFDerivAt
  have he': (fun x ↦ (F x).1) =ᶠ[𝓝 p] Prod.fst:=he
  have h:=(d.fst.congr_of_eventuallyEq he'.symm).unique hasFDerivAt_fst
  have d':=hasFDerivAt_prodMk_right (𝕜:=ℝ) p.1 p.2
  have r:=(HasFDerivAt.comp p.2 (g:=F) (f:=fun b ↦ (p.1,b)) d d').snd
  have h': ContDiffAt ℝ ∞ (fun b ↦ (F (p.1,b)).2) p.2:=
    (hf.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)).snd
  have e: ∀ x,(fderiv ℝ F p x).1 = x.1:=fun x ↦ DFunLike.congr_fun h x
  simp only [Up,hf,h',true_and,block_det _ e]
  erw [r.fderiv]
end MGa
end
noncomputable section
namespace MGa
open OMA.S_mo_362233 Function Set Filter
open scoped Manifold ContDiff Topology
variable {X Y: Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A B C: Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
lemma back_mono {a: OpenPartialHomeomorph X Y} {x: X} (h: x ∈ a.source)
    {s: Set X} (hs: s ∈ 𝓝 x): ∀ᶠ y in 𝓝 (a x),a.symm y ∈ s:=by
  apply (a.continuousAt_symm (a.map_source h)).eventually
  rwa [a.left_inv h]
lemma back_tendsto {a: OpenPartialHomeomorph X Y} {x: X} (h: x ∈ a.source):
    Tendsto a.symm (𝓝 (a x)) (𝓝 x):=by
  simpa [ContinuousAt,a.left_inv h] using a.continuousAt_symm (a.map_source h)
abbrev Level (U: Set X) (F: X → A):={x: X // x ∈ U ∧ F x = 0}
structure Adapted (P: AtlasF X (A × B)) (U: Set X) (F: X → A) (p: Level U F)
    extends OpenPartialHomeomorph X (A × B) where
  mem: p.val ∈ source
  loc: source ⊆ U
  eq: ∀ x ∈ source,(toFun x).1 = F x
  mate: ∀ x ∈ source,P.Mate toOpenPartialHomeomorph x
variable {U: Set X} {F: X → A} {P: AtlasF X (A × B)} {p q: Level U F}
namespace Adapted
variable (a: Adapted P U F p)
lemma at_zero {x: Level U F} (hx: x.val ∈ a.source): (a.toFun x).1 = 0:=
  (a.eq _ hx).trans x.property.2
lemma inv_mem {y: B} (hy: ((0:A),y) ∈ a.target):
    a.invFun (0,y) ∈ U ∧ F (a.invFun (0,y)) = 0:=
  ⟨a.loc (a.map_target hy),(a.eq _ (a.map_target hy)).symm.trans
    (congrArg Prod.fst (a.right_inv hy))⟩
open Classical in
def inv (y: B): Level U F:=
  if hy: ((0:A),y) ∈ a.target then ⟨_,a.inv_mem hy⟩ else p
lemma val_inv {y: B} (hy: ((0:A),y) ∈ a.target):
    (a.inv y).val = a.invFun (0,y):=by simp [inv,hy]
def slice: OpenPartialHomeomorph (Level U F) B where
  source:=Subtype.val ⁻¹' a.source
  target:=(fun y: B ↦ ((0:A),y)) ⁻¹' a.target
  toFun x:=(a.toFun x).2
  invFun:=a.inv
  map_source' x hx:=by
    change (0,(a.toFun x).2) ∈ a.target
    rw [show (0,(a.toFun x).2) = a.toFun x from Prod.ext (a.at_zero (x:=x) hx).symm rfl]
    exact a.map_source hx
  map_target' y hy:=by
    change (a.inv y).val ∈ a.source
    rw [a.val_inv hy]
    exact a.map_target hy
  left_inv' x hx:=by
    have e: (0,(a.toFun x).2) = a.toFun x:=Prod.ext (a.at_zero (x:=x) hx).symm rfl
    apply Subtype.ext
    rw [a.val_inv (e.symm ▸ a.map_source hx: (0,(a.toFun x).2) ∈ a.target),e]
    exact a.left_inv hx
  right_inv' y hy:=by
    change (a.toFun (a.inv y).val).2 = y
    rw [a.val_inv hy]
    exact congrArg Prod.snd (a.right_inv hy)
  open_source:=a.open_source.preimage continuous_subtype_val
  open_target:=a.open_target.preimage (continuous_const.prodMk continuous_id)
  continuousOn_toFun:=(a.continuousOn.comp continuous_subtype_val.continuousOn (fun _ h ↦ h)).snd
  continuousOn_invFun:=by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    apply (a.continuousOn_symm.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ h ↦ h)).congr
    exact fun _ hy ↦ a.val_inv hy
lemma slice_mem: p ∈ a.slice.source:=a.mem
lemma pair {x: Level U F} (hx: x ∈ a.slice.source):
    a.toFun x = (0,a.slice x):=Prod.ext (a.at_zero (x:=x) hx) rfl
lemma val_symm {y: B} (hy: y ∈ a.slice.target):
    (a.slice.symm y).val = a.invFun (0,y):=a.val_inv hy
variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
lemma shift (b: Adapted P U F q) {x: Level U F}
    (hx: x ∈ a.slice.source) (hx': x ∈ b.slice.source): Shift a.slice b.slice x:=by
  let e:=a.toOpenPartialHomeomorph
  let f:=b.toOpenPartialHomeomorph
  have h: Up (f ∘ e.symm) (e x):=(a.mate _ hx).shift (b.mate _ hx') hx
  have r: ∀ᶠ z in 𝓝 (e x),(f (e.symm z)).1 = z.1:=by
    filter_upwards [e.open_target.mem_nhds (e.map_source hx),
      back_mono (a:=e) (x:=x.val) hx (f.open_source.mem_nhds hx')] with z hz hz'
    exact ((b.eq _ hz').trans (a.eq _ (e.map_target hz)).symm).trans
      (congrArg Prod.fst (e.right_inv hz))
  have k:=(slice_up h.1 r).mp h
  rw [show e x = (0,a.slice x) from a.pair hx] at k
  apply k.congr
  filter_upwards [a.slice.open_target.mem_nhds (a.slice.map_source hx)] with y hy
  exact congrArg (fun u ↦ (f u).2) (a.val_symm hy)
end Adapted
variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
abbrev Slices (P: AtlasF X (A × B)) (U: Set X) (F: X → A):=
  ∀ p: Level U F,Adapted P U F p
def Slices.atlas (a: Slices P U F): AtlasF (Level U F) B where
  e p:=(a p).slice
  mem p:=(a p).slice_mem
  shift i j _:=(a i).shift (a j)
lemma AtlasF.Smooth.congr {P: AtlasF X A} {x: X} {f g: X → B} (h: P.Smooth f x)
    (e: g =ᶠ[𝓝 x] f): P.Smooth g x:=
  ContDiffAt.congr_of_eventuallyEq h ((back_tendsto (P.mem x)).eventually e)
lemma AtlasF.Smooth.slice (a: Slices P U F) {f: X → C}
    (h: P.Smooth f p.val): a.atlas.Smooth (f ∘ Subtype.val) p:=by
  let e:=(a p).toOpenPartialHomeomorph
  have m:=(a p).mem
  have k:=((a p).mate _ m).1.1
  have v: ContDiffAt ℝ ∞ (f ∘ (P.e p.val).symm) ((P.e p.val ∘ e.symm) (e p)):=by
    rw [comp_apply,e.left_inv m]
    exact h
  have w: ContDiffAt ℝ ∞ (f ∘ e.symm) (e p):=by
    apply (v.comp _ k).congr_of_eventuallyEq
    filter_upwards [(back_tendsto (a:=e) (x:=p.val) m).eventually
      ((P.e p.val).eventually_left_inverse (P.mem p.val))] with y hy
    exact (congrArg f hy).symm
  rw [show e p = (0,(a p).slice p) from (a p).pair (a p).slice_mem] at w
  apply (w.comp _ (contDiffAt_const.prodMk contDiffAt_id)).congr_of_eventuallyEq
  filter_upwards [(a p).slice.open_target.mem_nhds
    ((a p).slice.map_source (a p).slice_mem)] with y hy
  exact congrArg f ((a p).val_symm hy)
def LocalUp (P: AtlasF X A) (Q: AtlasF Y A) (f: X → Y) (x: X): Prop:=
  ContinuousAt f x ∧ Up (Q.e (f x) ∘ f ∘ (P.e x).symm) (P.e x x)
lemma LocalUp.comp {Z: Type} [TopologicalSpace Z] {P: AtlasF X A} {Q: AtlasF Y A}
    {R: AtlasF Z A} {f: X → Y} {g: Y → Z} {x: X}
    (h: LocalUp P Q f x) (k: LocalUp Q R g (f x)): LocalUp P R (g ∘ f) x:=by
  have e: (Q.e (f x) ∘ f ∘ (P.e x).symm) (P.e x x) = Q.e (f x) (f x):=by
    simp [(P.e x).left_inv (P.mem x)]
  refine ⟨k.1.comp h.1,(h.2.trans k.2 e).congr ?_⟩
  filter_upwards [(h.1.tendsto.comp (back_tendsto (P.mem x))).eventually
    ((Q.e (f x)).eventually_left_inverse (Q.mem _))] with z hz
  exact (congrArg (R.e (g (f x)) ∘ g) hz).symm
lemma LocalUp.slice {Q: AtlasF Y B} {y: Y} (a: Slices P U F)
    {f: A × Y → X} {g: Y → Level U F}
    (h: LocalUp ((AtlasF.flat A).prod Q) P f (0,y))
    (he: (fun z ↦ F (f z)) =ᶠ[𝓝 (0,y)] Prod.fst)
    (hg: (fun v ↦ (g v).val) =ᶠ[𝓝 y] fun v ↦ f (0,v)):
    LocalUp Q a.atlas g y:=by
  let x:=g y
  let d:=(a x).toOpenPartialHomeomorph
  have hd: f (0,y) ∈ d.source:=hg.eq_of_nhds ▸ (a x).mem
  have tv: Tendsto (fun z: A × B ↦ (z.1,(Q.e y).symm z.2))
      (𝓝 (0,Q.e y y)) (𝓝 (0,y)):=
    continuousAt_fst.tendsto.prodMk_nhds ((back_tendsto (Q.mem y)).comp continuousAt_snd.tendsto)
  have k:=((a x).mate _ hd).2
  have hi: Up (fun z: A × B ↦ d (f (z.1,(Q.e y).symm z.2))) (0,Q.e y y):=by
    refine (h.2.trans k ?_).congr ?_
    · change P.e _ (f (0,(Q.e y).symm (Q.e y y))) = _
      rw [(Q.e y).left_inv (Q.mem y)]
    · filter_upwards [(h.1.tendsto.comp tv).eventually
        ((P.e (f (0,y))).eventually_left_inverse (P.mem _))] with u hu
      exact (congrArg d hu).symm
  have v: ∀ᶠ z: A × B in 𝓝 (0,Q.e y y),(d (f (z.1,(Q.e y).symm z.2))).1 = z.1:=by
    filter_upwards [tv.eventually he,
      (h.1.tendsto.comp tv).eventually (d.open_source.eventually_mem hd)] with z hz h'
    exact ((a x).eq _ h').trans hz
  refine ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.mpr ?_,
    ((slice_up hi.1 v).mp hi).congr ?_⟩
  · exact (h.1.comp (continuousAt_const.prodMk continuousAt_id)).congr hg.symm
  · filter_upwards [(back_tendsto (Q.mem y)).eventually hg] with z hz
    exact congrArg (fun u ↦ (d u).2) hz
lemma LocalUp.model {P: AtlasF X A} {Q: AtlasF Y A} {f: X → Y} {x: X}
    (h: LocalUp P Q f x) (L: A ≃L[ℝ] B):
    LocalUp (P.model L) (Q.model L) f x:=
  ⟨h.1,h.2.model L⟩
lemma LocalUp.prod {Z W: Type} [TopologicalSpace Z] [TopologicalSpace W]
    {P: AtlasF X A} {Q: AtlasF Y A} {R: AtlasF Z B} {S: AtlasF W B}
    {f: X → Y} {g: Z → W} {x: X} {z: Z}
    (h: LocalUp P Q f x) (h': LocalUp R S g z):
    LocalUp (P.prod R) (Q.prod S) (Prod.map f g) (x,z):=
  ⟨(h.1.comp continuousAt_fst).prodMk (h'.1.comp continuousAt_snd),h.2.prod h'.2⟩
lemma LocalUp.refl (P: AtlasF X A) (x: X): LocalUp P P id x:=
  ⟨continuousAt_id,Shift.refl (P.mem x)⟩
end MGa
end
noncomputable section
namespace MGa
open OMA.S_mo_362233 Function Set Filter
open scoped Manifold ContDiff Topology
variable {X Y: Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A B: Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
lemma neg_det (h: 0 < Module.finrank ℝ A):
    ∃ R: A ≃L[ℝ] A,LinearMap.det R.toLinearEquiv.toLinearMap = -1:=by
  let C:=E (Module.finrank ℝ A - 1)
  let e: (ℝ × C) ≃L[ℝ] A:=ContinuousLinearEquiv.ofFinrankEq (by
    simp [Module.finrank_prod,C,E]
    omega)
  let r:=(ContinuousLinearEquiv.neg ℝ (M:=ℝ)).prodCongr (ContinuousLinearEquiv.refl ℝ C)
  refine ⟨e.symm.trans (r.trans e),?_⟩
  change LinearMap.det (e.toLinearEquiv.toLinearMap.comp
    (r.toLinearEquiv.toLinearMap.comp e.toLinearEquiv.symm.toLinearMap)) = _
  rw [LinearMap.det_conj]
  rw [show r.toLinearEquiv.toLinearMap = ((-1:ℝ) • (LinearMap.id: ℝ →ₗ[ℝ] ℝ)).prodMap
    (LinearMap.id: C →ₗ[ℝ] C) by ext <;> simp [r]]
  simp [LinearMap.det_prodMap,LinearMap.det_smul]
lemma extend_surj (L: A × B →L[ℝ] A) (h: Surjective L) (hb: 0 < Module.finrank ℝ B):
    ∃ v: A × B →L[ℝ] B,0 < (L.prod v).det:=by
  obtain ⟨u,hu⟩:=L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h)
  let f:=ContinuousLinearEquiv.equivOfRightInverse L u (fun y ↦ DFunLike.congr_fun hu y)
  let g: (LinearMap.ker L.toLinearMap) ≃L[ℝ] B:=
    ContinuousLinearEquiv.ofFinrankEq (by
      have t:=f.toLinearEquiv.finrank_eq
      rw [Module.finrank_prod,Module.finrank_prod] at t
      exact (Nat.add_left_cancel t).symm)
  let e:=f.trans ((ContinuousLinearEquiv.refl ℝ A).prodCongr g)
  let v:=(ContinuousLinearMap.snd ℝ A B).comp (e: A × B →L[ℝ] A × B)
  have he: (L.prod v).toLinearMap = e.toLinearEquiv.toLinearMap:=rfl
  rcases lt_or_gt_of_ne e.toLinearEquiv.isUnit_det'.ne_zero with hn | hp
  · obtain ⟨R,hR⟩:=neg_det hb
    refine ⟨(R: B →L[ℝ] B).comp v,?_⟩
    change 0 < LinearMap.det (((LinearMap.id: A →ₗ[ℝ] A).prodMap
      R.toLinearEquiv.toLinearMap).comp e.toLinearEquiv.toLinearMap)
    rw [LinearMap.det_comp,LinearMap.det_prodMap,hR,LinearMap.det_id]
    simpa using hn
  · exact ⟨v,hp⟩
lemma Up.hasDeriv {f: A → A} {x: A} (h: Up f x):
    ∃ L: A ≃L[ℝ] A,HasFDerivAt f (L: A →L[ℝ] A) x:=by
  refine ⟨(fderiv ℝ f x).toContinuousLinearEquivOfDetNeZero h.2.ne',?_⟩
  rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
  exact h.diff.hasFDerivAt
lemma Up.oph {f: A → A} {x: A} (h: Up f x):
    ∃ d: OpenPartialHomeomorph A A,x ∈ d.source ∧ ⇑d = f:=by
  let:=FiniteDimensional.complete ℝ A
  obtain ⟨L,hL⟩:=h.hasDeriv
  exact ⟨h.1.toOpenPartialHomeomorph f hL (by simp),
    h.1.mem_toOpenPartialHomeomorph_source hL (by simp),rfl⟩
lemma Up.inverse {f: OpenPartialHomeomorph A A} {x: A}
    (hx: x ∈ f.source) (h: Up f x): Up f.symm (f x):=by
  let:=FiniteDimensional.complete ℝ A
  obtain ⟨L,hL⟩:=h.hasDeriv
  have ht:=f.map_source hx
  have hs: ContDiffAt ℝ ∞ f.symm (f x):=
    f.contDiffAt_symm (f₀':=L) ht (by rwa [f.left_inv hx]) (by rw [f.left_inv hx]; exact h.1)
  refine ⟨hs,?_⟩
  have e:=(show (f.symm ∘ f) =ᶠ[𝓝 x] _root_.id from f.eventually_left_inverse hx).fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp x (hs.differentiableAt (by simp)) h.diff,fderiv_id] at e
  have k: LinearMap.det ((fderiv ℝ f.symm (f x)).toLinearMap.comp
      (fderiv ℝ f x).toLinearMap) = 1:=by
    change LinearMap.det ((fderiv ℝ f.symm (f x)).comp (fderiv ℝ f x)).toLinearMap = 1
    rw [e]
    exact LinearMap.det_id
  rw [LinearMap.det_comp] at k
  exact pos_of_mul_pos_left (k.symm ▸ zero_lt_one) h.2.le
lemma Up.eventually_det {f: A → A} {x: A} (h: Up f x):
    ∀ᶠ y in 𝓝 x,0 < (fderiv ℝ f y).det:=
  (ContinuousLinearMap.continuous_det.continuousAt.comp
    (h.1.continuousAt_fderiv (by simp))).eventually (lt_mem_nhds h.2)
lemma AtlasF.Smooth.inChart {P: AtlasF X A} {f: X → B} {x i: X}
    (h: P.Smooth f x) (hx: x ∈ (P.e i).source):
    ContDiffAt ℝ ∞ (f ∘ (P.e i).symm) (P.e i x):=by
  have t:=(P.shift i x x hx (P.mem x)).1
  have k: ContDiffAt ℝ ∞ (f ∘ (P.e x).symm) ((P.e x ∘ (P.e i).symm) (P.e i x)):=by
    rw [comp_apply,(P.e i).left_inv hx]
    exact h
  apply (k.comp _ t).congr_of_eventuallyEq
  filter_upwards [(back_tendsto hx).eventually ((P.e x).eventually_left_inverse (P.mem x))]
    with z hz
  exact (congrArg f hz).symm
def Regular (P: AtlasF X B) (F: X → A) (x: X): Prop:=
  Surjective (fderiv ℝ (F ∘ (P.e x).symm) (P.e x x))
lemma adapted_exists {P: AtlasF X (A × B)} {F: X → A} {U: Set X} (hu: IsOpen U)
    (hs: ∀ x ∈ U,P.Smooth F x) (hb: 0 < Module.finrank ℝ B) (p: Level U F)
    (hr: Regular P F p): Nonempty (Adapted P U F p):=by
  let x:=p.val
  let d:=P.e x
  let f:=F ∘ d.symm
  have hm: x ∈ d.source:=P.mem x
  have hc: ContDiffAt ℝ ∞ f (d x):=hs x p.property.1
  obtain ⟨v,hv⟩:=extend_surj (fderiv ℝ f (d x)) hr hb
  let g: A × B → A × B:=fun y ↦ (f y,v y)
  have hg: Up g (d x):=by
    refine ⟨hc.prodMk v.contDiff.contDiffAt,?_⟩
    rw [((hc.differentiableAt (by simp)).hasFDerivAt.prodMk v.hasFDerivAt).fderiv]
    exact hv
  obtain ⟨b,hb',hb''⟩:=hg.oph
  obtain ⟨V,hV,ho,hx⟩:=mem_nhds_iff.mp ((d.continuousAt hm).eventually hg.eventually_det)
  let a:=(d.trans b).restrOpen (U ∩ V) (hu.inter ho)
  have mem: x ∈ a.source:=⟨⟨hm,hb'⟩,p.property.1,hx⟩
  refine ⟨⟨a,mem,fun _ h ↦ h.2.1,?_,?_⟩⟩
  · intro y hy
    change (b (d y)).1 = F y
    rw [hb'']
    exact congrArg F (d.left_inv hy.1.1)
  intro y hy
  have hy₁: y ∈ d.source:=hy.1.1
  have hy₂: d y ∈ b.source:=hy.1.2
  have h: Up b (d y):=by
    rw [hb'']
    exact ⟨((hs y hy.2.1).inChart hy₁).prodMk v.contDiff.contDiffAt,hV hy.2.2⟩
  have h₁: Shift d a y:=by
    apply h.congr
    filter_upwards [d.eventually_right_inverse (d.map_source hy₁)] with z hz
    exact congrArg b hz
  have h₂: Shift a d y:=by
    apply (h.inverse hy₂).congr
    filter_upwards [(back_tendsto hy₂).eventually
      (d.eventually_right_inverse (d.map_source hy₁))] with z hz
    exact hz
  exact ⟨h₂.trans hy hy₁ (P.mate_e x hy₁).1,(P.mate_e x hy₁).2.trans (P.mem y) hy₁ h₁⟩
def regularSlices {P: AtlasF X (A × B)} {F: X → A} {U: Set X} (hu: IsOpen U)
    (hs: ∀ x ∈ U,P.Smooth F x) (hb: 0 < Module.finrank ℝ B)
    (hr: ∀ x ∈ U,F x = 0 → Regular P F x): Slices P U F:=
  fun p ↦ Classical.choice (adapted_exists hu hs hb p (hr _ p.property.1 p.property.2))
lemma LocalUp.chart {P: AtlasF X A} {Q: AtlasF Y A} {f: X → Y} {x: X}
    (h: LocalUp P Q f x):
    ∃ a: OpenPartialHomeomorph X Y,x ∈ a.source ∧ ⇑a =ᶠ[𝓝 x] f:=by
  let d:=P.e x
  let e:=Q.e (f x)
  obtain ⟨b,hb,he⟩:=h.2.oph
  have hx:=P.mem x
  have hy:=Q.mem (f x)
  have h': b (d x) ∈ e.target:=by
    rw [he]
    simpa [d,e,(P.e x).left_inv hx] using (Q.e (f x)).map_source hy
  refine ⟨d.trans (b.trans e.symm),⟨hx,hb,h'⟩,?_⟩
  filter_upwards [d.eventually_left_inverse hx,h.1.eventually (e.eventually_left_inverse hy)]
    with y hy₁ hy₂
  change e.symm (b (d y)) = f y
  rw [he,comp_apply,comp_apply,show (P.e x).symm (d y) = y from hy₁]
  exact hy₂
lemma LocalUp.inverse {P: AtlasF X A} {Q: AtlasF Y A} {x: X}
    {a: OpenPartialHomeomorph X Y} (ha: x ∈ a.source) (h: LocalUp P Q a x):
    LocalUp Q P a.symm (a x):=by
  let d:=P.e x
  let e:=Q.e (a x)
  have hd:=P.mem x
  have he:=Q.mem (a x)
  let b:=d.symm.trans (a.trans e)
  have hx: d.symm (d x) = x:=d.left_inv hd
  have m: d x ∈ b.source:=
    ⟨d.map_source hd,by change d.symm (d x) ∈ (a.trans e).source; rw [hx]; exact ⟨ha,he⟩⟩
  have k: Up b (d x):=h.2
  have u:=k.inverse m
  rw [show b (d x) = e (a x) from congrArg (e ∘ a) hx] at u
  refine ⟨a.continuousAt_symm (a.map_source ha),?_⟩
  rw [a.left_inv ha]
  exact u
lemma LocalUp.congr {P: AtlasF X A} {Q: AtlasF Y A} {x: X} {f g: X → Y}
    (h: LocalUp P Q f x) (e: g =ᶠ[𝓝 x] f): LocalUp P Q g x:=by
  refine ⟨h.1.congr e.symm,?_⟩
  rw [e.eq_of_nhds]
  apply h.2.congr
  exact ((back_tendsto (P.mem x)).eventually e).mono fun _ he ↦ congrArg _ he
end MGa
end
noncomputable section
namespace MGa
open OMA.S_mo_362233 Function Set Filter
open scoped Manifold ContDiff Topology
open MeasureTheory
variable {A B: Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
  [NormedSpace ℝ B] [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] {r: ℕ}
lemma clm_rank: Module.finrank ℝ (A →L[ℝ] B) =
    Module.finrank ℝ A * Module.finrank ℝ B:=by
  rw [← (LinearMap.toContinuousLinearMap (𝕜:=ℝ) (E:=A) (F':=B)).finrank_eq,
    Module.finrank_linearMap]
def liftRows (i: Fin (r+1)) (y: E r) (T: Fin r → A →L[ℝ] ℝ): A →L[ℝ] E (r+1):=
  ContinuousLinearMap.piEquivL ℝ A (fun _: Fin (r+1) ↦ ℝ)
    (Fin.insertNth i (∑ k,y k • T k) T)
lemma liftRows_range (D: A →L[ℝ] E (r+1)) (hd: ¬ Surjective D):
    ∃ i: Fin (r+1),∃ y: E r,∃ T: Fin r → A →L[ℝ] ℝ,liftRows i y T = D:=by
  have hk: LinearMap.ker D.toLinearMap.dualMap ≠ ⊥:=by
    rw [Ne,LinearMap.ker_eq_bot,LinearMap.dualMap_injective_iff]
    exact hd
  obtain ⟨l,hl,hl0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hk
  let c (i: Fin (r+1)):=l ((Pi.basisFun ℝ (Fin (r+1))) i)
  have hh (x: E (r+1)): ∑ i,x i * c i = l x:=by
    simpa [c] using congrArg l ((Pi.basisFun ℝ (Fin (r+1))).sum_repr x)
  obtain ⟨i,hi⟩: ∃ i,c i ≠ 0:=by
    by_contra! h
    apply hl0
    ext x
    simp [← hh,h]
  let row (j: Fin (r+1)):=(ContinuousLinearMap.proj (R:=ℝ)
    (φ:=fun _: Fin (r+1) ↦ ℝ) j).comp D
  let T (k: Fin r):=row (i.succAbove k)
  refine ⟨i,fun k ↦ -(c i)⁻¹ * c (i.succAbove k),T,?_⟩
  have hrow: ∑ k,(-(c i)⁻¹ * c (i.succAbove k)) • T k = row i:=by
    ext x
    have h: l (D x) = 0:=DFunLike.congr_fun (LinearMap.mem_ker.mp hl) x
    rw [← hh,Fin.sum_univ_succAbove _ i] at h
    have he: (∑ k,D x (i.succAbove k) * c (i.succAbove k)) = -(D x i * c i):=by
      linarith
    simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
      T,row,ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply]
    simp_rw [mul_assoc,mul_comm (c (i.succAbove _)) (D x _)]
    rw [← Finset.mul_sum,he]
    field_simp
  unfold liftRows
  rw [hrow]
  change ContinuousLinearMap.pi (Fin.insertNth (α:=fun _ ↦ A →L[ℝ] ℝ) i (row i)
    (Fin.removeNth i row)) = D
  rw [Fin.insertNth_self_removeNth]
  rfl
lemma diff_liftRows (i: Fin (r+1)) {y: B → E r} {T: B → Fin r → A →L[ℝ] ℝ} {x: B}
    (hy: DifferentiableAt ℝ y x) (ht: DifferentiableAt ℝ T x):
    DifferentiableAt ℝ (fun z ↦ liftRows i (y z) (T z)) x:=by
  have hs: DifferentiableAt ℝ (fun z ↦ ∑ k,y z k • T z k) x:=
    DifferentiableAt.fun_sum fun k _ ↦
      (differentiableAt_pi.mp hy k).smul (differentiableAt_pi.mp ht k)
  apply (ContinuousLinearMap.piEquivL ℝ A
    (fun _: Fin (r+1) ↦ ℝ)).differentiableAt.comp x
  refine differentiableAt_pi.2 fun k ↦ ?_
  refine Fin.succAboveCases i ?_ ?_ k
  · simpa using hs
  · intro j
    simpa using differentiableAt_pi.mp ht j
lemma affine_regular (F: A → E (r+1)) (V: Set A)
    (h: ∀ x ∈ V,ContDiffAt ℝ ∞ F x)
    {p: ((A →L[ℝ] E (r+1)) × E (r+1)) → Prop} (hp: ∀ᶠ u in 𝓝 0,p u):
    ∃ L: A →L[ℝ] E (r+1),∃ b: E (r+1),p (L,b) ∧
      ∀ x ∈ V,F x = L x + b → Surjective (fderiv ℝ F x - L):=by
  let Z:=A × E r × (Fin r → A →L[ℝ] ℝ)
  let W:=(A →L[ℝ] E (r+1)) × E (r+1)
  let e: W ≃L[ℝ] E (Module.finrank ℝ W):=ContinuousLinearEquiv.ofFinrankEq (by simp [E])
  let L (i: Fin (r+1)) (z: Z):=fderiv ℝ F z.1 - liftRows i z.2.1 z.2.2
  let f (i: Fin (r+1)) (z: Z):=e (L i z,F z.1 - L i z z.1)
  let Bad:=⋃ i,f i '' (Prod.fst ⁻¹' V)
  have hBad: volume Bad = 0:=by
    refine measure_iUnion_null fun i ↦ low_image ?_ ?_
    · simp [Z,W,Module.finrank_prod,clm_rank,E,Module.finrank_pi_fintype]
      nlinarith
    · intro z hz
      have df:=h z.1 hz
      have dl: DifferentiableAt ℝ (L i) z:=
        (((df.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)).comp z
          differentiableAt_fst).sub (diff_liftRows i
            (differentiableAt_fst.comp z differentiableAt_snd)
            (differentiableAt_snd.comp z differentiableAt_snd))
      exact e.differentiableAt.comp z (dl.prodMk
        (((df.differentiableAt (by simp)).comp z differentiableAt_fst).sub
          (dl.clm_apply differentiableAt_fst)))
  have hx:=hp.filter_mono (le_of_eq (e.symm.map_nhds_eq (e 0) |>.trans
    (congrArg _ (e.symm_apply_apply _))))
  obtain ⟨u,hu,ho,h0⟩:=mem_nhds_iff.mp (show {v | p (e.symm v)} ∈ 𝓝 (e 0) from hx)
  obtain ⟨v,hv,hb⟩:=not_subset.mp (show ¬ u ⊆ Bad from fun hh ↦
    ho.measure_ne_zero volume ⟨_,h0⟩ (measure_mono_null hh hBad))
  let a:=e.symm v
  refine ⟨a.1,a.2,hu hv,fun x hx hf ↦ Classical.byContradiction fun hn ↦ hb ?_⟩
  obtain ⟨i,y,T,hT⟩:=liftRows_range _ hn
  have he: L i (x,y,T) = a.1:=by simp [L,hT]
  refine mem_iUnion.mpr ⟨i,(x,y,T),hx,?_⟩
  dsimp only [f]
  rw [he,hf,add_sub_cancel_left]
  exact e.apply_symm_apply v
lemma regular_scale {F: A → B} {g: A → ℝ} {x: A} (hd: DifferentiableAt ℝ F x)
    (hg: DifferentiableAt ℝ g x) (hf: F x = 0) (hn: g x ≠ 0)
    (h: Surjective (fderiv ℝ F x)): Surjective (fderiv ℝ (g • F) x):=by
  rw [(hg.hasFDerivAt.smul hd.hasFDerivAt).fderiv]
  intro y
  obtain ⟨a,ha⟩:=h ((g x)⁻¹ • y)
  exact ⟨a,by simp [hf,ha,smul_inv_smul₀ hn]⟩
lemma regular_zero {g: A → ℝ} (F H: A → B) {x: A} (hf: DifferentiableAt ℝ F x)
    (hh: DifferentiableAt ℝ H x) (hg: DifferentiableAt ℝ g x) (hz: g x = 0)
    (hn: ∀ᶠ y in 𝓝 x,0 ≤ g y):
    fderiv ℝ (F - g • H) x = fderiv ℝ F x:=by
  have hm: IsLocalMin g x:=hn.mono fun y hy ↦ show g x ≤ g y by rwa [hz]
  rw [(hf.hasFDerivAt.sub (hg.hasFDerivAt.smul hh.hasFDerivAt)).fderiv,
    hm.fderiv_eq_zero,hz]
  ext a
  simp
lemma scaled_regular (F: A → E (r+1)) (g: A → ℝ) (V: Set A)
    (h: ∀ x ∈ V,ContDiffAt ℝ ∞ F x) (hg: ∀ x ∈ V,ContDiffAt ℝ ∞ g x)
    {p: ((A →L[ℝ] E (r+1)) × E (r+1)) → Prop} (hp: ∀ᶠ u in 𝓝 0,p u):
    ∃ L: A →L[ℝ] E (r+1),∃ b: E (r+1),p (L,b) ∧
      ∀ x ∈ V,g x ≠ 0 → F x = g x • (L x + b) →
        Surjective (fderiv ℝ (F - g • (fun z ↦ L z + b)) x):=by
  let G:=g⁻¹ • F
  have hc: ∀ x ∈ {x ∈ V | g x ≠ 0},ContDiffAt ℝ ∞ G x:=
    fun x hx ↦ ((hg x hx.1).inv hx.2).smul (h x hx.1)
  obtain ⟨L,b,hu,hl⟩:=affine_regular G _ hc hp
  refine ⟨L,b,hu,fun x hx hn he ↦ ?_⟩
  let a:=fun z ↦ L z + b
  have ht: G x = L x + b:=by simp [G,he,inv_smul_smul₀ hn]
  have hd: HasFDerivAt (G - a) (fderiv ℝ G x - L) x:=
    ((hc x ⟨hx,hn⟩).differentiableAt (by simp)).hasFDerivAt.sub (L.hasFDerivAt.add_const b)
  have hq:=regular_scale hd.differentiableAt ((hg x hx).differentiableAt (by simp))
    (sub_eq_zero.mpr ht) hn (by rw [hd.fderiv]; exact hl x ⟨hx,hn⟩ ht)
  have eq: F - g • a =ᶠ[𝓝 x] g • (G - a):=by
    filter_upwards [(hg x hx).continuousAt.eventually_ne hn] with z hz
    simp [G,smul_sub,smul_inv_smul₀ hz]
  rw [eq.fderiv_eq (𝕜:=ℝ)]
  exact hq
variable {X: Type} [TopologicalSpace X] {P: AtlasF X A}
lemma Regular.of_chart {x y: X} {F: X → B} (hx: x ∈ (P.e y).source)
    (hf: P.Smooth F x)
    (h: Surjective (fderiv ℝ (F ∘ (P.e y).symm) (P.e y x))): Regular P F x:=by
  let a:=P.e x
  let b:=P.e y
  have eq: (F ∘ b.symm) =ᶠ[𝓝 (b x)] (F ∘ a.symm) ∘ (a ∘ b.symm):=by
    filter_upwards [(back_tendsto hx).eventually (a.eventually_left_inverse (P.mem x))]
      with z hz
    exact (congrArg F hz).symm
  have hd: DifferentiableAt ℝ (F ∘ a.symm) ((a ∘ b.symm) (b x)):=by
    rw [comp_apply,b.left_inv hx]
    exact ContDiffAt.differentiableAt hf (by simp)
  rw [eq.fderiv_eq (𝕜:=ℝ),fderiv_comp _ hd
    ((P.mate_e y hx).1.1.differentiableAt (by simp)),comp_apply,b.left_inv hx] at h
  intro v
  obtain ⟨z,hz⟩:=h v
  exact ⟨_,hz⟩
lemma Regular.congr {x: X} {f g: X → B} (h: Regular P f x) (e: g =ᶠ[𝓝 x] f):
    Regular P g x:=by
  have he: (g ∘ (P.e x).symm) =ᶠ[𝓝 (P.e x x)] f ∘ (P.e x).symm:=
    (back_tendsto (P.mem x)).eventually e
  unfold Regular
  rw [he.fderiv_eq]
  exact h
lemma Regular.linear {x: X} {f: X → B} {C: Type} [NormedAddCommGroup C]
    [NormedSpace ℝ C] (L: B →L[ℝ] C) (hL: Surjective L) (hf: P.Smooth f x)
    (h: Regular P f x): Regular P (L ∘ f) x:=by
  have k:=L.hasFDerivAt.comp (P.e x x)
    (ContDiffAt.differentiableAt hf (by simp)).hasFDerivAt
  unfold Regular
  rw [comp_assoc,k.fderiv]
  exact hL.comp h
lemma Regular.linearEquiv {x: X} {f: X → B} {C: Type} [NormedAddCommGroup C]
    [NormedSpace ℝ C] (L: B ≃L[ℝ] C) (hf: P.Smooth f x) (h: Regular P f x):
    Regular P (L ∘ f) x:=h.linear L.toContinuousLinearMap L.surjective hf
end MGa
end
noncomputable section
namespace MGa
open OMA.S_mo_362233 Function Set Filter
open scoped Manifold ContDiff Topology
variable {X A B: Type} [TopologicalSpace X] [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] {P: AtlasF X A}
lemma AtlasF.Smooth.cont {F: X → B} {x: X} (h: P.Smooth F x): ContinuousAt F x:=by
  let:=P.chart
  exact ((P.smooth_iff _ _).mp h).continuousAt
lemma AtlasF.Smooth.target [FiniteDimensional ℝ B] {F: X → B} (h: ∀ x,P.Smooth F x)
    {i: X} {y: A} (hy: y ∈ (P.e i).target):
    ContDiffAt ℝ ∞ (F ∘ (P.e i).symm) y:=by
  have k:=(h _).inChart ((P.e i).map_target hy)
  rwa [(P.e i).right_inv hy] at k
lemma AtlasF.lc (P: AtlasF X A): LocallyCompactSpace X:=by
  let:=P.chart
  exact ChartedSpace.locallyCompactSpace A X
variable [T2Space X] [SecondCountableTopology X]
lemma cutOff (P: AtlasF X A) {K V: Set X} (hk: IsCompact K) (hv: IsOpen V) (h: K ⊆ V):
    ∃ g: X → ℝ,(∀ x,P.Smooth g x) ∧ (∀ x,g x ∈ Icc (0:ℝ) 1) ∧
    (∀ x ∈ K,∀ᶠ y in 𝓝 x,g y = 1) ∧ ∃ L,IsCompact L ∧ L ⊆ V ∧ ∀ x ∉ L,g x = 0:=by
  let:=P.chart
  let:=P.mfd
  let:=P.lc
  obtain ⟨L,hl,hlk,hlv⟩:=exists_compact_between hk hv h
  obtain ⟨T,ht,htk,htl⟩:=exists_compact_between hk isOpen_interior hlk
  obtain ⟨g,hg,hg',hb⟩:=exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ,A) (n:=⊤)
    isOpen_interior.isClosed_compl ht.isClosed (disjoint_compl_left.mono_right htl)
  refine ⟨g,fun x ↦ (P.smooth_iff _ _).mpr (g.contMDiff x),hb,fun x hx ↦ ?_,
    L,hl,hlv,fun x hx ↦ hg (fun he ↦ hx (interior_subset he))⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp (htk hx)] with y hy
  exact hg' hy
lemma small_affine {S: Set A} (hs: IsCompact S) (g: A → ℝ) (hg: ∀ x ∈ S,ContinuousAt g x)
    {ε: ℝ} (he: 0 < ε):
    ∀ᶠ u: (A →L[ℝ] B) × B in 𝓝 0,∀ x ∈ S,‖g x • (u.1 x + u.2)‖ < ε:=by
  let C:=(A →L[ℝ] B) × B
  let T:={p: C × A | ‖g p.2 • (p.1.1 p.2 + p.1.2)‖ < ε}
  have h: ({0}: Set C) ×ˢ S ⊆ interior T:=by
    rintro ⟨u,x⟩ ⟨hu,hx⟩
    change u = 0 at hu
    subst u
    apply mem_interior_iff_mem_nhds.mpr
    exact (((hg x hx).comp continuousAt_snd).smul
      ((continuousAt_fst.fst.clm_apply continuousAt_snd).add continuousAt_fst.snd)).norm
        |>.eventually (gt_mem_nhds (by simp [he]))
  obtain ⟨u,v,hu,_,hu₀,hv,h'⟩:=generalized_tube_lemma isCompact_singleton hs isOpen_interior h
  filter_upwards [hu.mem_nhds (hu₀ (mem_singleton 0))] with a ha
  exact fun x hx ↦ show (a,x) ∈ T from interior_subset (h' ⟨ha,hv hx⟩)
variable {r: ℕ}
def Perturbs (P: AtlasF X A) (r: ℕ) (V T: Set X): Prop:=
  ∀ (F: X → E (r+1)),(∀ x,P.Smooth F x) → ∀ ε: ℝ,0 < ε →
    ∃ G: X → E (r+1),(∀ x,P.Smooth G x) ∧ (∀ x ∉ V,G x = F x) ∧
      (∀ x,‖G x - F x‖ < ε) ∧
      ∀ x,G x = 0 → (x ∈ T ∨ (F x = 0 → Regular P F x)) → Regular P G x
lemma perturb_chart (P: AtlasF X A) (r: ℕ) {V: Set X} (hv: IsOpen V)
    (i: X) (hi: i ∈ V): ∃ T ∈ 𝓝 i,Perturbs P r V T:=by
  let a:=P.e i
  obtain ⟨g,hg,hb,hi',L,hl,hlv,hz⟩:=cutOff P isCompact_singleton (hv.inter a.open_source)
    (singleton_subset_iff.mpr ⟨hi,P.mem i⟩)
  refine ⟨{x | g x ≠ 0},(hi' i rfl).mono fun x hx ↦ ne_of_eq_of_ne hx one_ne_zero,?_⟩
  intro F hF ε he
  have ht: ∀ x ∈ L,x ∈ a.source:=fun _ h ↦ (hlv h).2
  have hh: ∀ y ∈ a '' L,ContinuousAt (g ∘ a.symm) y:=by
    rintro _ ⟨x,hx,rfl⟩
    exact (hg _).cont.comp (a.symm.continuousAt (a.map_source (ht _ hx)))
  obtain ⟨D,b,hs,hd⟩:=scaled_regular (F ∘ a.symm) (g ∘ a.symm) a.target
    (fun _ h ↦ AtlasF.Smooth.target hF h) (fun _ h ↦ AtlasF.Smooth.target hg h)
    (small_affine (hl.image_of_continuousOn (a.continuousOn.mono (fun _ ↦ ht _))) _ hh he)
  let H (x: X):=D (a x) + b
  let G:=F - g • H
  have hc {x: X} (hx: x ∈ a.source): P.Smooth H x:=
    (D.contDiff.contDiffAt.comp _ (P.shift _ i x (P.mem x) hx).1).add contDiffAt_const
  have eq (x: X) (hx: x ∉ L): G x = F x:=by simp [G,hz x hx]
  have out (x: X) (hx: x ∉ L): G =ᶠ[𝓝 x] F:=
    Eventually.mono (show ∀ᶠ y in 𝓝 x,y ∉ L from hl.isClosed.isOpen_compl.mem_nhds hx) eq
  have sm (x: X): P.Smooth G x:=by
    by_cases hx: x ∈ L
    · exact ContDiffAt.sub (hF x) (ContDiffAt.smul (hg x) (hc (ht _ hx)))
    · exact (hF x).congr (out _ hx)
  refine ⟨G,sm,fun x hx ↦ eq x (fun h ↦ hx (hlv h).1),fun x ↦ ?_,fun x hx h ↦ ?_⟩
  · by_cases hx: x ∈ L
    · have hh:=hs (a x) (mem_image_of_mem a hx)
      simp only [comp_apply,a.left_inv (ht _ hx)] at hh
      simp only [G,H,Pi.sub_apply,sub_sub_cancel_left,norm_neg]
      exact hh
    · simpa [eq x hx] using he
  · by_cases h0: g x = 0
    · have hr:=(h.resolve_left (fun h ↦ h h0)) (by simpa [G,h0] using hx)
      by_cases hxl: x ∈ L
      · let e:=P.e x
        have h₀: (g ∘ e.symm) (e x) = 0:=by rw [comp_apply,e.left_inv (P.mem x),h0]
        have hm:=regular_zero (F ∘ e.symm) (H ∘ e.symm)
          (ContDiffAt.differentiableAt (hF x) (by simp))
          (ContDiffAt.differentiableAt (hc (ht _ hxl)) (by simp))
          (ContDiffAt.differentiableAt (hg x) (by simp)) h₀
          (Eventually.of_forall fun _ ↦ (hb _).1)
        change Surjective (fderiv ℝ ((F ∘ e.symm) - (g ∘ e.symm) • (H ∘ e.symm)) (e x))
        rw [hm]
        exact hr
      · exact hr.congr (out x hxl)
    · have ha:=ht x (by_contra fun he ↦ h0 (hz x he))
      apply Regular.of_chart ha (sm x)
      have heq: G ∘ a.symm =ᶠ[𝓝 (a x)]
          (F ∘ a.symm) - (g ∘ a.symm) • (fun t ↦ D t + b):=by
        filter_upwards [a.open_target.mem_nhds (a.map_source ha)] with z hz
        simp [G,H,a.right_inv hz]
      rw [heq.fderiv_eq]
      exact hd _ (a.map_source ha) (by rwa [comp_apply,a.left_inv ha])
        (by simpa [a.left_inv ha,G,H,sub_eq_zero] using hx)
lemma perturb (P: AtlasF X A) (r: ℕ) {K V: Set X} (hk: IsCompact K) (hv: IsOpen V)
    (h: K ⊆ V): Perturbs P r V K:=by
  refine hk.induction_on (p:=Perturbs P r V) ?_ ?_ ?_ ?_
  · exact fun F hf _ he ↦ ⟨F,hf,fun _ _ ↦ rfl,fun x ↦ by simpa using he,
      fun _ h h' ↦ h'.resolve_left id h⟩
  · intro s t hs ht F hf ε he
    obtain ⟨G,hg,hv',he',hr⟩:=ht F hf ε he
    exact ⟨G,hg,hv',he',fun x hx h' ↦ hr x hx (h'.imp_left (@hs x))⟩
  · intro s t hs ht F hf ε he
    obtain ⟨G,hg,hv',he',hr⟩:=hs F hf _ (half_pos he)
    obtain ⟨J,hj,hv'',he'',hr'⟩:=ht G hg _ (half_pos he)
    refine ⟨J,hj,fun x hx ↦ (hv'' x hx).trans (hv' x hx),fun x ↦ ?_,fun x hx h' ↦ ?_⟩
    · simp only [← dist_eq_norm] at he' he'' ⊢
      exact (dist_triangle _ (G x) _).trans_lt ((add_lt_add (he'' x) (he' x)).trans_eq
        (add_halves ε))
    · apply hr' x hx
      rcases h' with (hs|ht)|hrf
      · exact .inr fun hg ↦ hr x hg (.inl hs)
      · exact .inl ht
      · exact .inr fun hg ↦ hr x hg (.inr hrf)
  · intro i hi
    obtain ⟨T,hT,hh⟩:=perturb_chart P r hv i (h hi)
    exact ⟨T,mem_nhdsWithin_of_mem_nhds hT,hh⟩
lemma smooth_close (P: AtlasF X A) {F: X → B} {S U: Set X} (hf: Continuous F)
    (hs: IsClosed S) (hu: IsOpen U) (hsu: S ⊆ U) (h: ∀ x ∈ U,P.Smooth F x)
    {ε: ℝ} (he: 0 < ε):
    ∃ G: X → B,(∀ x,P.Smooth G x) ∧ EqOn G F S ∧ ∀ x,dist (G x) (F x) < ε:=by
  let:=P.chart
  let:=P.mfd
  let:=P.lc
  have hd: ContMDiffOn 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ F U:=
    fun x hx ↦ ((P.smooth_iff _ _).mp (h x hx)).contMDiffWithinAt
  obtain ⟨G,hg,hs',_⟩:=Continuous.exists_contMDiff_approx_and_eqOn 𝓘(ℝ,A) ⊤ hf
    continuous_const (fun _ ↦ he) hs (hu.mem_nhdsSet.mpr hsu) hd
  exact ⟨G,fun x ↦ (P.smooth_iff _ _).mpr (G.contMDiff x),hs',hg⟩
theorem smooth_regular (P: AtlasF X A) {F: X → E (r+1)} {K S U: Set X}
    (hf: Continuous F) (hk: IsCompact K) (hs: IsCompact S) (hu: IsOpen U) (hsu: S ⊆ U)
    (h: ∀ x ∈ U,P.Smooth F x) (hr: ∀ x ∈ U,F x = 0 → Regular P F x)
    {ε: ℝ} (he: 0 < ε):
    ∃ G: X → E (r+1),(∀ x,P.Smooth G x) ∧ (∀ x ∈ S,G =ᶠ[𝓝 x] F) ∧
      (∀ x,dist (G x) (F x) < ε) ∧ ∀ x ∈ K,G x = 0 → Regular P G x:=by
  let:=P.lc
  obtain ⟨L,hl,hsl,hlu⟩:=exists_compact_between hs hu hsu
  obtain ⟨T,ht,hst,htl⟩:=exists_compact_between hs isOpen_interior hsl
  obtain ⟨G,hg,heq,hd⟩:=smooth_close P hf hl.isClosed hu hlu h (half_pos he)
  obtain ⟨J,hj,hj',hd',hr'⟩:=perturb P r (hk.diff isOpen_interior)
    ht.isClosed.isOpen_compl (fun _ hx he ↦ hx.2 (htl he)) G hg _ (half_pos he)
  refine ⟨J,hj,fun x hx ↦ ?_,fun x ↦ ?_,fun x hx hz ↦ hr' x hz ?_⟩
  · filter_upwards [mem_interior_iff_mem_nhds.mp (hst hx)] with y hy
    exact (hj' y (not_not.mpr hy)).trans (heq (interior_subset (htl hy)))
  · simp only [← dist_eq_norm] at hd'
    exact (dist_triangle _ (G x) _).trans_lt ((add_lt_add (hd' x) (hd x)).trans_eq (add_halves ε))
  · by_cases hlx: x ∈ interior L
    · right
      intro he
      have hxl:=interior_subset hlx
      exact (hr _ (hlu hxl) ((heq hxl).symm.trans he)).congr
        (heq.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp hlx))
    · exact .inl ⟨hx,hlx⟩
lemma perturb_scalar (P: AtlasF X A) {K: Set X} (hk: IsCompact K) {F: X → ℝ}
    (hf: ∀ x,P.Smooth F x) {ε: ℝ} (he: 0 < ε):
    ∃ G: X → ℝ,(∀ x,P.Smooth G x) ∧ (∀ x,|G x - F x| < ε) ∧
      ∀ x,G x = 0 → (x ∈ K ∨ F x ≠ 0) → Regular P G x:=by
  let e: E 1 ≃L[ℝ] ℝ:=ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ
  have hd (x: X): P.Smooth (e.symm ∘ F) x:=
    e.symm.contDiff.contDiffAt.comp _ (hf x)
  obtain ⟨G,hg,_,hd',hr⟩:=perturb P 0 hk isOpen_univ (subset_univ _) _ hd ε he
  refine ⟨e ∘ G,fun x ↦ e.contDiff.contDiffAt.comp _ (hg x),fun x ↦ ?_,fun x hx h ↦ ?_⟩
  · exact lt_of_le_of_lt (norm_le_pi_norm (G x - (e.symm ∘ F) x) 0) (hd' x)
  · exact (hr x ((map_eq_zero_iff _ e.injective).mp hx)
      (h.imp_right fun hn he ↦ False.elim (hn ((map_eq_zero_iff _ e.symm.injective).mp he)))
      ).linearEquiv e (hg x)
end MGa
end
noncomputable section
namespace MGa
open OMA.S_mo_362233 Function Set Filter
open scoped Manifold ContDiff Topology
variable {X A: Type} [TopologicalSpace X] [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] {P: AtlasF X A}
lemma swap_up {F: ℝ × A → ℝ × A} {p: ℝ × A}
    (hf: ContDiffAt ℝ ∞ F p) (he: ∀ᶠ x in 𝓝 p,(F x).2 = x.2)
    {r: ℝ} (hd: HasDerivAt (fun t ↦ (F (t,p.2)).1) r p.1) (hr: 0 < r):
    Up F p:=by
  let L:=ContinuousLinearEquiv.prodComm ℝ ℝ A
  have hs: ContDiffAt ℝ ∞ (L ∘ F ∘ L.symm) (L p):=
    L.contDiff.contDiffAt.comp _ ((show ContDiffAt ℝ ∞ F (L.symm (L p)) by simpa).comp _ L.symm.contDiff.contDiffAt)
  have he': ∀ᶠ x in 𝓝 (L p),((L ∘ F ∘ L.symm) x).1 = x.1:=
    ((show Tendsto L.symm (𝓝 (L p)) (𝓝 p) by simpa using L.symm.continuous.tendsto (L p)
      ).eventually he)
  have h: Up (L ∘ F ∘ L.symm) (L p):=by
    apply (slice_up hs he').mpr
    refine ⟨(hf.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)).fst,?_⟩
    change 0 < (fderiv ℝ (fun t ↦ (F (t,p.2)).1) p.1).det
    rw [hd.hasFDerivAt.fderiv,ContinuousLinearMap.det_toSpanSingleton]
    exact hr
  exact h.model L.symm
def doubleEq (G: X → ℝ) (p: ℝ × X):=p.1 ^ 2 - G p.2
lemma double_smooth {G: X → ℝ} {p: ℝ × X} (h: P.Smooth G p.2):
    ((AtlasF.flat ℝ).prod P).Smooth (doubleEq G) p:=
  (contDiffAt_fst.pow 2).sub (ContDiffAt.comp _ (g:=G ∘ (P.e p.2).symm) h contDiffAt_snd)
lemma double_reg {G: X → ℝ} (hg: ∀ x,P.Smooth G x) (hr: ∀ x,G x = 0 → Regular P G x)
    (p: ℝ × X) (h: doubleEq G p = 0): Regular ((AtlasF.flat ℝ).prod P) (doubleEq G) p:=by
  rcases p with ⟨t,x⟩
  let a:=P.e x
  let D:=fderiv ℝ (G ∘ a.symm) (a x)
  have hD: HasFDerivAt (G ∘ a.symm) D (a x):=
    (ContDiffAt.differentiableAt (hg x) (by simp)).hasFDerivAt
  have d:=((hasFDerivAt_fst (𝕜:=ℝ) (p:=(t,a x))).pow 2).sub
    (hD.comp (t,a x) hasFDerivAt_snd)
  change Surjective (fderiv ℝ ((fun z: ℝ × A ↦ z.1^2) - (G ∘ a.symm) ∘ Prod.snd) (t,a x))
  rw [d.fderiv]
  intro y
  by_cases ht: t = 0
  · obtain ⟨u,hu⟩:=hr x (by simpa [doubleEq,ht] using h) (-y)
    change D u = -y at hu
    refine ⟨(0,u),?_⟩
    simp [hu]
  · refine ⟨(y / (2*t),0),?_⟩
    simp [two_smul]
    field_simp
    ring
lemma double_up {G: X → ℝ} {x: X} (hg: P.Smooth G x) (hx: 0 < G x):
    LocalUp ((AtlasF.flat ℝ).prod P) ((AtlasF.flat ℝ).prod P)
      (fun z ↦ (√(z.1 + G z.2),z.2)) (0,x):=by
  let a:=P.e x
  let g:=G ∘ a.symm
  have h0: 0 < 0 + g (a x):=by simpa [g,a,(P.e x).left_inv (P.mem x)]
  refine ⟨(continuousAt_fst.add (hg.cont.comp continuousAt_snd)).sqrt.prodMk continuousAt_snd,?_⟩
  have hh: Up (fun z: ℝ × A ↦ (√(z.1 + g z.2),z.2)) (0,a x):=by
    have hd: HasDerivAt (fun t: ℝ ↦ √(t + g (a x))) (1 / (2 * √(0 + g (a x)))) 0:=by
      simpa only [comp_def,mul_one] using (Real.hasDerivAt_sqrt h0.ne').comp (0:ℝ)
        ((hasDerivAt_id' (0:ℝ)).add_const (g (a x)))
    refine swap_up ?_ (Eventually.of_forall fun _ ↦ rfl) hd (by positivity)
    exact ((contDiffAt_fst.add (ContDiffAt.comp ((0:ℝ),a x) (𝕜:=ℝ) (n:=∞) (f:=Prod.snd) (g:=g) hg contDiffAt_snd)).sqrt h0.ne').prodMk
      contDiffAt_snd
  apply hh.congr
  filter_upwards [continuousAt_snd.eventually (a.eventually_right_inverse
    (a.map_source (P.mem x)))] with z hz
  exact Prod.ext rfl hz
variable [T2Space X] [SecondCountableTopology X]
lemma double_func (P: AtlasF X A) {K: Set X} (hk: IsCompact K):
    ∃ G: X → ℝ,(∀ x,P.Smooth G x) ∧ (∀ x,G x = 0 → Regular P G x) ∧
    (∀ x ∈ K,0 < G x) ∧ IsCompact {p | p ∈ (univ: Set (ℝ × X)) ∧ doubleEq G p = 0}:=by
  obtain ⟨g,hg,hb,ho,L,hl,_,hz⟩:=cutOff P hk isOpen_univ (subset_univ _)
  have hF: ∀ x,P.Smooth (fun y ↦ g y - 1/2) x:=fun x ↦
    ContDiffAt.sub (hg x) contDiffAt_const
  obtain ⟨G,hG,he,hr⟩:=perturb_scalar P hl hF (show (0:ℝ) < 1/4 by norm_num)
  have h' (x: X) (hx: x ∉ L): G x < 0:=by
    have hh:=(abs_lt.mp (he x)).2
    rw [hz x hx] at hh
    linarith
  refine ⟨G,hG,fun x hx ↦ hr x hx (.inl (by_contra fun hn ↦ (h' x hn).ne hx)),
    fun x hx ↦ ?_,?_⟩
  · have hh:=(abs_lt.mp (he x)).1
    rw [(ho x hx).self_of_nhds] at hh
    linarith
  · refine (isCompact_Icc (a:=(-1:ℝ)) (b:=1) |>.prod hl).of_isClosed_subset
      (isClosed_univ.inter (isClosed_eq (continuous_iff_continuousAt.mpr fun _ ↦
        (double_smooth (hG _)).cont) continuous_const)) ?_
    rintro ⟨t,x⟩ ⟨_,h⟩
    change t^2 - G x = 0 at h
    have hb': t^2 < 1:=by linarith [(hb x).2,(abs_lt.mp (he x)).2]
    exact ⟨⟨by nlinarith,by nlinarith⟩,by_contra fun hn ↦ by nlinarith [h' x hn]⟩
theorem compact_double (P: AtlasF X A) {K: Set X} (hk: IsCompact K) (hne: K.Nonempty)
    (ha: 0 < Module.finrank ℝ A):
    ∃ (Y: Type) (_: TopologicalSpace Y) (_: T2Space Y) (_: SecondCountableTopology Y)
      (_: CompactSpace Y) (Q: AtlasF Y A) (j: X → Y) (V: Set X),IsOpen V ∧ K ⊆ V ∧
      InjOn j V ∧ ∀ x ∈ V,LocalUp P Q j x:=by
  classical
  obtain ⟨G,hg,hr,hk',hc⟩:=double_func P hk
  let Y:=Level univ (doubleEq G)
  let a: Slices ((AtlasF.flat ℝ).prod P) univ (doubleEq G):=
    regularSlices isOpen_univ (fun z _ ↦ double_smooth (hg _)) ha
      (fun z _ ↦ double_reg hg hr z)
  let V:={x | 0 < G x}
  have hv: IsOpen V:=isOpen_lt continuous_const
    (continuous_iff_continuousAt.mpr fun x ↦ (hg x).cont)
  let v (x: X) (hx: x ∈ V): Y:=⟨(√(G x),x),trivial,sub_eq_zero.mpr (Real.sq_sqrt hx.le)⟩
  obtain ⟨z,hz⟩:=hne
  let j (x: X):=if hx: x ∈ V then v x hx else v z (hk' z hz)
  have hj (x: X) (hx: x ∈ V): (j x).val = (√(G x),x):=by simp [j,hx,v]
  refine ⟨Y,inferInstance,inferInstance,(Topology.IsEmbedding.subtypeVal.secondCountableTopology: SecondCountableTopology Y),isCompact_iff_compactSpace.mp hc,
    a.atlas,j,V,hv,fun _ ↦ hk' _,fun x hx y hy h ↦ ?_,fun x hx ↦ ?_⟩
  · exact congrArg Prod.snd (((hj x hx).symm.trans (congrArg Subtype.val h)).trans (hj y hy))
  refine (double_up (hg x) hx).slice a ?_ ?_
  · have h: ContinuousAt (fun z: ℝ × X ↦ z.1 + G z.2) (0,x):=
      continuousAt_fst.add ((hg x).cont.comp continuousAt_snd)
    filter_upwards [h.eventually (lt_mem_nhds (show (0:ℝ) < 0 + G x by simpa using (show 0 < G x from hx)))]
      with u hu
    exact (congrArg (· - G u.2) (Real.sq_sqrt (show (0:ℝ) < u.1 + G u.2 from hu).le)).trans
      (add_sub_cancel_right _ _)
  · filter_upwards [hv.mem_nhds hx] with y hy
    simp [hj y hy]
omit [T2Space X] [SecondCountableTopology X] in
lemma LocalUp.map_nhds {Y: Type} [TopologicalSpace Y] {Q: AtlasF Y A} {f: X → Y} {x: X}
    (h: LocalUp P Q f x): map f (𝓝 x) = 𝓝 (f x):=by
  obtain ⟨a,ha,he⟩:=h.chart
  rw [← map_congr he,a.map_nhds_eq ha,he.eq_of_nhds]
omit [T2Space X] [SecondCountableTopology X] in
lemma LocalUp.tube {Y: Type} [TopologicalSpace Y] [T2Space Y] {Q: AtlasF Y A}
    {f: X → Y} {K: Set X} (hk: IsCompact K) (hne: K.Nonempty) (hi: InjOn f K)
    (h: ∀ x ∈ K,LocalUp P Q f x):
    ∃ a: OpenPartialHomeomorph X Y,⇑a = f ∧ K ⊆ a.source:=by
  haveI:=hne.to_subtype
  haveI: Nonempty X:=hne.to_type
  obtain ⟨T,ht,hkt,hinj⟩:=hi.exists_isOpen_superset hk (fun x hx ↦ (h x hx).1)
    (by
      intro x hx
      obtain ⟨a,ha,he⟩:=(h x hx).chart
      exact ⟨a.source ∩ {y | a y = f y},inter_mem (a.open_source.mem_nhds ha) he,
        (a.injOn.mono inter_subset_left).congr (fun _ hy ↦ hy.2)⟩)
  let V:=interior {x | map f (𝓝 x) = 𝓝 (f x)}
  have hv: K ⊆ V:=by
    intro x hx
    obtain ⟨a,ha,he⟩:=(h x hx).chart
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [a.open_source.mem_nhds ha,eventually_eventually_nhds.mpr he] with y hy hy'
    change map f (𝓝 y) = 𝓝 (f y)
    have hu: ⇑a =ᶠ[𝓝 y] f:=hy'
    rw [← map_congr hu,a.map_nhds_eq hy,hu.eq_of_nhds]
  let U:=T ∩ V
  have ho: IsOpen U:=ht.inter isOpen_interior
  have hm (x: X) (hx: x ∈ U): map f (𝓝 x) = 𝓝 (f x):=
    interior_subset (s:={x | map f (𝓝 x) = 𝓝 (f x)}) hx.2
  let b:=(hinj.mono (show U ⊆ T from inter_subset_left)).toPartialEquiv f U
  have hc: ContinuousOn f U:=fun x hx ↦ (show ContinuousAt f x from
    (hm x hx).le).continuousWithinAt
  have hop: IsOpenMap (U.domRestrict f):=by
    apply isOpenMap_iff_nhds_le.mpr
    intro x
    change 𝓝 (f x.val) ≤ map (f ∘ Subtype.val) (𝓝 x)
    rw [← map_map,ho.isOpenEmbedding_subtypeVal.map_nhds_eq,hm x x.property]
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict b hc hop ho,rfl,subset_inter hkt hv⟩
end MGa
end
noncomputable section
namespace MGa
open OMA.S_mo_362233 Function Set
open scoped Manifold ContDiff Topology
variable {V U: Type} [LinearOrder V] [LinearOrder U] {n: ℕ}
abbrev Flag (V: Type) [LinearOrder V] (n: ℕ):={s: Fin n → V // StrictMono s}
def jumps (s: Flag V n): V →o Fin (n+1) where
  toFun x:=(Finset.univ.filter (fun i ↦ s.val i ≤ x)).sup Fin.succ
  monotone' _ _ h:=Finset.sup_mono (Finset.monotone_filter_right _ (fun _ _ e ↦ e.trans h))
lemma le_jumps (s: Flag V n) (x: V) (i: Fin n):
    i.succ ≤ jumps s x ↔ s.val i ≤ x:=by
  change i.succ ≤ (Finset.univ.filter (fun i ↦ s.val i ≤ x)).sup Fin.succ ↔ _
  rw [Finset.le_sup_iff (show (⊥: Fin (n+1)) < i.succ from Fin.succ_pos i)]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Fin.succ_le_succ_iff]
  exact ⟨fun ⟨_,h,e⟩ ↦ (s.property.monotone e).trans h,fun h ↦ ⟨i,h,le_rfl⟩⟩
lemma jumps_self (s: Flag V n) (i: Fin n): jumps s (s.val i) = i.succ:=by
  refine le_antisymm ?_ ((le_jumps _ _ _).2 le_rfl)
  change (Finset.univ.filter (fun j ↦ s.val j ≤ s.val i)).sup Fin.succ ≤ _
  apply Finset.sup_le
  intro j hj
  exact Fin.succ_le_succ_iff.mpr (s.property.le_iff_le.mp (Finset.mem_filter.mp hj).2)
def mark (f: V →o Fin (n+1)) (s: Flag V n): ℚ:=
  if ∀ i,f (s.val i) = i.succ then 1 else 0
def hit (f: V →o Fin (n+1)) (s: Flag V (n+1)): ℚ:=
  if ∀ i,f (s.val i) = i then 1 else 0
lemma triangular (s t: Flag V n) (h: mark (jumps s) t ≠ 0): s ≤ t:=by
  by_cases e: ∀ i,jumps s (t.val i) = i.succ
  · exact fun i ↦ (le_jumps _ _ _).1 (e i).ge
  · exact (h (if_neg e)).elim
instance flagFintype [Fintype V]: Fintype (Flag V n):=by
  classical exact Fintype.ofFinite _
def expandMark [Fintype V]: (Flag V n → ℚ) →ₗ[ℚ] (Flag V n → ℚ) where
  toFun b t:=∑ s,b s * mark (jumps s) t
  map_add' b c:=by ext; simp [add_mul,Finset.sum_add_distrib]
  map_smul' a b:=by ext; simp [mul_assoc,Finset.mul_sum]
lemma mark_min [Fintype V] (b: Flag V n → ℚ) {s: Flag V n}
    (h: Minimal (fun t ↦ b t ≠ 0) s): expandMark b s = b s:=by
  classical
  change ∑ t,b t * mark (jumps t) s = b s
  rw [Finset.sum_eq_single s]
  · simp [mark,jumps_self]
  · intro t _ ht
    by_cases he: mark (jumps t) s = 0
    · rw [he,mul_zero]
    have le:=triangular t s he
    have hb: b t = 0:=by
      by_contra hbt
      exact ht (le_antisymm le (h.2 hbt le))
    rw [hb,zero_mul]
  · simp
lemma mark_inj [Fintype V]: Injective (expandMark (V:=V) (n:=n)):=by
  classical
  refine (injective_iff_map_eq_zero _).2 ?_
  intro b hb
  by_contra he
  obtain ⟨s,hs⟩:=Function.ne_iff.mp he
  let S:=Finset.univ.filter fun t ↦ b t ≠ 0
  obtain ⟨t,ht⟩:=Finset.exists_minimal (s:=S) ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩⟩
  have hm: Minimal (fun t ↦ b t ≠ 0) t:=by simpa [S] using ht
  exact hm.1 ((mark_min b hm).symm.trans (congrFun hb t))
lemma mark_surj [Fintype V] (b: Flag V n → ℚ):
    ∃ c: Flag V n → ℚ,∀ t,b t = ∑ s,c s * mark (jumps s) t:=by
  obtain ⟨c,h⟩:=LinearMap.injective_iff_surjective.mp mark_inj b
  exact ⟨c,fun _ ↦ congrFun h.symm _⟩
def skipFlag (s: Flag V (n+1)) (i: Fin (n+1)): Flag V n:=
  ⟨s.val ∘ i.succAbove,s.property.comp i.succAboveOrderEmb.strictMono⟩
def diffFlag (b: Flag V n → ℚ) (s: Flag V (n+1)): ℚ:=
  ∑ i: Fin (n+1),(-1: ℚ)^i.val * b (skipFlag s i)
def stencil (u: Fin (n+1) → Fin (n+1)) (k: ℕ): Prop:=
  ∀ i,(u i).val = if i.val < k then i.val+1 else i.val
lemma stencil_skip (u: Fin (n+1) → Fin (n+1)) (i: Fin (n+1)):
    (∀ j,u (i.succAbove j) = j.succ) ↔
    ∀ j,j ≠ i → (u j).val = if j.val < i.val then j.val+1 else j.val:=by
  constructor
  · intro h j hj
    rcases lt_or_gt_of_ne hj with lt|gt
    · let a: Fin n:=⟨j.val,by omega⟩
      have ha: a.castSucc = j:=rfl
      have e:=h a
      rw [Fin.succAbove_of_castSucc_lt _ _ (ha ▸ lt),ha] at e
      rw [e,if_pos (show j.val < i.val from lt)]
      rfl
    · let a: Fin n:=⟨j.val - 1,by omega⟩
      have ha: a.succ = j:=by ext; simp [a]; omega
      have e:=h a
      rw [Fin.succAbove_of_le_castSucc _ _ (by change i.val ≤ j.val - 1; omega),ha] at e
      rw [e,if_neg (show ¬ j.val < i.val by omega)]
  · intro h j
    by_cases e: j.castSucc < i
    · rw [Fin.succAbove_of_castSucc_lt _ _ e]
      exact Fin.ext ((h _ e.ne).trans (if_pos e))
    · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt e)]
      have lt: i < j.succ:=lt_of_le_of_lt (le_of_not_gt e) Fin.castSucc_lt_succ
      exact Fin.ext ((h _ lt.ne').trans (if_neg (not_lt.mpr lt.le)))
lemma stencil_decompose (u: Fin (n+1) → Fin (n+1)) (hu: Monotone u) (i: Fin (n+1)):
    (∀ j,u (i.succAbove j) = j.succ) ↔ stencil u i.val ∨ stencil u (i.val+1):=by
  rw [stencil_skip]
  constructor
  · intro h
    have lo: i.val ≤ (u i).val:=by
      by_cases e: i.val = 0
      · omega
      let p: Fin (n+1):=⟨i.val-1,by omega⟩
      have lp: p.val+1 = i.val:=by change i.val-1+1 = _; omega
      have lt: p < i:=by omega
      have up:=h p lt.ne
      have hh:=hu lt.le
      rw [if_pos (show p.val < i.val from lt)] at up
      omega
    have hi: (u i).val ≤ i.val+1:=by
      by_cases e: i.val = n
      · omega
      let p: Fin (n+1):=⟨i.val+1,by omega⟩
      have lp: i.val+1 = p.val:=rfl
      have lt: i < p:=by omega
      have up:=h p lt.ne'
      have hh:=hu lt.le
      rw [if_neg (show ¬ p.val < i.val by omega)] at up
      omega
    rcases eq_or_lt_of_le lo with eq|lt
    · left
      intro j
      by_cases e: j = i
      · subst j; simp [eq]
      exact h j e
    · right
      intro j
      by_cases e: j = i
      · subst j; rw [if_pos (Nat.lt_succ_self _)]; omega
      rw [h j e]
      split_ifs <;> omega
  · rintro (h|h) j hj
    · exact h j
    · rw [h j]; split_ifs <;> omega
open Classical in
def stencilVal (u: Fin (n+1) → Fin (n+1)) (k: ℕ): ℚ:=
  if stencil u k then 1 else 0
lemma stencil_alt (f: V →o Fin (n+1)) (s: Flag V (n+1)) (i: Fin (n+1)):
    mark f (skipFlag s i) =
      stencilVal (f ∘ s.val) i.val + stencilVal (f ∘ s.val) (i.val+1):=by
  classical
  let u:=f ∘ s.val
  have hu: Monotone u:=f.monotone.comp s.property.monotone
  change (if ∀ j,u (i.succAbove j) = j.succ then (1: ℚ) else 0) = _
  have e: stencil u i.val → ¬ stencil u (i.val+1):=by
    intro p q
    have h:=p i
    have l:=q i
    simp at h l
    omega
  rw [if_congr (stencil_decompose u hu i) rfl rfl]
  unfold stencilVal
  change _ = (if stencil u i.val then 1 else 0) + (if stencil u (i.val+1) then 1 else 0)
  split_ifs <;> simp_all
lemma diff_mark (f: V →o Fin (n+1)) (s: Flag V (n+1)):
    diffFlag (mark f) s = hit f s:=by
  classical
  let u:=f ∘ s.val
  let a:=fun k: ℕ ↦ (-1: ℚ)^k * stencilVal u k
  have e: ∀ i: Fin (n+1),(-1: ℚ)^i.val * mark f (skipFlag s i) = a i.val - a (i.val+1):=by
    intro i
    rw [stencil_alt]
    dsimp [a,u]
    rw [pow_succ]
    ring
  have z: ¬ stencil u (n+1):=by
    intro h
    have q:=h (Fin.last n)
    rw [Fin.val_last,if_pos (Nat.lt_succ_self _)] at q
    omega
  have h: stencil u 0 ↔ ∀ i,f (s.val i) = i:=by
    simp only [stencil,u,comp_apply,Nat.not_lt_zero,if_false,Fin.val_inj]
  unfold diffFlag
  simp_rw [e]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ a k - a (k+1)),Finset.sum_range_sub' a]
  simp only [a,stencilVal,if_neg z,pow_zero,one_mul,mul_zero,sub_zero]
  exact if_congr h rfl rfl
theorem expand_diff [Fintype V] (b: Flag V n → ℚ):
    ∃ c: Flag V n → ℚ,∀ t,diffFlag b t = ∑ s,c s * hit (jumps s) t:=by
  obtain ⟨c,h⟩:=mark_surj b
  refine ⟨c,fun t ↦ ?_⟩
  unfold diffFlag
  simp_rw [h,← diff_mark,diffFlag,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
end MGa
end
noncomputable section
namespace MGa
open OMA.S_mo_362233 Function Set
open scoped Manifold ContDiff Topology
variable {U V: Type} [LinearOrder U] [LinearOrder V] {n: ℕ}
set_option maxHeartbeats 800000 in
lemma first_preimage [Fintype U] (f: U →o Fin (n+1)) (hf: Surjective f):
    ∃ t: Flag U (n+1),hit f t = 1 ∧ ∀ g: U →o Fin (n+1),hit g t ≠ 0 → f ≤ g:=by
  let T (i: Fin (n+1)):=Finset.univ.filter fun x ↦ f x = i
  have h (i): (T i).Nonempty:=by
    obtain ⟨x,hx⟩:=hf i
    exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩
  let t (i):=(T i).min' (h i)
  have he (i): f (t i) = i:=(Finset.mem_filter.mp ((T i).min'_mem (h i))).2
  have ht: StrictMono t:=by
    intro i j hij
    by_contra! e
    have q:=f.monotone e
    rw [he,he] at q
    exact hij.not_ge q
  refine ⟨⟨t,ht⟩,?_,?_⟩
  · unfold hit
    exact if_pos he
  intro g hg x
  have eg: ∀ i,g (t i) = i:=by
    by_contra e
    exact hg (if_neg e)
  have hx: t (f x) ≤ x:=
    Finset.min'_le (T (f x)) x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)
  exact (eg (f x)).ge.trans (g.monotone hx)
lemma hit_unique [Fintype U] (S: Finset (U →o Fin (n+1))) (a: (U →o Fin (n+1)) → ℚ)
    (h: ∀ t,∑ g ∈ S,a g * hit g t = 0) (f: U →o Fin (n+1)) (hf: Surjective f)
    (hs: f ∈ S): a f = 0:=by
  classical
  by_contra hn
  let A:=S.filter fun (g: U →o Fin (n+1)) ↦ Surjective g ∧ a g ≠ 0
  obtain ⟨g,hg⟩:=Finset.exists_maximal (s:=A) ⟨f,Finset.mem_filter.mpr ⟨hs,hf,hn⟩⟩
  obtain ⟨gs,ge,gn⟩:=Finset.mem_filter.mp hg.1
  obtain ⟨t,ht,le⟩:=first_preimage g ge
  have hh:=h t
  rw [Finset.sum_eq_single_of_mem g gs,ht,mul_one] at hh
  · exact gn hh
  intro i hi ine
  by_cases e: hit i t = 0
  · rw [e,mul_zero]
  by_cases z: a i = 0
  · rw [z,zero_mul]
  have sur: Surjective i:=by
    have he: ∀ j,i (t.val j) = j:=by
      by_contra he
      exact e (if_neg he)
    exact fun j ↦ ⟨t.val j,he j⟩
  have he:=le i e
  exact (ine (le_antisymm (hg.2 (Finset.mem_filter.mpr ⟨hi,sur,z⟩) he) he)).elim
lemma split_rat {I: Type} [Fintype I] (c: I → ℚ):
    ∃ m: ℕ,0 < m ∧ ∃ a b: I → ℕ,∀ i,(m: ℚ) * c i = (a i: ℚ) - (b i: ℚ):=by
  classical
  let m:=∏ i,(c i).den
  have hm: 0 < m:=Finset.prod_pos (fun i _ ↦ (c i).den_pos)
  have e (i): ∃ z: ℤ,(m: ℚ) * c i = ↑z:=by
    have h: (c i).den ∣ m:=
      Finset.dvd_prod_of_mem (fun j ↦ (c j).den) (Finset.mem_univ i)
    obtain ⟨n,hn⟩:=h
    refine ⟨(c i).num * n,?_⟩
    rw [hn,Nat.cast_mul,mul_right_comm,Rat.den_mul_eq_num]
    push_cast
    rfl
  choose z hz using e
  refine ⟨m,hm,fun i ↦ (z i).toNat,fun i ↦ (-z i).toNat,fun i ↦ ?_⟩
  rw [hz]
  exact_mod_cast (Int.toNat_sub_toNat_neg (z i)).symm
lemma pos_expansion [Fintype V] (l: Flag V n → ℚ):
    ∃ m: ℕ,0 < m ∧ ∃ a b: Flag V n → ℕ,∀ t,
    ∑ s,(a s: ℚ) * hit (jumps s) t =
      ∑ s,(b s: ℚ) * hit (jumps s) t + m * diffFlag l t:=by
  obtain ⟨c,hc⟩:=expand_diff l
  obtain ⟨m,hm,a,b,he⟩:=split_rat c
  refine ⟨m,hm,a,b,fun t ↦ ?_⟩
  rw [hc,← sub_eq_iff_eq_add',← Finset.sum_sub_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc,he,sub_mul]
open Classical in
def weight {I: Type} [Fintype I] (F: I → U →o Fin (n+1)) (a: I → ℕ)
    (g: U →o Fin (n+1)): ℕ:=∑ i,if F i = g then a i else 0
lemma weight_sum {I: Type} [Fintype I] (F: I → U →o Fin (n+1)) (a: I → ℕ)
    (S: Finset (U →o Fin (n+1))) (hS: ∀ i,F i ∈ S) (t: Flag U (n+1)):
    ∑ g ∈ S,(weight F a g: ℚ) * hit g t = ∑ i,(a i: ℚ) * hit (F i) t:=by
  classical
  unfold weight
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [ite_mul,hS]
open Classical in
lemma hit_weight {I: Type} [Fintype I] [Fintype U] (F: I → U →o Fin (n+1))
    (f: U →o Fin (n+1)) (m: ℕ) (a b: I → ℕ)
    (eq: ∀ t,∑ s,(a s: ℚ) * hit (F s) t =
      ∑ s,(b s: ℚ) * hit (F s) t + m * hit f t):
    ∀ g: U →o Fin (n+1),Surjective g →
      weight F a g = weight F b g + if f = g then m else 0:=by
  intro g hg
  let S:=insert g (insert f (Finset.univ.image F))
  let C:=fun h ↦ (weight F a h: ℚ) -
    ((weight F b h: ℚ) + if f = h then (m: ℚ) else 0)
  have he: ∀ t,∑ h ∈ S,C h * hit h t = 0:=by
    intro t
    have hS: ∀ s,F s ∈ S:=by simp [S]
    have hf: f ∈ S:=by simp [S]
    simp only [C,sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,ite_mul,zero_mul]
    rw [weight_sum F a S hS,weight_sum F b S hS,Finset.sum_ite_eq _ f
      (fun h ↦ (m: ℚ) * hit h t),if_pos hf,eq,sub_self]
  have hz:=sub_eq_zero.mp (hit_unique S C he g hg (by simp [S]))
  split_ifs at hz ⊢ <;> exact_mod_cast hz
lemma sum_weight {I B: Type} [Fintype I] [AddCommMonoid B]
    (F: I → U →o Fin (n+1)) (a: I → ℕ) (e: (U →o Fin (n+1)) → B)
    (S: Finset (U →o Fin (n+1))) (hS: ∀ i,F i ∈ S):
    ∑ g ∈ S,weight F a g • e g = ∑ i,a i • e (F i):=by
  classical
  unfold weight
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [ite_smul,hS]
lemma hit_pos_sum {I B: Type} [Fintype I] [AddCommMonoid B] [Fintype U]
    (F: I → U →o Fin (n+1)) (f: U →o Fin (n+1)) (m: ℕ) (a b: I → ℕ)
    (eq: ∀ t,∑ s,(a s: ℚ) * hit (F s) t =
      ∑ s,(b s: ℚ) * hit (F s) t + m * hit f t)
    (e: (U →o Fin (n+1)) → B) (he: ∀ g: U →o Fin (n+1),¬ Surjective g → e g = 0):
    ∑ s,a s • e (F s) = ∑ s,b s • e (F s) + m • e f:=by
  classical
  let S:=insert f (Finset.univ.image F)
  have hS: ∀ s,F s ∈ S:=by simp [S]
  have hf: f ∈ S:=by simp [S]
  have hw (g):
      weight F a g • e g = weight F b g • e g + if f = g then m • e g else 0:=by
    by_cases hs: Surjective g
    · rw [hit_weight F f m a b eq g hs,add_smul]
      split_ifs <;> simp
    · rw [he g hs]
      simp
  rw [← sum_weight F a e S hS,← sum_weight F b e S hS]
  simp_rw [hw]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq _ f (fun h ↦ m • e h),if_pos hf]
def onFace (p: U ↪o V) (t: Flag U n): Flag V n:=
  ⟨p ∘ t.val,p.strictMono.comp t.property⟩
theorem symmetric_extension [Fintype V] (l: Flag V n → ℚ):
    ∃ m: ℕ,0 < m ∧ ∃ a b: Flag V n → ℕ,∀ (U: Type) [LinearOrder U] [Fintype U]
      (p: U ↪o V) (f: U →o Fin (n+1)),(∀ t,diffFlag l (onFace p t) = hit f t) →
      ∀ (B: Type) [AddCommMonoid B] (e: (U →o Fin (n+1)) → B),
      (∀ g: U →o Fin (n+1),¬ Surjective g → e g = 0) →
      ∑ s,a s • e ((jumps s).comp p.toOrderHom) =
        ∑ s,b s • e ((jumps s).comp p.toOrderHom) + m • e f:=by
  obtain ⟨m,hm,a,b,h⟩:=pos_expansion l
  refine ⟨m,hm,a,b,?_⟩
  intro U _ _ p f hf B _ e he
  apply hit_pos_sum _ _ _ _ _ _ _ he
  intro t
  have hh:=h (onFace p t)
  rw [hf t] at hh
  exact hh
end MGa
end
noncomputable section
namespace MGa
open Set Function
open scoped Topology unitInterval
abbrev Square:=Fin 2 → I
abbrev DL {Y: Type} [TopologicalSpace Y] (o: Y):=↥(GenLoop (Fin 2) Y o)
lemma cube_edge_closed: IsClosed (Cube.boundary (Fin 2)):=by
  rw [show Cube.boundary (Fin 2) = ⋃ i: Fin 2,{s: Square | s i = 0 ∨ s i = 1} by
    ext; simp [Cube.boundary]]
  exact isClosed_iUnion_of_finite fun i ↦ (isClosed_eq (continuous_apply i)
    continuous_const).union (isClosed_eq (continuous_apply i) continuous_const)
variable {X Y: Type} [TopologicalSpace X] [TopologicalSpace Y]
lemma tie_two [NormalSpace X] [TietzeExtension.{0,0} Y] {s t: Set X} (hs: IsClosed s)
    (ht: IsClosed t) (f g: C(X,Y)) (h: EqOn f g (s ∩ t)):
    ∃ k: C(X,Y),EqOn k f s ∧ EqOn k g t:=by
  classical
  let u:=s.piecewise f g
  have hf: EqOn u f s:=fun x hx ↦ piecewise_eq_of_mem _ _ _ hx
  have hg: EqOn u g t:=by
    intro x hx
    by_cases H: x ∈ s
    · exact (hf H).trans (h ⟨H,hx⟩)
    · exact piecewise_eq_of_notMem _ _ _ H
  have hc: ContinuousOn u (s ∪ t):=(f.continuous.continuousOn.congr hf).union_of_isClosed
    (g.continuous.continuousOn.congr hg) hs ht
  obtain ⟨k,hk⟩:=ContinuousMap.exists_restrict_eq (hs.union ht) ⟨_,hc.domRestrict⟩
  have he: EqOn k u (s ∪ t):=fun x hx ↦ DFunLike.congr_fun hk ⟨x,hx⟩
  exact ⟨k,(he.mono subset_union_left).trans hf,(he.mono subset_union_right).trans hg⟩
section Extend
variable [CompactSpace X] [T2Space X] [TietzeExtension.{0,0} Y] {O: Set Y} {o: O}
lemma loop_extend_raw {B: Set X} (hB: IsClosed B) (F: C(X,DL o))
    (H: C(I × B,DL o)) (h0: ∀ x: B,H (0,x) = F x):
    ∃ u: C((I × X) × Square,Y),(∀ x s,u ((0,x),s) = (F x s).val) ∧
      (∀ p s,s ∈ Cube.boundary (Fin 2) → u (p,s) = o.val) ∧
      ∀ t (x: B) s,u ((t,x.val),s) = (H (t,x) s).val:=by
  let f: C((I × X) × Square,Y):=⟨fun p ↦ (F p.1.2 p.2).val,by fun_prop⟩
  let h: C((I × B) × Square,Y):=⟨fun p ↦ (H p.1 p.2).val,by fun_prop⟩
  have he: Topology.IsClosedEmbedding
      (Prod.map (Prod.map (id: I → I) (Subtype.val: B → X)) (id: Square → Square)):=
    (Topology.IsClosedEmbedding.id.prodMap hB.isClosedEmbedding_subtypeVal).prodMap
      Topology.IsClosedEmbedding.id
  obtain ⟨g,hg⟩:=ContinuousMap.exists_extension he h
  have ge (t) (x: B) (s): g ((t,x.val),s) = (H (t,x) s).val:=
    DFunLike.congr_fun hg ((t,x),s)
  let A: Set ((I × X) × Square):={p | p.1.1 = 0} ∪ Prod.snd ⁻¹' Cube.boundary (Fin 2)
  let D: Set ((I × X) × Square):={p | p.1.2 ∈ B}
  have hA: IsClosed A:=(isClosed_eq continuous_fst.fst continuous_const).union
    (cube_edge_closed.preimage continuous_snd)
  have hD: IsClosed D:=hB.preimage continuous_fst.snd
  have hfg: EqOn f g (A ∩ D):=by
    rintro ⟨⟨t,x⟩,s⟩ ⟨(h | h),hx⟩ <;>
      change (F x s).val = g ((t,x),s) <;> rw [ge t ⟨x,hx⟩]
    · change t = 0 at h
      rw [h,h0]
    · rw [GenLoop.boundary _ _ h,GenLoop.boundary _ _ h]
  obtain ⟨u,hf,hg⟩:=tie_two hA hD f g hfg
  refine ⟨u,fun x s ↦ hf (x:=((0,x),s)) (Or.inl rfl),?_,?_⟩
  · intro p s hs
    exact (hf (x:=(p,s)) (Or.inr hs)).trans (congrArg Subtype.val (GenLoop.boundary _ _ hs))
  · intro t x s
    exact (hg (x:=((t,x.val),s)) x.property).trans (ge _ x _)
lemma loop_extend (hO: IsOpen O) {B: Set X} (hB: IsClosed B) (F: C(X,DL o))
    (H: C(I × B,DL o)) (h0: ∀ x: B,H (0,x) = F x):
    ∃ v: C(I × X,DL o),(∀ x,v (0,x) = F x) ∧ ∀ t (x: B),v (t,x.val) = H (t,x):=by
  obtain ⟨u,hu,he,hb⟩:=loop_extend_raw hB F H h0
  let A:=(fun p: (I × X) × Square ↦ p.1.2) '' (u ⁻¹' Oᶜ)
  have hA: IsClosed A:=
    ((hO.isClosed_compl.preimage u.continuous).isCompact.image continuous_fst.snd).isClosed
  have hd: Disjoint A B:=by
    apply disjoint_left.mpr
    rintro _ ⟨⟨⟨t,x⟩,s⟩,ha,rfl⟩ hx
    exact ha ((hb t ⟨x,hx⟩ s).symm ▸ (H (t,⟨x,hx⟩) s).property)
  obtain ⟨r,ha,hb',hr⟩:=exists_continuous_zero_one_of_isClosed hA hB hd
  let ρ: X → I:=fun x ↦ ⟨r x,hr x⟩
  have hc: Continuous ρ:=r.continuous.subtype_mk _
  have hp (p: I × X) (s): u ((p.1 * ρ p.2,p.2),s) ∈ O:=by
    by_contra hn
    have e: ρ p.2 = 0:=Subtype.ext (ha (x:=p.2) ⟨((p.1 * ρ p.2,p.2),s),hn,rfl⟩)
    rw [e,mul_zero,hu] at hn
    exact hn (F p.2 s).property
  let w: C((I × X) × Square,O):=
    ⟨fun p ↦ ⟨u ((p.1.1 * ρ p.1.2,p.1.2),p.2),hp p.1 p.2⟩,by fun_prop⟩
  let v: C(I × X,DL o):=⟨fun p ↦ ⟨w.curry p,fun s hs ↦ Subtype.ext (he _ _ hs)⟩,
    w.curry.continuous.subtype_mk _⟩
  refine ⟨v,fun x ↦ GenLoop.ext _ _ fun s ↦ Subtype.ext ?_,fun t x ↦
    GenLoop.ext _ _ fun s ↦ Subtype.ext ?_⟩
  · change u ((0 * ρ x,x),s) = _
    rw [zero_mul,hu]
  · have e: ρ x.val = 1:=Subtype.ext (hb' x.property)
    change u ((t * ρ x.val,x.val),s) = _
    rw [e,mul_one,hb]
end Extend
section Loops
variable {Z: Type} [TopologicalSpace Z] {z: Z}
abbrev DGroup (X: Type) [TopologicalSpace X] (z: Z):=
  Additive (HomotopyGroup (Fin 2) C(X,Z) (ContinuousMap.const X z))
def turn (F: C(X,DL z)): DL (ContinuousMap.const X z):=
  ⟨(show C(Square × X,Z) from ⟨fun p ↦ F p.2 p.1,by fun_prop⟩).curry,
    fun s hs ↦ ContinuousMap.ext fun x ↦ (F x).property _ hs⟩
@[simp] lemma turn_eq (F: C(X,DL z)) (s) (x): turn F s x = F x s:=rfl
def cloop (F: C(X,DL z)): DGroup X z:=Additive.ofMul ⟦turn F⟧
def dzero (X: Type) [TopologicalSpace X] (z: Z): C(X,DL z):=ContinuousMap.const X GenLoop.const
@[simp] lemma cloop_zero: cloop (dzero X z) = 0:=rfl
def dadd (F G: C(X,DL z)): C(X,DL z):=by
  refine ⟨fun x ↦ GenLoop.transAt 0 (F x) (G x),?_⟩
  simp_rw [← GenLoop.fromLoop_trans_toLoop]
  exact (GenLoop.continuous_fromLoop 0).comp (Path.continuous_trans.comp
    (((GenLoop.continuous_toLoop 0).comp F.continuous).prodMk
      ((GenLoop.continuous_toLoop 0).comp G.continuous)))
def dneg (F: C(X,DL z)): C(X,DL z):=by
  refine ⟨fun x ↦ GenLoop.symmAt 0 (F x),?_⟩
  simp_rw [← GenLoop.fromLoop_symm_toLoop]
  exact (GenLoop.continuous_fromLoop 0).comp (Path.continuous_symm.comp
    ((GenLoop.continuous_toLoop 0).comp F.continuous))
lemma turn_add (F G: C(X,DL z)):
    turn (dadd F G) = GenLoop.transAt 0 (turn F) (turn G):=by
  apply GenLoop.ext
  intro s
  ext x
  rw [turn_eq]
  change (GenLoop.transAt 0 (F x) (G x)) s = _
  simp only [GenLoop.transAt,GenLoop.coe_copy]
  split <;> rfl
@[simp] lemma cloop_add (F G: C(X,DL z)): cloop (dadd F G) = cloop F + cloop G:=by
  rw [add_comm]
  apply Additive.toMul.injective
  unfold cloop
  rw [turn_add]
  exact (HomotopyGroup.mul_spec (p:=turn G) (q:=turn F) (i:=0)).symm
@[simp] lemma cloop_neg (F: C(X,DL z)): cloop (dneg F) = -cloop F:=by
  apply Additive.toMul.injective
  exact (HomotopyGroup.inv_spec (p:=turn F) (i:=0)).symm
lemma cloop_eq [LocallyCompactSpace X] {F G: C(X,DL z)}: cloop F = cloop G ↔ F.Homotopic G:=by
  change ((⟦turn F⟧: HomotopyGroup _ _ _) = ⟦turn G⟧) ↔ _
  rw [show ((⟦turn F⟧: HomotopyGroup _ _ _) = ⟦turn G⟧) ↔
    GenLoop.Homotopic (turn F) (turn G) from Quotient.eq]
  constructor
  · rintro ⟨H⟩
    let h: C((I × X) × Square,Z):=
      ⟨fun p ↦ H (p.1.1,p.2) p.1.2,by fun_prop⟩
    have hh (p: I × X): h.curry p ∈ GenLoop (Fin 2) Z z:=by
      intro s hs
      exact (DFunLike.congr_fun (H.eq_fst p.1 hs) p.2).trans ((F p.2).property _ hs)
    refine ⟨⟨⟨fun p ↦ ⟨_,hh p⟩,h.curry.continuous.subtype_mk _⟩,fun x ↦ GenLoop.ext _ _
      (fun s ↦ DFunLike.congr_fun (H.apply_zero s) x),fun x ↦ GenLoop.ext _ _
        (fun s ↦ DFunLike.congr_fun (H.apply_one s) x)⟩⟩
  · rintro ⟨H⟩
    let h: C((I × Square) × X,Z):=
      ⟨fun p ↦ H (p.1.1,p.2) p.1.2,by fun_prop⟩
    refine ⟨⟨⟨h.curry,fun s ↦ ContinuousMap.ext fun x ↦ ?_,fun s ↦ ContinuousMap.ext fun x ↦ ?_⟩,
      fun t s hs ↦ ContinuousMap.ext fun x ↦ ?_⟩⟩
    · exact DFunLike.congr_fun (H.apply_zero x) s
    · exact DFunLike.congr_fun (H.apply_one x) s
    · exact ((H (t,x)).property s hs).trans ((F x).property s hs).symm
end Loops
end MGa
end
noncomputable section
namespace MGa
open Set Function
open scoped Topology unitInterval
variable {X Y Z: Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {z: Z}
lemma cont_select {ι: Type} [Finite ι] (f: ι → C(X,Y)) (p: X → ι)
    (h: ∀ x,(∀ i,f i x = f (p x) x) ∨ ∀ᶠ y in 𝓝 x,p y = p x):
    Continuous fun x ↦ f (p x) x:=by
  rw [continuous_iff_continuousAt]
  intro x
  rcases h x with hx | hx
  · rw [continuousAt_def]
    intro U hU
    have he: ∀ᶠ y in 𝓝 x,∀ i,f i y ∈ U:=by
      rw [Filter.eventually_all]
      intro i
      exact (f i).continuous.continuousAt.preimage_mem_nhds ((hx i).symm ▸ hU)
    exact he.mono fun y hy ↦ hy (p y)
  · exact (f (p x)).continuous.continuousAt.congr (hx.mono fun y hy ↦ by
      change f (p x) y = f (p y) y
      rw [hy])
def stretch (a t: I) (s: Square): Square:=
  update s 0 (projIcc (0:ℝ) 1 zero_le_one (s 0 + (t:ℝ)*((s 0: ℝ) - a)))
lemma continuous_stretch (a: I): Continuous fun p: I × Square ↦ stretch a p.1 p.2:=
  continuous_snd.update 0 (continuous_projIcc.comp (by fun_prop))
lemma stretch_edge (a t: I) (s: Square) (h: s ∈ Cube.boundary (Fin 2)):
    stretch a t s ∈ Cube.boundary (Fin 2):=by
  obtain ⟨i,hi⟩:=h
  use i
  by_cases he: i = 0
  · subst i
    simp only [stretch,update_self]
    rcases hi with h | h
    · left
      rw [h,show ((0:I):ℝ) = 0 from rfl,projIcc_of_le_left _ (by
        have:=mul_nonneg t.2.1 a.2.1
        linarith)]
      rfl
    · right
      rw [h,show ((1:I):ℝ) = 1 from rfl,projIcc_of_right_le _ (by
        have:=mul_nonneg t.2.1 (sub_nonneg.mpr a.2.2)
        linarith)]
      rfl
  · simpa only [stretch,update_of_ne he] using hi
lemma stretch_zero (a: I) (s: Square): stretch a 0 s = s:=by
  simp only [stretch,show ((0:I):ℝ) = 0 from rfl,zero_mul,add_zero,projIcc_of_mem _ (s 0).2]
  exact update_eq_self 0 s
def slow (F: C(X,DL z)) (a: I): C(I × X,DL z):=by
  let u: C((I × X) × Square,Z):=
    ⟨fun p ↦ F p.1.2 (stretch a p.1.1 p.2),
      by
        have u: Continuous (fun p: (I × X) × Square ↦ stretch a p.1.1 p.2):=
          (continuous_stretch a).comp (continuous_fst.fst.prodMk continuous_snd)
        fun_prop⟩
  exact ⟨fun p ↦ ⟨u.curry p,fun s hs ↦ (F p.2).property _ (stretch_edge _ _ _ hs)⟩,
    u.curry.continuous.subtype_mk _⟩
lemma slow_zero (F: C(X,DL z)) (a: I) (x: X): slow F a (0,x) = F x:=by
  apply GenLoop.ext
  intro s
  change F x (stretch a 0 s) = _
  rw [stretch_zero]
lemma slow_const (F: C(X,DL z)) (x: X) (h: F x = GenLoop.const) (a t: I):
    slow F a (t,x) = GenLoop.const:=by
  apply GenLoop.ext
  intro s
  change F x (stretch a t s) = _
  rw [h]
  rfl
lemma slow_left (F: C(X,DL z)) (x: X):
    slow F 0 (1,x) = GenLoop.transAt 0 (F x) GenLoop.const:=by
  apply GenLoop.ext
  intro s
  change F x (stretch 0 1 s) = _
  simp only [stretch,GenLoop.transAt,GenLoop.coe_copy,show ((1:I):ℝ) = 1 from rfl,
    show ((0:I):ℝ) = 0 from rfl,one_mul,sub_zero,← two_mul]
  split
  · rfl
  · next h =>
      rw [projIcc_of_right_le _ (by linarith)]
      exact (F x).property _ ⟨0,Or.inr (update_self _ _ _)⟩
lemma slow_right (F: C(X,DL z)) (x: X):
    slow F 1 (1,x) = GenLoop.transAt 0 GenLoop.const (F x):=by
  apply GenLoop.ext
  intro s
  change F x (stretch 1 1 s) = _
  simp only [stretch,GenLoop.transAt,GenLoop.coe_copy,show ((1:I):ℝ) = 1 from rfl,one_mul,
    ← add_sub_assoc,← two_mul]
  split
  · next h =>
      rw [projIcc_of_le_left _ (by linarith)]
      exact (F x).property _ ⟨0,Or.inl (update_self _ _ _)⟩
  · rfl
lemma cloop_disjoint [LocallyCompactSpace X] [T2Space Z] {F G H: C(X,DL z)}
    (h: ∀ x,(H x = F x ∧ G x = GenLoop.const) ∨ (H x = G x ∧ F x = GenLoop.const)):
    cloop H = cloop F + cloop G:=by
  classical
  rw [← cloop_add,cloop_eq]
  let s: Set (I × X):={p | G p.2 = GenLoop.const}
  let t: Set (I × X):={p | F p.2 = GenLoop.const}
  have hs: IsClosed s:=isClosed_eq (G.continuous.comp continuous_snd) continuous_const
  have ht: IsClosed t:=isClosed_eq (F.continuous.comp continuous_snd) continuous_const
  have hu: s ∪ t = univ:=eq_univ_of_forall fun p ↦
    (h p.2).imp (fun u ↦ u.2) (fun u ↦ u.2)
  let u:=s.piecewise (slow H 0) (slow H 1)
  have he: EqOn u (slow H 0) s:=fun _ hp ↦ piecewise_eq_of_mem _ _ _ hp
  have hd: EqOn u (slow H 1) t:=by
    rintro ⟨v,x⟩ hx
    by_cases hg: (v,x) ∈ s
    · have h0: H x = GenLoop.const:=
        (h x).elim (fun k ↦ k.1.trans hx) (fun k ↦ k.1.trans hg)
      rw [he hg,slow_const H _ h0,slow_const H _ h0]
    · exact piecewise_eq_of_notMem _ _ _ hg
  have hc: Continuous u:=by
    rw [← continuousOn_univ,← hu]
    exact ((slow H 0).continuous.continuousOn.congr he).union_of_isClosed
      ((slow H 1).continuous.continuousOn.congr hd) hs ht
  refine ⟨⟨⟨_,hc⟩,?_,?_⟩⟩
  · intro x
    change u (0,x) = H x
    rcases h x with ha|ha
    · exact (he (x:=(0,x)) ha.2).trans (slow_zero _ _ _)
    · exact (hd (x:=(0,x)) ha.2).trans (slow_zero _ _ _)
  · intro x
    change u (1,x) = GenLoop.transAt 0 (F x) (G x)
    rcases h x with ha|ha
    · rw [he (x:=(1,x)) ha.2,slow_left,ha.1,ha.2]
    · rw [hd (x:=(1,x)) ha.2,slow_right,ha.1,ha.2]
variable {ι: Type} {B: Set X} {p: X → ι}
def Varies (p: X → ι) (B: Set X): Prop:=
  ∀ x,x ∉ B → ∀ᶠ y in 𝓝 x,p y = p x
lemma Varies.cont [Finite ι] (hp: Varies p B)
    (f: ι → C(X,Y)) (hB: ∀ x ∈ B,∀ i j,f i x = f j x):
    Continuous fun x ↦ f (p x) x:=by
  apply cont_select
  intro x
  by_cases hx: x ∈ B
  · exact Or.inl fun i ↦ hB x hx i _
  · exact Or.inr (hp x hx)
section Split
variable [Fintype ι] [DecidableEq ι] [LocallyCompactSpace X] [T2Space Z]
def portion (hp: Varies p B) (F: C(X,DL z)) (hF: ∀ x ∈ B,F x = GenLoop.const)
    (s: Finset ι): C(X,DL z):=
  ⟨fun x ↦ if p x ∈ s then F x else GenLoop.const,by
    convert hp.cont (fun i ↦ if i ∈ s then F else dzero X z) (by
      intro x hx i j
      split_ifs <;> simp [dzero,hF x hx]) using 1
    ext x
    split_ifs <;> rfl⟩
lemma portion_sum (hp: Varies p B) (F: C(X,DL z)) (hF: ∀ x ∈ B,F x = GenLoop.const)
    (s: Finset ι): cloop (portion hp F hF s) = ∑ i ∈ s,cloop (portion hp F hF {i}):=by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,← cloop_zero (X:=X) (z:=z)]
    congr 1
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,← ih]
    apply cloop_disjoint
    intro x
    by_cases h: p x = i
    · left
      simp [portion,h,hi]
    · right
      simp [portion,h]
lemma cloop_split (hp: Varies p B) (F: C(X,DL z)) (hF: ∀ x ∈ B,F x = GenLoop.const):
    cloop F = ∑ i,cloop (portion hp F hF {i}):=by
  rw [← portion_sum]
  congr 1
  ext x
  simp [portion]
end Split
lemma cloop_rotate_zero [LocallyCompactSpace X] [T2Space Z] [Fintype ι]
    {perm: X → Equiv.Perm ι} (hp: Varies perm B)
    (F G: ι → C(X,DL z)) (hF: ∀ i,∀ x ∈ B,F i x = GenLoop.const)
    (he: ∀ i x,G i x = F (perm x i) x): ∑ i,cloop (G i) = ∑ i,cloop (F i):=by
  classical
  have hG (i) (x) (hx: x ∈ B): G i x = GenLoop.const:=(he _ _).trans (hF _ _ hx)
  calc
    _ = ∑ i,∑ p,cloop (portion hp (G i) (hG i) {p}):=
      Finset.sum_congr rfl fun i _ ↦ cloop_split _ _ _
    _ = ∑ i,∑ p,cloop (portion hp (F i) (hF i) {p}):=by
      rw [Finset.sum_comm,Finset.sum_comm (f:=fun i p ↦ cloop (portion hp (F i) (hF i) {p}))]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Equiv.sum_comp p (fun i ↦ cloop (portion hp (F i) (hF i) {p}))]
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      apply ContinuousMap.ext
      intro x
      by_cases hx: perm x = p <;> simp [portion,he,hx]
    _ = _:=Finset.sum_congr rfl fun i _ ↦ (cloop_split _ _ _).symm
end MGa
end
noncomputable section
namespace MGa
open Set Function
open scoped Topology unitInterval
variable {X Y Z: Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {z: Z} {ι: Type}
lemma cloop_pre [LocallyCompactSpace X] [LocallyCompactSpace Y] {F G: C(X,DL z)}
    (h: cloop F = cloop G) (f: C(Y,X)): cloop (F.comp f) = cloop (G.comp f):=
  cloop_eq.mpr ((cloop_eq.mp h).comp (ContinuousMap.Homotopic.refl f))
def dlist (F: ι → C(X,DL z)): List ι → C(X,DL z)
  | [] => dzero X z
  | i::l => dadd (F i) (dlist F l)
lemma dlist_point {F: ι → C(X,DL z)} {G: ι → C(Y,DL z)} {x: X} {y: Y}
    (h: ∀ i,F i x = G i y) (l: List ι): dlist F l x = dlist G l y:=by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change GenLoop.transAt 0 (F i x) (dlist F l x) = GenLoop.transAt 0 (G i y) (dlist G l y)
    rw [ih,h]
def dsum [Fintype ι] (F: ι → C(X,DL z)):=dlist F Finset.univ.toList
lemma dsum_point [Fintype ι] {F: ι → C(X,DL z)} {G: ι → C(Y,DL z)} {x: X} {y: Y}
    (h: ∀ i,F i x = G i y): dsum F x = dsum G y:=dlist_point h _
lemma dsum_comp [Fintype ι] (F: ι → C(X,DL z)) (f: C(Y,X)):
    (dsum F).comp f = dsum (fun i ↦ (F i).comp f):=
  ContinuousMap.ext fun x ↦ dsum_point fun _ ↦ rfl
@[simp] lemma cloop_dsum [Fintype ι] (F: ι → C(X,DL z)):
    cloop (dsum F) = ∑ i,cloop (F i):=by
  have h (l: List ι): cloop (dlist F l) = (l.map (fun i ↦ cloop (F i))).sum:=by
    induction l with
    | nil => simp [dlist]
    | cons _ _ ih => simp [dlist,ih]
  classical
  rw [dsum,h,← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]
section
variable [CompactSpace X] [T2Space X] [T2Space Y] [TietzeExtension.{0,0} Y]
  {O: Set Y} {o: O} {B: Set X}
lemma move_family (hO: IsOpen O) (hB: IsClosed B) (i₀: ι)
    (F: ι → C(X,DL o)) (hF: ∀ x ∈ B,∀ i j,F i x = F j x):
    ∃ v: ι → C(I × X,DL o),
      (∀ i x,v i (0,x) = dadd (dneg (F i₀)) (F i) x) ∧
      (∀ t x,x ∈ B → ∀ i j,v i (t,x) = v j (t,x)) ∧
      ∀ i x,x ∈ B → v i (1,x) = GenLoop.const:=by
  have hc: cloop (dadd (dneg (F i₀)) (F i₀)) = cloop (dzero X o):=by simp
  obtain ⟨H⟩:=cloop_eq.mp hc
  let u: C(I × B,DL o):=⟨fun p ↦ H (p.1,p.2.val),by fun_prop⟩
  have h (i) (x: B): u (0,x) = dadd (dneg (F i₀)) (F i) x:=by
    change H (0,x.val) = _
    rw [H.apply_zero]
    exact congrArg (GenLoop.transAt 0 (dneg (F i₀) x)) (hF x x.property _ _)
  choose v hv hv' using fun i ↦ loop_extend hO hB _ u (h i)
  exact ⟨v,hv,fun t x hx i j ↦ (hv' i t ⟨x,hx⟩).trans (hv' j t ⟨x,hx⟩).symm,
    fun i x hx ↦ (hv' i 1 ⟨x,hx⟩).trans (H.apply_one x)⟩
lemma cloop_rotate [Fintype ι] [Nonempty ι] (hO: IsOpen O) (hB: IsClosed B)
    {perm: X → Equiv.Perm ι} (hp: Varies perm B) (F G: ι → C(X,DL o))
    (hF: ∀ x ∈ B,∀ i j,F i x = F j x) (he: ∀ i x,G i x = F (perm x i) x):
    ∑ i,cloop (G i) = ∑ i,cloop (F i):=by
  classical
  let a: ι:=Classical.arbitrary ι
  obtain ⟨v,h0,hv,h1⟩:=move_family hO hB a F hF
  have ht: Varies (fun p: I × X ↦ perm p.2) (Prod.snd ⁻¹' B):=
    fun x hx ↦ continuous_snd.continuousAt.eventually (hp x.2 hx)
  let w: ι → C(I × X,DL o):=fun i ↦
    ⟨fun p ↦ v (perm p.2 i) p,ht.cont (fun g ↦ v (g i)) (fun p hx _ _ ↦ hv _ _ hx _ _)⟩
  let r: C(X,I × X):=⟨fun x ↦ (1,x),by fun_prop⟩
  have ha (i): cloop ((v i).comp r) = -cloop (F a) + cloop (F i):=by
    rw [← cloop_neg,← cloop_add]
    exact cloop_eq.mpr (ContinuousMap.Homotopic.symm ⟨⟨v i,h0 i,fun _ ↦ rfl⟩⟩)
  have hb (i): cloop ((w i).comp r) = -cloop (F a) + cloop (G i):=by
    rw [← cloop_neg,← cloop_add]
    refine cloop_eq.mpr (ContinuousMap.Homotopic.symm ⟨⟨w i,?_,fun _ ↦ rfl⟩⟩)
    intro x
    change v (perm x i) (0,x) = _
    rw [h0]
    exact congrArg (GenLoop.transAt 0 (dneg (F a) x)) (he i x).symm
  have h:=cloop_rotate_zero hp (fun i ↦ (v i).comp r) (fun i ↦ (w i).comp r) h1
    (fun _ _ ↦ rfl)
  simp only [ha,hb,Finset.sum_add_distrib,add_right_inj] at h
  exact h
end
section
variable [CompactSpace X] [T2Space X] [T2Space Y] [TietzeExtension.{0,0} Y]
  {O: Set Y} {o: O} [Group ι] [Fintype ι]
def ClassInv (r: ι → C(X,X)) (F: C(X,DL o)): Prop:=
  ∀ g,cloop (F.comp (r g)) = cloop F
def PointInv (r: ι → C(X,X)) (F: C(X,DL o)) (B: Set X): Prop:=
  ∀ x ∈ B,∀ g,F (r g x) = F x
lemma level_step (hO: IsOpen O) (r: ι → C(X,X))
    (hr: ∀ g h x,r (g * h) x = r g (r h x))
    (F: C(X,DL o)) (hF: ClassInv r F)
    {B S: Set X} (hB: IsClosed B) (hS: IsClosed S) (hs: ∀ x ∈ S,∀ g,r g x ∈ S)
    (hb: PointInv r F B) (p: X → ι)
    (hp: Varies (fun x: S ↦ p x) (Subtype.val ⁻¹' B))
    (he: ∀ x ∈ S,∀ g,r (p (r g x)) (r g x) = r (p x) x):
    ∃ H: C(X,DL o),cloop H = Fintype.card ι • cloop F ∧ ClassInv r H ∧ PointInv r H S:=by
  classical
  have: CompactSpace S:=isCompact_iff_compactSpace.mp hS.isCompact
  let incl: C(S,X):=⟨Subtype.val,continuous_subtype_val⟩
  let A:=dsum fun i ↦ F.comp (r i)
  let U:=fun i ↦ (F.comp (r i)).comp incl
  have hu (x: S) (hx: x.val ∈ B) (i j: ι): U i x = U j x:=
    (hb x hx _).trans (hb x hx _).symm
  let V: ι → C(S,DL o):=fun i ↦
    ⟨fun x ↦ U (i * p x) x,hp.cont (fun g ↦ U (i * g)) (fun x hx _ _ ↦ hu x hx _ _)⟩
  have hperm: Varies (fun x: S ↦ Equiv.mulRight (p x)) (Subtype.val ⁻¹' B):=
    fun x hx ↦ (hp x hx).mono fun y hy ↦ congrArg Equiv.mulRight hy
  have hv: cloop (A.comp incl) = cloop (dsum V):=by
    unfold A
    rw [dsum_comp,cloop_dsum,cloop_dsum]
    exact (cloop_rotate hO (hB.preimage continuous_subtype_val) hperm U V hu
      (fun _ _ ↦ rfl)).symm
  obtain ⟨L⟩:=cloop_eq.mp hv
  obtain ⟨w,h0,h1⟩:=loop_extend hO hS A L.toContinuousMap L.apply_zero
  let H: C(X,DL o):=⟨fun x ↦ w (1,x),by fun_prop⟩
  have ha: cloop H = cloop A:=
    cloop_eq.mpr (ContinuousMap.Homotopic.symm ⟨⟨w,h0,fun _ ↦ rfl⟩⟩)
  have hal: cloop A = Fintype.card ι • cloop F:=by
    unfold ClassInv at hF
    simp [A,hF]
  have hd (x) (hx: x ∈ S): H x = dsum V ⟨x,hx⟩:=(h1 1 ⟨x,hx⟩).trans (L.apply_one _)
  refine ⟨H,ha.trans hal,fun g ↦ ?_,fun x hx g ↦ ?_⟩
  · rw [cloop_pre ha (r g),ha,hal]
    dsimp [A]
    rw [dsum_comp,cloop_dsum]
    have hh (i): cloop ((F.comp (r i)).comp (r g)) = cloop F:=
      (cloop_pre (hF i) (r g)).trans (hF g)
    simp only [hh,Finset.sum_const,Finset.card_univ]
  · rw [hd _ (hs x hx g),hd x hx]
    apply dsum_point
    intro i
    change F (r (i * p (r g x)) (r g x)) = F (r (i * p x) x)
    rw [hr,hr,he x hx]
lemma level_all (hO: IsOpen O) (r: ι → C(X,X))
    (hr: ∀ g h x,r (g * h) x = r g (r h x)) (F: C(X,DL o)) (hF: ClassInv r F)
    (S: ℕ → Set X) (hS: ∀ n,IsClosed (S n)) (h0: S 0 = ∅)
    (hs: ∀ n x,x ∈ S n → ∀ g,r g x ∈ S n) (p: X → ι)
    (hp: ∀ n,Varies (fun x: S (n+1) ↦ p x) (Subtype.val ⁻¹' S n))
    (he: ∀ x g,r (p (r g x)) (r g x) = r (p x) x) (n: ℕ):
    ∃ H: C(X,DL o),cloop H = Fintype.card ι ^ n • cloop F ∧ ClassInv r H ∧
      PointInv r H (S n):=by
  induction n with
  | zero => exact ⟨F,by simp,hF,by simp [PointInv,h0]⟩
  | succ n ih =>
    obtain ⟨G,hg,hg',hb⟩:=ih
    obtain ⟨H,hH,hi,hi'⟩:=
      level_step hO r hr G hg' (hS n) (hS (n+1)) (hs (n+1)) hb p (hp n)
        (fun x _ ↦ he x)
    exact ⟨H,by rw [hH,hg,← mul_smul,pow_succ'],hi,hi'⟩
end
end MGa
end
noncomputable section
namespace MGa
open Set Function
open scoped Topology unitInterval
variable {X Y: Type} [TopologicalSpace X] [TopologicalSpace Y]
  {ι G: Type} [Group G] [Fintype G] [Fintype ι]
section
variable [LinearOrder ι] (r: G → C(X,X)) (f: X → ι → ℝ)
def cmp (x: X): Finset (G × G × ι):=
  Finset.univ.filter fun i ↦ f (r i.1 x) i.2.2 < f (r i.2.1 x) i.2.2
lemma cmp_mem (x: X) (g h: G) (i: ι):
    (g,h,i) ∈ cmp r f x ↔ f (r g x) i < f (r h x) i:=by simp [cmp]
lemma cmp_near (hf: Continuous f) (x: X): ∀ᶠ y in 𝓝 x,cmp r f x ⊆ cmp r f y:=by
  suffices ∀ᶠ y in 𝓝 x,∀ i ∈ cmp r f x,i ∈ cmp r f y from this.mono fun y hy _ ↦ hy _
  rw [Finset.eventually_all]
  rintro ⟨g,h,i⟩ hi
  simp_rw [cmp_mem] at hi ⊢
  exact ((continuous_apply _ |>.comp (hf.comp (r g).continuous)).continuousAt).eventually_lt
    ((continuous_apply _ |>.comp (hf.comp (r h).continuous)).continuousAt) hi
def layer (n: ℕ): Set X:={x | (cmp r f x).card < n}
lemma layer_closed (hf: Continuous f) (n: ℕ): IsClosed (layer r f n):=by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro x hx
  exact (cmp_near r f hf x).mono fun y hy he ↦ hx (lt_of_le_of_lt (Finset.card_le_card hy) he)
lemma layer_inv (hr: ∀ g h x,r (g*h) x = r g (r h x))
    (n: ℕ) (x: X) (hx: x ∈ layer r f n) (a: G): r a x ∈ layer r f n:=by
  refine lt_of_le_of_lt (Finset.card_le_card_of_injOn
    (Equiv.prodCongr (Equiv.mulRight a) (Equiv.prodCongr (Equiv.mulRight a)
      (Equiv.refl ι))) ?_ (Equiv.injective _).injOn) hx
  rintro ⟨g,h,i⟩ hi
  change (g*a,h*a,i) ∈ cmp r f x
  change (g,h,i) ∈ cmp r f (r a x) at hi
  rwa [cmp_mem,hr,hr,← cmp_mem]
def best (x: X): Set G:=
  {g | ∀ h,toLex (f (r g x)) ≤ toLex (f (r h x))}
lemma best_ne (x: X): (best r f x).Nonempty:=by
  obtain ⟨g,_,hg⟩:=Finset.exists_min_image Finset.univ (fun h ↦ toLex (f (r h x)))
    Finset.univ_nonempty
  exact ⟨g,fun h ↦ hg h (Finset.mem_univ h)⟩
def rep (x: X): G:=(best_ne r f x).some
lemma rep_orbit (hf: Injective f) (hr: ∀ g h x,r (g*h) x = r g (r h x))
    (x: X) (g: G): r (rep r f (r g x)) (r g x) = r (rep r f x) x:=by
  apply hf
  apply toLex.injective
  apply le_antisymm
  · have h:=(best_ne r f (r g x)).some_mem (rep r f x * g⁻¹)
    rwa [← hr (rep r f x * g⁻¹) g x,inv_mul_cancel_right] at h
  · rw [← hr]
    exact (best_ne r f x).some_mem _
lemma rep_congr {x y: X} (h: cmp r f x = cmp r f y): rep r f x = rep r f y:=by
  have hc (g k: G) (i: ι): f (r g x) i < f (r k x) i ↔ f (r g y) i < f (r k y) i:=by
    rw [← cmp_mem,← cmp_mem,h]
  have hd (g k: G) (i: ι): f (r g x) i = f (r k x) i ↔ f (r g y) i = f (r k y) i:=by
    simp only [le_antisymm_iff,← not_lt,hc]
  have he: best r f x = best r f y:=by
    ext g
    change (∀ k,toLex (f (r g x)) ≤ toLex (f (r k x))) ↔ ∀ k,_ ≤ toLex (f (r k y))
    apply forall_congr'
    intro k
    rw [← not_lt,← not_lt]
    apply not_congr
    change (∃ i,(∀ j,j < i → f (r k x) j = f (r g x) j) ∧ f (r k x) i < f (r g x) i) ↔
      (∃ i,(∀ j,j < i → f (r k y) j = f (r g y) j) ∧ f (r k y) i < f (r g y) i)
    simp_rw [hd,hc]
  suffices ∀ {a b: Set G} (ha: a.Nonempty) (hb: b.Nonempty),a = b → ha.some = hb.some from
    this (best_ne r f x) (best_ne r f y) he
  rintro a _ ha hb rfl
  rfl
lemma rep_varies (hf: Continuous f) (n: ℕ):
    Varies (fun x: layer r f (n+1) ↦ rep r f x) (Subtype.val ⁻¹' layer r f n):=by
  intro x hx
  have ht:=continuous_subtype_val.continuousAt (x:=x)
  filter_upwards [ht.eventually (cmp_near r f hf x)] with y hy
  apply rep_congr
  symm
  apply Finset.eq_of_subset_of_card_le hy
  change ¬(cmp r f x).card < n at hx
  exact le_trans (Nat.le_of_lt_succ y.property) (not_lt.mp hx)
end
section
variable [CompactSpace X] [T2Space X] [T2Space Y] [TietzeExtension.{0,0} Y]
  {O: Set Y} {o: O}
theorem transfer (hO: IsOpen O) (r: G → C(X,X))
    (hr: ∀ g h x,r (g*h) x = r g (r h x))
    (f: X → ι → ℝ) (hf: Continuous f) (hi: Injective f)
    (F: C(X,DL o)) (hF: ClassInv r F):
    ∃ m: ℕ,0 < m ∧ ∃ H: C(X,DL o),cloop H = m • cloop F ∧
      ∀ x g,H (r g x) = H x:=by
  letI: LinearOrder ι:=LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  obtain ⟨H,he,_,hh⟩:=level_all hO r hr F hF (layer r f) (layer_closed r f hf)
    (by simp [layer]) (layer_inv r f hr) (rep r f) (rep_varies r f hf)
    (rep_orbit r f hi hr) (Fintype.card (G × G × ι)+1)
  exact ⟨_,pow_pos Fintype.card_pos _,H,he,fun x ↦ hh x (Nat.lt_succ_of_le
    (Finset.card_le_univ _))⟩
variable {A: Type} [TopologicalSpace A] [T2Space A] [CompactSpace A] {J: Type} [Fintype J]
def permArg (A: Type) [TopologicalSpace A] (perm: Equiv.Perm J): C(J → A,J → A):=
  ⟨fun f i ↦ f (perm.symm i),by fun_prop⟩
def flat (U: C(A,DL o)) (J: Type) [Fintype J]: C(J → A,DL o):=
  dsum fun i ↦ U.comp ⟨fun f ↦ f i,continuous_apply i⟩
lemma flat_inv (U: C(A,DL o)): ClassInv (permArg A) (flat U J):=by
  intro g
  unfold flat
  rw [dsum_comp,cloop_dsum,cloop_dsum]
  exact Equiv.sum_comp g.symm
    (fun i ↦ cloop (U.comp (⟨fun f: J → A ↦ f i,continuous_apply i⟩)))
lemma cloop_mul_pre {T: Type} [TopologicalSpace T] [LocallyCompactSpace T]
    {F H: C(T,DL o)} {m: ℕ} (h: cloop H = m • cloop F) (g: C(X,T)):
    cloop (H.comp g) = m • cloop (F.comp g):=by
  have e: cloop H = cloop (dsum (fun _: Fin m ↦ F)):=by simp [h]
  rw [cloop_pre e g,dsum_comp,cloop_dsum]
  simp
theorem cloop_perm (hO: IsOpen O) (f: A → ι → ℝ) (hf: Continuous f) (hi: Injective f)
    (U: C(A,DL o)) (a b: J → C(X,A))
    (h: ∀ x,∃ perm: Equiv.Perm J,∀ i,a i x = b (perm i) x):
    ∃ m: ℕ,0 < m ∧ m • (∑ i,cloop (U.comp (a i))) = m • ∑ i,cloop (U.comp (b i)):=by
  classical
  let V: (J → A) → (J × ι) → ℝ:=fun g p ↦ f (g p.1) p.2
  have hv: Continuous V:=by
    exact continuous_pi fun p ↦ (continuous_apply _).comp (hf.comp (continuous_apply _))
  have hv': Injective V:=fun _ _ e ↦ funext fun j ↦ hi (funext fun i ↦ congrFun e (j,i))
  have hr: ∀ g h: Equiv.Perm J,∀ x,permArg A (g*h) x = permArg A g (permArg A h x):=
    fun _ _ _ ↦ rfl
  obtain ⟨m,hm,H,hH,hp⟩:=transfer hO (permArg A) hr V hv hv' (flat U J) (flat_inv U)
  let t: (J → C(X,A)) → C(X,J → A):=fun d ↦
    ⟨fun x i ↦ d i x,continuous_pi fun i ↦ (d i).continuous⟩
  have hh: H.comp (t a) = H.comp (t b):=by
    ext1 x
    obtain ⟨perm,hperm⟩:=h x
    have hx: t a x = permArg A perm.symm (t b x):=funext hperm
    exact (congrArg H hx).trans (hp _ _)
  have aux (d): cloop (H.comp (t d)) = m • ∑ i,cloop (U.comp (d i)):=by
    rw [cloop_mul_pre hH,flat,dsum_comp,cloop_dsum]
    rfl
  exact ⟨m,hm,by rw [← aux,← aux,hh]⟩
end
end MGa
end
noncomputable section
namespace MGa
open Set Function
open scoped Topology unitInterval
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8824649b30c0d17088b5efd16199a0f5dfe11be3/reductions/mo-515645.R1.lean#L184-L194 (via LTS Wiki)
open Finset in
lemma exists_perm_of_fiber_count_eq {D K: Type*} [Fintype D] [DecidableEq K]
    {f h: D → K}
    (hs: ∀ j,(univ.filter fun i => f i = j).card = (univ.filter fun i => h i = j).card):
    ∃ e: Equiv.Perm D,∀ i,f (e i) = h i:=by
  classical
  let es (j: K): {i // h i = j} ≃ {i // f i = j}:=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_subtype] using (hs j).symm)
  refine ⟨(Equiv.sigmaFiberEquiv h).symm.trans
    ((Equiv.sigmaCongrRight es).trans (Equiv.sigmaFiberEquiv f)),?_⟩
  intro i
  exact (es (h i) ⟨i,rfl⟩).2
variable {X Y A: Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace A]
  [CompactSpace X] [T2Space X] [T2Space Y] [TietzeExtension.{0,0} Y]
  {O: Set Y} {o: O} [T2Space A] [CompactSpace A]
  {ι J K: Type} [Fintype ι] [Fintype J] [Fintype K]
omit [TopologicalSpace A] [T2Space A] [CompactSpace A] in
lemma perm_by_sum (a b: J → A) (z: A)
    (h: ∀ q: A → ℤ,q z = 0 → ∑ i,q (a i) = ∑ i,q (b i)):
    ∃ perm: Equiv.Perm J,∀ i,a i = b (perm i):=by
  classical
  suffices ∀ u: A,(Finset.univ.filter fun i ↦ b i = u).card =
      (Finset.univ.filter fun i ↦ a i = u).card by
    obtain ⟨e,he⟩:=exists_perm_of_fiber_count_eq this
    exact ⟨e,fun i ↦ (he i).symm⟩
  intro u
  let e:=fun x: A ↦ if x = u then (1: ℤ) else 0
  have he:=h (fun x ↦ e x - e z) (sub_self _)
  simp only [Finset.sum_sub_distrib,sub_left_inj,e,Finset.sum_boole] at he
  exact_mod_cast he.symm
lemma repeat_sum {T B: Type} [AddCommMonoid B] (w: J → ℕ) (a: J → T) (q: T → B):
    ∑ i: (Σ j,Fin (w j)),q (a i.1) = ∑ j,w j • q (a j):=by
  rw [Fintype.sum_sigma]
  simp
theorem cloop_weighted (hO: IsOpen O) (f: A → ι → ℝ) (hf: Continuous f) (hi: Injective f)
    (U: C(A,DL o)) (z: A) (hz: U z = GenLoop.const)
    (a: J → C(X,A)) (b: K → C(X,A)) (v: J → ℕ) (w: K → ℕ)
    (h: ∀ x,∀ q: A → ℤ,q z = 0 →
      ∑ i,v i • q (a i x) = ∑ i,w i • q (b i x)):
    ∃ m: ℕ,0 < m ∧ m • (∑ i,v i • cloop (U.comp (a i))) =
      m • ∑ i,w i • cloop (U.comp (b i)):=by
  let L:=(Σ j,Fin (v j)) ⊕ (Σ k,Fin (w k))
  let c:=ContinuousMap.const X z
  let l: L → C(X,A):=Sum.elim (fun i ↦ a i.1) (fun _ ↦ c)
  let r: L → C(X,A):=Sum.elim (fun _ ↦ c) (fun i ↦ b i.1)
  have hl {B: Type} [AddCommMonoid B] (q: C(X,A) → B) (hc: q c = 0):
      ∑ i,q (l i) = ∑ i,v i • q (a i):=by
    simp only [l,L,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,hc,Finset.sum_const_zero,
      add_zero]
    exact repeat_sum v a q
  have hr {B: Type} [AddCommMonoid B] (q: C(X,A) → B) (hc: q c = 0):
      ∑ i,q (r i) = ∑ i,w i • q (b i):=by
    simp only [r,L,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,hc,Finset.sum_const_zero,
      zero_add]
    exact repeat_sum w b q
  obtain ⟨m,hm,he⟩:=cloop_perm hO f hf hi U l r (by
    intro x
    apply perm_by_sum (fun i ↦ l i x) (fun i ↦ r i x) z
    intro q hq
    exact (hl (fun g ↦ q (g x)) hq).trans ((h x q hq).trans (hr (fun g ↦ q (g x)) hq).symm))
  have hc: cloop (U.comp c) = 0:=by
    rw [show U.comp c = dzero X o from ContinuousMap.ext (fun _ ↦ hz),cloop_zero]
  refine ⟨m,hm,?_⟩
  rwa [hl (fun g ↦ cloop (U.comp g)) hc,hr (fun g ↦ cloop (U.comp g)) hc] at he
theorem cloop_transfer (hO: IsOpen O) (f: A → ι → ℝ) (hf: Continuous f) (hi: Injective f)
    (U: C(A,DL o)) (z: A) (hz: U z = GenLoop.const)
    (a: J → C(X,A)) (b: C(X,A)) (v w: J → ℕ) {m: ℕ} (hm: 0 < m)
    (h: ∀ x,∀ q: A → ℤ,q z = 0 →
      ∑ i,v i • q (a i x) = (∑ i,w i • q (a i x)) + m • q (b x))
    (ha: ∀ i,cloop (U.comp (a i)) = 0):
    ∃ r: ℕ,0 < r ∧ r • cloop (U.comp b) = 0:=by
  let B: Option J → C(X,A):=fun i ↦ i.elim b a
  let W: Option J → ℕ:=fun i ↦ i.elim m w
  obtain ⟨k,hk,he⟩:=cloop_weighted hO f hf hi U z hz a B v W (by
    intro x q hq
    rw [Fintype.sum_option,add_comm,h x q hq]
    rfl)
  refine ⟨k*m,Nat.mul_pos hk hm,?_⟩
  rw [Fintype.sum_option] at he
  simp only [B,W,Option.elim_none,Option.elim_some,ha,smul_zero,Finset.sum_const_zero,
    add_zero] at he
  rw [mul_smul]
  exact he.symm
abbrev Simplex (V: Type) [Fintype V]:=↥(stdSimplex ℝ V)
variable {V T: Type} [Fintype V] [Fintype T] {n: ℕ}
omit [CompactSpace X] [T2Space X] in
lemma simplex_hom (s: C(X,Simplex V)) (v: V) [DecidableEq V]:
    s.Homotopic (ContinuousMap.const X (stdSimplex.vertex v)):=by
  let u: Simplex V:=stdSimplex.vertex v
  let p:=fun x: I × X ↦ (1-(x.1: ℝ)) • (s x.2).val + (x.1: ℝ) • u.val
  have hp (x): p x ∈ stdSimplex ℝ V:=
    convex_stdSimplex ℝ V (s x.2).property u.property
      (sub_nonneg.mpr x.1.property.2) x.1.property.1 (sub_add_cancel _ _)
  refine ⟨⟨⟨fun x ↦ ⟨p x,hp x⟩,Continuous.subtype_mk (by unfold p; fun_prop) _⟩,
    fun x ↦ Subtype.ext ?_,fun x ↦ Subtype.ext ?_⟩⟩
  · change p (0,x) = _
    simp [p]
  · change p (1,x) = u.val
    simp [p]
omit [TietzeExtension.{0,0} Y] [T2Space Y] in
lemma cloop_simplex (s: C(X,Simplex V)) (g: V → Fin (n+1))
    (F: C(Simplex (Fin (n+1)),DL o)) (hv: ∀ i,F (stdSimplex.vertex i) = GenLoop.const):
    cloop (F.comp ⟨stdSimplex.map g ∘ s,(stdSimplex.continuous_map _).comp s.continuous⟩) =
      0:=by
  classical
  by_cases he: Nonempty V
  · obtain ⟨v⟩:=he
    let G:=F.comp (show C(Simplex V,Simplex (Fin (n+1))) from
      ⟨stdSimplex.map g,stdSimplex.continuous_map _⟩)
    change cloop (G.comp s) = _
    have hh:=cloop_eq.mpr ((ContinuousMap.Homotopic.refl G).comp (simplex_hom s v))
    rw [hh,show G.comp (ContinuousMap.const X (stdSimplex.vertex v)) = dzero X o by
      ext1 x
      change F (stdSimplex.map g (stdSimplex.vertex v)) = _
      rw [stdSimplex.map_vertex,hv]
      rfl,cloop_zero]
  · rw [← cloop_zero (X:=X) (z:=o)]
    congr 1
    ext1 x
    have: IsEmpty V:=not_nonempty_iff.mp he
    have e:=(s x).property.2
    simp at e
lemma map_missing (g: V → Fin (n+1)) (hg: ¬ Surjective g) (s: Simplex V):
    ∃ i,(stdSimplex.map g s).val i = 0:=by
  unfold Surjective at hg
  push Not at hg
  obtain ⟨i,hi⟩:=hg
  refine ⟨i,?_⟩
  change stdSimplex.map g s i = 0
  rw [stdSimplex.map_coe,FunOnFinite.linearMap_apply_apply]
  simp [hi]
variable [LinearOrder V]
open Classical in
def Approx (l: Flag V n → ℚ) (s: C(X,Simplex V)) (D: C(Simplex (Fin (n+1)),A))
    (b: C(X,A)): Prop:=
  ∀ x,∃ (T: Set V) (t: Simplex T) (g: T →o Fin (n+1)),
    stdSimplex.map Subtype.val t = s x ∧ D (stdSimplex.map g t) = b x ∧
    ∀ u,diffFlag l (onFace (OrderEmbedding.subtype _) u) = hit g u
theorem stable_hopf_aux (hO: IsOpen O) (f: A → ι → ℝ) (hf: Continuous f) (hi: Injective f)
    (U: C(A,DL o)) (z: A) (hz: U z = GenLoop.const)
    (hn: 0 < n) (l: Flag V n → ℚ) (s: C(X,Simplex V)) (D: C(Simplex (Fin (n+1)),A))
    (hD: ∀ t,(∃ i,t.val i = 0) → D t = z)
    (b: C(X,A)) (h: Approx l s D b): ∃ r: ℕ,0 < r ∧ r • cloop (U.comp b) = 0:=by
  classical
  obtain ⟨m,hm,v,w,hvw⟩:=symmetric_extension l
  let a:=fun i: Flag V n ↦ D.comp
    (show C(X,Simplex (Fin (n+1))) from ⟨stdSimplex.map (jumps i) ∘ s,
      (stdSimplex.continuous_map _).comp s.continuous⟩)
  refine cloop_transfer hO f hf hi U z hz a b v w hm ?_ ?_
  · intro x q hq
    obtain ⟨T,t,g,hs,hb,hg⟩:=h x
    let p: T ↪o V:=OrderEmbedding.subtype _
    let e:=fun u: T →o Fin (n+1) ↦ q (D (stdSimplex.map u t))
    have he (u: T →o Fin (n+1)) (hu: ¬ Surjective u): e u = 0:=by
      unfold e
      rw [hD _ (map_missing _ hu _),hq]
    have h1 (i): q (a i x) = e ((jumps i).comp p.toOrderHom):=by
      change q (D (stdSimplex.map (jumps i) (s x))) = _
      rw [← hs,stdSimplex.map_comp_apply]
      rfl
    simp_rw [h1,← hb]
    exact hvw T p g hg ℤ e he
  · intro i
    change cloop ((U.comp D).comp _) = 0
    apply cloop_simplex s (jumps i)
    intro j
    have: Nontrivial (Fin (n+1)):=Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨k,hk⟩:=exists_ne j
    rw [ContinuousMap.comp_apply,hD _ ⟨k,by
      change stdSimplex.vertex j k = (0:ℝ)
      rw [stdSimplex.vertex_coe,Pi.single_eq_of_ne hk]⟩,hz]
end MGa
end
noncomputable section
namespace MGa
open OMA.S_mo_362233 Function Set MGe MTo MSm
open scoped Topology unitInterval
variable {X V: Type} {n: ℕ}
def tone: ∀ {n: ℕ},E n → Fin (n+1)
  | 0,_ => 0
  | n+1,y => if 0 < y 0 then (tone (n:=n) (fun i ↦ y i.succ)).succ else 0
lemma tone_pos (y: E n) (i: Fin n) (h: 0 < y i): tone y ≠ i.castSucc:=by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rw [tone,if_pos h]; exact Fin.succ_ne_zero _
    | succ i =>
      rw [tone,Fin.castSucc_succ]
      split
      · exact fun he ↦ ih (fun j ↦ y j.succ) i h (Fin.succ_inj.mp he)
      · exact (Fin.succ_ne_zero _).symm
lemma tone_neg (y: E n) (i: Fin n) (h: y i < 0): tone y ≠ Fin.last n:=by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [tone]
    split
    next hp =>
      cases i using Fin.cases with
      | zero => exact (lt_asymm hp h).elim
      | succ i => exact fun he ↦ ih (fun j ↦ y j.succ) i h (Fin.succ_inj.mp he)
    next => exact (Fin.succ_ne_zero (Fin.last n)).symm
lemma at_vtx {m: ℕ} (s: OMA.S_mo_362233.Simplex X n) (f: ℕ → ℕ) (i: Fin (m+1))
    (j: Fin (n+1)) (h: f i = j): (ps s f: OMA.S_mo_362233.Simplex X m) (vtx i) =
      s (vtx j):=by
  change s (stdSimplex.map _ (stdSimplex.vertex i)) = s (stdSimplex.vertex j)
  rw [stdSimplex.map_vertex]
  exact congrArg (fun k ↦ s (stdSimplex.vertex k)) (Fin.ext (min_eq_left (by omega) |>.trans h))
lemma chi_edge (A: Set X) [DecidablePred (· ∈ A)] (s: OMA.S_mo_362233.Simplex X 1):
    δ (chi A) s = (if s (vtx 1) ∈ A then 1 else 0) - if s (vtx 0) ∈ A then 1 else 0:=by
  rw [δ_apply,Fin.sum_univ_two]
  simp only [chi,cut_apply,comp_apply]
  change _ * (A.indicator 1 (s (stdSimplex.map (0: Fin 2).succAbove
    (stdSimplex.vertex (0: Fin 1)))) * 1) + _ * (A.indicator 1
      (s (stdSimplex.map (1: Fin 2).succAbove (stdSimplex.vertex (0: Fin 1)))) * 1) = _
  rw [stdSimplex.map_vertex,stdSimplex.map_vertex]
  change 1 * (A.indicator 1 (s (vtx 1)) * 1) + _ * (A.indicator 1 (s (vtx 0)) * 1) = _
  simp [indicator,sub_eq_add_neg]
  split <;> simp_all
lemma tone_omega (F: X → E n) (s: OMA.S_mo_362233.Simplex X n)
    (h: Monotone fun i ↦ tone (F (s (vtx i)))):
    Ω F s = if ∀ i,tone (F (s (vtx i))) = i then 1 else 0:=by
  classical
  induction n with
  | zero =>
    rw [if_pos (fun i ↦ Fin.ext (by omega))]
    rfl
  | succ n ih =>
    let y:=fun i ↦ F (s (vtx i))
    let b:=fun x: X ↦ (fun i: Fin n ↦ F x i.succ)
    let t: OMA.S_mo_362233.Simplex X n:=ps s fun i ↦ 1 + i
    have ht (i: Fin (n+1)): t (vtx i) = s (vtx i.succ):=at_vtx _ _ _ _ (by simp [add_comm])
    have hh (i: Fin (n+2)) (hp: 0 < y i 0):
        tone (y i) = (tone (b (s (vtx i)))).succ:=by rw [tone,if_pos hp]
    have he (i: Fin (n+2)) (hp: ¬ 0 < y i 0): tone (y i) = 0:=by rw [tone,if_neg hp]
    have up {i j: Fin (n+2)} (hij: i ≤ j) (hp: 0 < y i 0): 0 < y j 0:=by
      by_contra hn
      have h': tone (y i) ≤ tone (y j):=h hij
      rw [hh _ hp,he _ hn] at h'
      exact (Fin.succ_pos _).not_ge h'
    rw [Ω,ω,cu_apply,chi_edge,at_vtx _ _ _ (1: Fin (n+2)) (by simp),
      at_vtx _ _ _ (0: Fin (n+2)) (by simp)]
    change (ite (0 < y 1 0) 1 0 - ite (0 < y 0 0) 1 0) * Ω b t =
      if ∀ i,tone (y i) = i then 1 else 0
    by_cases hp: 0 < y 0 0
    · have ne: ¬ ∀ i,tone (y i) = i:=fun e ↦ Fin.succ_ne_zero _ ((hh 0 hp).symm.trans (e 0))
      rw [if_pos hp,if_pos (up (Fin.zero_le (1: Fin (n+2))) hp),if_neg ne,sub_self,zero_mul]
    rw [if_neg hp,sub_zero]
    by_cases h1: 0 < y 1 0
    · have he' (i: Fin (n+1)): tone (y i.succ) = (tone (b (t (vtx i)))).succ:=by
        rw [ht]
        exact hh _ (up (Fin.succ_le_succ_iff.mpr (Fin.zero_le i)) h1)
      have hm: Monotone fun i ↦ tone (b (t (vtx i))):=by
        intro i j hij
        apply Fin.succ_le_succ_iff.mp
        rw [← he',← he']
        exact h (Fin.succ_le_succ_iff.mpr hij)
      rw [if_pos h1,one_mul,ih b t hm]
      apply if_congr _ rfl rfl
      constructor
      · intro hc i
        cases i using Fin.cases with
        | zero => exact he _ hp
        | succ i => rw [he',hc]
      · intro hc i
        exact Fin.succ_inj.mp ((he' i).symm.trans (hc i.succ))
    · have ne: ¬ ∀ i,tone (y i) = i:=fun e ↦
        Fin.succ_ne_zero (0: Fin (n+1)) ((e 1).symm.trans (he 1 h1))
      rw [if_neg h1,zero_mul,if_neg ne]
def chartVec (t: Simplex (Fin (n+1))): E n:=fun i ↦ t.val (Fin.last n) - t.val i.castSucc
lemma chartVec_cont: Continuous (chartVec (n:=n)):=by
  exact continuous_pi fun i ↦ ((continuous_apply _).comp continuous_subtype_val).sub
    ((continuous_apply _).comp continuous_subtype_val)
lemma chartVec_ne (t: Simplex (Fin (n+1))) (h: ∃ i,t.val i = 0): chartVec t ≠ 0:=by
  intro he
  have ha (i: Fin (n+1)): t.val i = t.val (Fin.last n):=by
    cases i using Fin.lastCases with
    | last => rfl
    | cast i => exact (sub_eq_zero.mp (congrFun he i)).symm
  obtain ⟨i,hi⟩:=h
  rw [ha] at hi
  have hone:=t.property.2
  simp_rw [ha,hi] at hone
  simp at hone
lemma chartVec_map_zero [Fintype V] (g: V → Fin (n+1)) (t: Simplex V) (i: Fin (n+1))
    (h: ∀ v,g v ≠ i): (stdSimplex.map g t).val i = 0:=by
  change stdSimplex.map g t i = 0
  rw [stdSimplex.map_coe,FunOnFinite.linearMap_apply_apply]
  simp [h]
def OneSign (y: E n) (a: V → E n): Prop:=
  ∃ i,(0 < y i ∧ ∀ v,0 < a v i) ∨ (y i < 0 ∧ ∀ v,a v i < 0)
lemma OneSign.missing {y: E n} {a: V → E n} (h: OneSign y a):
    ¬ Surjective (tone ∘ a):=by
  obtain ⟨i,h|h⟩:=h
  · intro hs
    obtain ⟨v,hv⟩:=hs i.castSucc
    exact tone_pos _ _ (h.2 v) hv
  · intro hs
    obtain ⟨v,hv⟩:=hs (Fin.last n)
    exact tone_neg _ _ (h.2 v) hv
def blendVec (y: E n) (t: Simplex (Fin (n+1))) (r: I): E n:=
  (1-(r: ℝ)) • y + (r: ℝ) • chartVec t
lemma blendVec_ne [Fintype V] {y: E n} {a: V → E n} (h: OneSign y a)
    (t: Simplex V) (r: I): blendVec y (stdSimplex.map (tone ∘ a) t) r ≠ 0:=by
  let g:=tone ∘ a
  let s:=stdSimplex.map g t
  rcases r.property.2.eq_or_lt with hr|hr
  · have he:=chartVec_ne s (map_missing _ h.missing _)
    simpa [blendVec,hr,s,g] using he
  intro eq
  obtain ⟨i,⟨hy,h⟩|⟨hy,h⟩⟩:=h
  · have hi:=chartVec_map_zero g t i.castSucc (fun v ↦ tone_pos _ _ (h v))
    have hp: 0 ≤ chartVec s i:=sub_nonneg.mpr (hi.le.trans (s.property.1 _))
    exact ne_of_gt (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hr) hy)
      (mul_nonneg r.property.1 hp)) (congrFun eq i)
  · have hi:=chartVec_map_zero g t (Fin.last n) (fun v ↦ tone_neg _ _ (h v))
    have hp: chartVec s i ≤ 0:=sub_nonpos.mpr (hi.le.trans (s.property.1 _))
    exact ne_of_lt (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr hr) hy)
      (mul_nonpos_of_nonneg_of_nonpos r.property.1 hp)) (congrFun eq i)
lemma hit_not_surj [LinearOrder V] (g: V →o Fin (n+1)) (h: ¬ Surjective g)
    (u: Flag V (n+1)): hit g u = 0:=
  if_neg (fun he ↦ h fun i ↦ ⟨u.val i,he i⟩)
lemma cut_tone [LinearOrder V] (A: Set X) (F: X → E n) (a: V → X)
    (g: V →o Fin (n+1)) (hg: ∀ v,g v = tone (F (a v)))
    (s: OMA.S_mo_362233.Simplex X n) (u: Flag V (n+1))
    (hs: ∀ i,s (vtx i) = a (u.val i)):
    cut A (Ω F) s = A.indicator 1 (a (u.val 0)) * (hit g u: ℝ):=by
  have he (i): tone (F (s (vtx i))) = g (u.val i):=by rw [hs,hg]
  have hm: Monotone fun i ↦ tone (F (s (vtx i))):=by
    simp_rw [he]
    exact g.monotone.comp u.property.monotone
  rw [cut_apply,hs,tone_omega F s hm,hit]
  simp_rw [he]
  split <;> simp
lemma tone_const_miss (hn: 0 < n): ¬ Surjective (fun _: V ↦ (0: Fin (n+1))):=by
  intro h
  obtain ⟨v,hv⟩:=h (Fin.last n)
  exact hn.ne (congrArg Fin.val hv)
lemma tone_order [Fintype V] (a: V → Fin (n+1)):
    ∃ _: LinearOrder V,Monotone a:=by
  let p: V → Fin (n+1) ×ₗ Fin (Fintype.card V):=fun v ↦ toLex (a v,Fintype.equivFin V v)
  have hi: Injective p:=fun _ _ e ↦ (Fintype.equivFin V).injective
    (congrArg (fun t ↦ (ofLex t).2) e)
  letI:=LinearOrder.lift' p hi
  exact ⟨‹LinearOrder V›,fun x y h ↦ Prod.Lex.monotone_fst_ofLex (show p x ≤ p y from h)⟩
end MGa
end
noncomputable section
namespace MGa
open OMA.S_mo_362233 Function Set MGe MTo Metric
open scoped Topology unitInterval
variable {X B J: Type} [TopologicalSpace X] [NormedAddCommGroup B]
  {n m: ℕ}
def Side (A: Set X) (F: X → E n) (W: Set X): Prop:=
  W ⊆ A ∨ W ⊆ Aᶜ ∨ ∃ i,(∀ x ∈ W,0 < F x i) ∨ (∀ x ∈ W,F x i < 0)
lemma side_nhds (A: Set X) (hA: IsOpen A) (F: X → E n) (hF: Continuous F)
    (hf: ∀ x ∈ frontier A,F x ≠ 0) (x: X):
    ∃ W,IsOpen W ∧ x ∈ W ∧ Side A F W:=by
  by_cases h: x ∈ A
  · exact ⟨A,hA,h,Or.inl Subset.rfl⟩
  by_cases hx: x ∈ closure A
  · obtain ⟨i,hi⟩:=Function.ne_iff.mp (hf x ⟨hx,fun e ↦ h (interior_subset e)⟩)
    have hc:=(continuous_apply i).comp hF
    rcases lt_or_gt_of_ne hi with h1|h1
    · exact ⟨{x | F x i < 0},isOpen_lt hc continuous_const,h1,
        .inr (.inr ⟨i,.inr fun _ h ↦ h⟩)⟩
    · exact ⟨{x | 0 < F x i},isOpen_lt continuous_const hc,h1,
        .inr (.inr ⟨i,.inl fun _ h ↦ h⟩)⟩
  exact ⟨_,isClosed_closure.isOpen_compl,hx,.inr (.inl (compl_subset_compl.mpr subset_closure))⟩
structure NRetract (X B: Type) [TopologicalSpace X] [NormedAddCommGroup B] where
  e: X → B
  he: Continuous e
  p: B → X
  pe: LeftInverse p e
  O: Set B
  ho: IsOpen O
  heO: ∀ x,e x ∈ O
  hp: ContinuousOn p O
lemma NRetract.uniform [CompactSpace X] (R: NRetract X B)
    (c: Cochain X m) (hc: c ∈ V univ) (A: Set X) (hA: IsOpen A)
    (F: X → E n) (hF: Continuous F) (hf: ∀ x ∈ frontier A,F x ≠ 0):
    ∃ ε > 0,∀ x: X,∃ W: Set X,IsOpen W ∧ Side A F W ∧
      (∀ s,Continuous s → (∀ t,s t ∈ W) → c s = 0) ∧
      ball (R.e x) ε ⊆ R.O ∩ R.p ⁻¹' W:=by
  have h (x: X): ∃ W,IsOpen W ∧ x ∈ W ∧ Side A F W ∧
      ∀ s,Continuous s → (∀ t,s t ∈ W) → c s = 0:=by
    obtain ⟨U,ho,hu,hs⟩:=side_nhds A hA F hF hf x
    obtain ⟨T,ht,hx,hz⟩:=hc x trivial
    refine ⟨U ∩ T,ho.inter ht,⟨hu,hx⟩,?_,fun s h1 h2 ↦ hz s h1 fun t ↦ (h2 t).2⟩
    rcases hs with hh|hh|⟨i,hh|hh⟩
    · exact .inl (inter_subset_left.trans hh)
    · exact .inr (.inl (inter_subset_left.trans hh))
    · exact .inr (.inr ⟨i,.inl fun _ hy ↦ hh _ hy.1⟩)
    · exact .inr (.inr ⟨i,.inr fun _ hy ↦ hh _ hy.1⟩)
  choose W hW hx hS hZ using h
  let U:=fun x ↦ interior (R.O ∩ R.p ⁻¹' W x)
  have hU: range R.e ⊆ ⋃ x,U x:=by
    rintro _ ⟨x,rfl⟩
    refine mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr ?_⟩
    have he:=R.ho.mem_nhds (R.heO x)
    exact Filter.inter_mem he ((R.hp.continuousAt he) ((hW x).mem_nhds (by rw [R.pe]; exact hx x)))
  obtain ⟨ε,hε,hb⟩:=lebesgue_number_lemma_of_metric
    (isCompact_range R.he) (fun _ ↦ isOpen_interior) hU
  refine ⟨ε,hε,fun x ↦ ?_⟩
  obtain ⟨y,hy⟩:=hb _ (mem_range_self x)
  exact ⟨W y,hW y,hS y,hZ y,hy.trans interior_subset⟩
open Classical in
lemma simplex_sub [Fintype J] (s: Simplex J) (T: Set J) (hs: ∀ i ∉ T,s.val i = 0):
    ∃ t: Simplex T,stdSimplex.map Subtype.val t = s:=by
  have he: ∑ i: T,s.val i.val = 1:=
    (Fintype.sum_of_injective (Subtype.val: T → J) Subtype.val_injective _ s.val
      (fun i hi ↦ hs i fun h ↦ hi ⟨⟨i,h⟩,rfl⟩) fun _ ↦ rfl).trans s.property.2
  refine ⟨⟨fun i ↦ s.val i.val,fun i ↦ s.property.1 _,he⟩,Subtype.ext (funext fun i ↦ ?_)⟩
  change stdSimplex.map _ _ i = _
  rw [stdSimplex.map_coe,FunOnFinite.linearMap_apply_apply]
  by_cases h: i ∈ T
  · rw [Finset.sum_filter,Finset.sum_eq_single (⟨i,h⟩: T)]
    · simp; rfl
    · exact fun j _ hj ↦ if_neg fun he ↦ hj (Subtype.ext he)
    · simp
  · rw [hs _ h]
    exact Finset.sum_eq_zero fun j hj ↦ (h ((Finset.mem_filter.mp hj).2 ▸ j.property)).elim
open Classical in
lemma finite_weights [CompactSpace X] (e: X → B) (he: Continuous e)
    (ε: ℝ) (hε: 0 < ε):
    ∃ (J: Type) (_: Fintype J) (a: J → X) (s: C(X,Simplex J)),
    ∀ x,∃ (T: Set J) (t: Simplex T),stdSimplex.map Subtype.val t = s x ∧
      ∀ v: T,e (a v.val) ∈ ball (e x) ε:=by
  obtain ⟨w,hw⟩:=isCompact_univ.elim_finite_subcover (fun x ↦ e ⁻¹' ball (e x) ε)
    (fun _ ↦ isOpen_ball.preimage he) (fun x _ ↦ mem_iUnion.mpr ⟨x,mem_ball_self hε⟩)
  let b:=fun (x: X) (j: w) ↦ max (ε - dist (e x) (e j)) 0
  let S:=fun x ↦ ∑ j,b x j
  have hb x j: 0 ≤ b x j:=le_max_right _ _
  have hc (j: w): Continuous fun x ↦ b x j:=by unfold b; fun_prop
  have hS: Continuous S:=continuous_finsetSum _ fun _ _ ↦ hc _
  have hp (x): 0 < S x:=by
    obtain ⟨y,hy⟩:=mem_iUnion.mp (hw (mem_univ x))
    obtain ⟨h,hh⟩:=mem_iUnion.mp hy
    exact Finset.sum_pos' (fun j _ ↦ hb x j)
      ⟨⟨y,h⟩,Finset.mem_univ _,lt_max_of_lt_left (sub_pos.mpr (mem_ball.mp hh))⟩
  let s: C(X,Simplex w):=⟨fun x ↦ ⟨fun j ↦ b x j / S x,
    fun j ↦ div_nonneg (hb _ _) (hp x).le,by rw [← Finset.sum_div]; exact div_self (hp x).ne'⟩,
    (continuous_pi fun j ↦ (hc j).div hS (fun x ↦ (hp x).ne')).subtype_mk _⟩
  refine ⟨w,inferInstance,Subtype.val,s,fun x ↦ ?_⟩
  let T: Set w:={j | e j ∈ ball (e x) ε}
  obtain ⟨t,ht⟩:=simplex_sub (s x) T (by
    intro j hj
    have hd: ε ≤ dist (e x) (e j):=le_of_not_gt (by
      rw [dist_comm]
      exact hj)
    change b x j / S x = 0
    rw [show b x j = 0 from max_eq_right (sub_nonpos.mpr hd),zero_div])
  exact ⟨T,t,ht,fun v ↦ v.property⟩
variable [NormedSpace ℝ B]
def navFlat (v: Fin m → B) (s: Simplex (Fin m)): B:=∑ i,s.val i • v i
lemma navFlat_cont (v: Fin m → B): Continuous (navFlat v):=by
  unfold navFlat
  exact continuous_finsetSum _ fun i _ ↦
    ((continuous_apply i).comp continuous_subtype_val).smul continuous_const
lemma navFlat_vtx (v: Fin m → B) (i: Fin m): navFlat v (MSm.vtx i) = v i:=by
  simp [navFlat,MSm.vtx,Pi.single_apply]
lemma navFlat_map (v: Fin m → B) (g: Fin n → Fin m) (s: Simplex (Fin n)):
    navFlat v (stdSimplex.map g s) = navFlat (v ∘ g) s:=by
  change ∑ i,stdSimplex.map g s i • v i = _
  simp only [stdSimplex.map_coe,FunOnFinite.linearMap_apply_apply,Finset.sum_filter,
    Finset.sum_smul,ite_smul,zero_smul]
  rw [Finset.sum_comm]
  simp [navFlat]; rfl
lemma navFlat_ball (v: Fin m → B) (x: B) (ε: ℝ) (h: ∀ i,v i ∈ ball x ε)
    (s: Simplex (Fin m)): navFlat v s ∈ ball x ε:=
  (convex_ball x ε).sum_mem (fun i _ ↦ s.property.1 i) s.property.2 fun i _ ↦ h i
def navFlatS (R: NRetract X B) (a: J → X) (v: Fin (n+1) → J):
    OMA.S_mo_362233.Simplex X n:=R.p ∘ navFlat (R.e ∘ a ∘ v)
lemma navFlatS_vtx (R: NRetract X B) (a: J → X) (v: Fin (n+1) → J) (i):
    navFlatS R a v (MSm.vtx i) = a (v i):=by
  simp [navFlatS,navFlat_vtx,R.pe _]
lemma navFlatS_face (R: NRetract X B) (a: J → X) (v: Fin (n+2) → J) (i: Fin (n+2)):
    navFlatS R a v ∘ stdSimplex.map i.succAbove = navFlatS R a (v ∘ i.succAbove):=by
  funext t
  exact congrArg R.p (navFlat_map _ _ _)
variable [LinearOrder J]
lemma navFlat_primitive (R: NRetract X B) (a: J → X) (b: Cochain X n):
    ∃ l: Flag J (n+1) → ℚ,∀ (u: Flag J (n+2)) (q: ℚ),
      δ b (navFlatS R a u.val) = q → diffFlag l u = q:=by
  let i:=Algebra.linearMap ℚ ℝ
  obtain ⟨f,hf⟩:=i.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (show Injective i from Rat.cast_injective))
  refine ⟨fun v ↦ f (b (navFlatS R a v.val)),fun u q h ↦ ?_⟩
  have he (x: ℝ) (j: ℕ): f ((-1:ℝ)^j * x) = (-1:ℚ)^j * f x:=by
    simpa [Rat.smul_def] using f.map_smul ((-1:ℚ)^j) x
  have e:=(congrArg f h).trans (LinearMap.congr_fun hf q)
  simp only [δ_apply,navFlatS_face,map_sum,he] at e
  exact e
open Classical in
def Colored (A: Set X) (F: X → E n) [Fintype J] (s: C(X,Simplex J))
    (g: J →o Fin (n+1)) (l: Flag J n → ℚ): Prop:=
  ∀ x: X,∃ (T: Set J) (t: Simplex T),stdSimplex.map Subtype.val t = s x ∧
    (x ∈ frontier A → ∀ r,blendVec (F x) (stdSimplex.map g (s x)) r ≠ 0) ∧
    ∀ u: Flag T (n+1),diffFlag l (onFace (OrderEmbedding.subtype _) u) =
      if x ∈ A then hit (g.comp (OrderEmbedding.subtype _).toOrderHom) u else 0
lemma side_hit (A: Set X) (F: X → E n) (x: X) (W: Set X)
    (hW: IsOpen W) (hS: Side A F W) (hx: x ∈ W) (a: J → X) (ha: ∀ v,a v ∈ W)
    (g: J →o Fin (n+1)) (hg: ∀ v,g v = tone (F (a v))):
    (x ∈ frontier A → OneSign (F x) (F ∘ a)) ∧
    ∀ u: Flag J (n+1),A.indicator 1 (a (u.val 0)) * (hit g u: ℝ) =
      A.indicator 1 x * (hit g u: ℝ):=by
  have e: (∀ v,a v ∈ A ↔ x ∈ A) ∨ OneSign (F x) (F ∘ a):=by
    rcases hS with h|h|⟨i,h|h⟩
    · exact .inl fun v ↦ iff_of_true (h (ha v)) (h hx)
    · exact .inl fun v ↦ iff_of_false (h (ha v)) (h hx)
    · exact .inr ⟨i,.inl ⟨h _ hx,fun v ↦ h _ (ha v)⟩⟩
    · exact .inr ⟨i,.inr ⟨h _ hx,fun v ↦ h _ (ha v)⟩⟩
  constructor
  · intro h
    rcases hS with h'|h'|⟨i,h'|h'⟩
    · exact (h.2 (mem_interior_iff_mem_nhds.mpr
        (Filter.mem_of_superset (hW.mem_nhds hx) h'))).elim
    · exact ((show x ∉ interior Aᶜ by rw [interior_compl]; exact not_not.mpr h.1) (mem_interior_iff_mem_nhds.mpr
        (Filter.mem_of_superset (hW.mem_nhds hx) h'))).elim
    · exact ⟨i,.inl ⟨h' _ hx,fun v ↦ h' _ (ha v)⟩⟩
    · exact ⟨i,.inr ⟨h' _ hx,fun v ↦ h' _ (ha v)⟩⟩
  · intro u
    rcases e with e|e
    · by_cases h: x ∈ A
      · rw [indicator_of_mem h,indicator_of_mem ((e _).mpr h)]; rfl
      · rw [indicator_of_notMem h,indicator_of_notMem ((e _).not.mpr h)]
    · have hne: ¬ Surjective g:=by rw [show ⇑g = tone ∘ F ∘ a from funext hg]; exact e.missing
      simp [hit_not_surj g hne]
theorem colored_exists [CompactSpace X] (R: NRetract X B) (A: Set X) (hA: IsOpen A)
    (F: X → E (n+1)) (hF: Continuous F) (hf: ∀ x ∈ frontier A,F x ≠ 0)
    (hc: cut A (Ω F) ∈ Ex univ univ (n+1)):
    ∃ (K: Type) (_: Fintype K) (_: LinearOrder K) (s: C(X,Simplex K))
      (g: K →o Fin (n+2)) (l: Flag K (n+1) → ℚ),Colored A F s g l:=by
  classical
  obtain ⟨b,_,hb⟩:=mem_Ex.mp hc
  obtain ⟨ε,hε,hU⟩:=R.uniform _ hb A hA F hF hf
  obtain ⟨K,hK,a,s,hs⟩:=finite_weights _ R.he ε hε
  obtain ⟨hord,hm⟩:=tone_order (tone ∘ F ∘ a)
  let g: K →o Fin (n+2):=⟨_,hm⟩
  obtain ⟨l,hl⟩:=navFlat_primitive R a b
  refine ⟨K,hK,hord,s,g,l,fun x ↦ ?_⟩
  obtain ⟨T,t,ht,ha⟩:=hs x
  obtain ⟨W,hW,hS,hz,hw⟩:=hU x
  have h1 (y: X) (hy: R.e y ∈ ball (R.e x) ε): y ∈ W:=
    R.pe y ▸ (show R.p (R.e y) ∈ W from (hw hy).2)
  let p: T ↪o K:=OrderEmbedding.subtype _
  let f:=g.comp p.toOrderHom
  obtain ⟨hf1,hf2⟩:=side_hit A F x W hW hS (h1 x (mem_ball_self hε))
    (a ∘ p) (fun v ↦ h1 _ (ha v)) f (fun _ ↦ rfl)
  refine ⟨T,t,ht,fun h r ↦ ?_,fun u ↦ ?_⟩
  · rw [← ht,stdSimplex.map_comp_apply]
    exact blendVec_ne (hf1 h) t r
  · let v:=onFace p u
    let w:=R.e ∘ a ∘ v.val
    have h2 (z): navFlat w z ∈ R.O ∩ R.p ⁻¹' W:=
      hw (navFlat_ball w _ ε (fun i ↦ ha (u.val i)) z)
    have hc: Continuous (navFlatS R a v.val):=
      R.hp.comp_continuous (navFlat_cont w) (fun z ↦ (h2 z).1)
    have he:=sub_eq_zero.mp (hz (navFlatS R a v.val) hc fun z ↦ (h2 z).2)
    apply hl v
    rw [← he,cut_tone A F (a ∘ p) f (fun _ ↦ rfl) (navFlatS R a v.val) u
      (fun i ↦ navFlatS_vtx R a v.val i),hf2]
    by_cases h: x ∈ A
    · rw [if_pos h,indicator_of_mem h,Pi.one_apply,one_mul]
    · rw [if_neg h,indicator_of_notMem h,zero_mul,Rat.cast_zero]
end MGa
end
noncomputable section
namespace MGa
open OMA.S_mo_362233 Function Set MGe MTo Metric
open scoped Topology unitInterval
variable {X B J P: Type} [TopologicalSpace X] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace P] {n: ℕ}
lemma norm_gap {K: Set X} (hK: IsCompact K) {f: X → E n} (hf: Continuous f)
    (hz: ∀ x ∈ K,f x ≠ 0): ∃ ε > (0: ℝ),∀ x ∈ K,ε ≤ ‖f x‖:=by
  rcases K.eq_empty_or_nonempty with h|h
  · exact ⟨1,one_pos,by simp [h]⟩
  obtain ⟨x,hx,hmin⟩:=hK.exists_isMinOn h hf.norm.continuousOn
  exact ⟨_,norm_pos_iff.mpr (hz _ hx),fun y hy ↦ hmin hy⟩
lemma chart_gap (n: ℕ): ∃ ε > (0: ℝ),
    ∀ t: Simplex (Fin (n+1)),(∃ i,t.val i = 0) → ε ≤ ‖chartVec t‖:=by
  let T:=Simplex (Fin (n+1))
  let K: Set T:={t | ∃ i,t.val i = 0}
  have hK: IsClosed K:=by
    rw [show K = ⋃ i,{t: T | t.val i = 0} by ext; simp [K]]
    exact isClosed_iUnion_of_finite fun i ↦
      isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const
  exact norm_gap hK.isCompact chartVec_cont chartVec_ne
def shrinkCode (ε: ℝ) (x: E n): Option (Fin n) → ℝ
  | none => max (ε - ‖x‖) 0
  | some i => max (ε - ‖x‖) 0 * x i
lemma shrinkCode_cont (ε: ℝ): Continuous (shrinkCode (n:=n) ε):=by
  apply continuous_pi
  intro i
  cases i <;> simp only [shrinkCode] <;> fun_prop
lemma shrinkCode_off (ε: ℝ) (x: E n) (hx: ε ≤ ‖x‖): shrinkCode ε x = 0:=by
  ext i
  cases i <;> simp [shrinkCode,max_eq_right (sub_nonpos.mpr hx)]
lemma shrinkCode_on (ε: ℝ) (x: E n) (hx: ‖x‖ < ε):
    0 < shrinkCode ε x none:=
  lt_of_lt_of_le (sub_pos.mpr hx) (le_max_left _ _)
lemma shrinkCode_eq (ε: ℝ) (x y: E n) (he: shrinkCode ε x = shrinkCode ε y):
    x = y ∨ (ε ≤ ‖x‖ ∧ ε ≤ ‖y‖):=by
  by_cases h: shrinkCode ε x none = 0
  · exact .inr ⟨not_lt.mp fun hx ↦ (shrinkCode_on ε x hx).ne' h,
      not_lt.mp fun hy ↦ (shrinkCode_on ε y hy).ne' ((congrFun he none).symm.trans h)⟩
  left
  ext i
  apply mul_left_cancel₀ h
  exact (congrFun he (some i)).trans (congrArg (· * y i) (congrFun he none).symm)
lemma compact_factor [T2Space P] {ε: ℝ} (c: C(E n,P)) (z: P)
    (hc: ∀ x,ε ≤ ‖x‖ → c x = z):
    ∃ (A: Type) (_: TopologicalSpace A) (_: T2Space A) (_: CompactSpace A)
      (f: A → Option (Fin n) → ℝ) (_: Continuous f) (_: Injective f)
      (U: C(A,P)) (a: A) (d: C(E n,A)),
      U a = z ∧ (∀ x,ε ≤ ‖x‖ → d x = a) ∧ ∀ x,U (d x) = c x:=by
  let g:=fun x ↦ (shrinkCode ε x,c x)
  let w: (Option (Fin n) → ℝ) × P:=(0,z)
  let K:=insert w (g '' closedBall (0:E n) ε)
  have hg: Continuous g:=(shrinkCode_cont ε).prodMk c.continuous
  have: CompactSpace K:=isCompact_iff_compactSpace.mp
    (((isCompact_closedBall _ _).image hg).insert _)
  have h0 (x: E n) (hx: ε ≤ ‖x‖): g x = w:=Prod.ext (shrinkCode_off _ _ hx) (hc x hx)
  have hm (x: E n): g x ∈ K:=by
    rcases le_total ε ‖x‖ with h|h
    · rw [h0 x h]
      exact mem_insert _ _
    · exact mem_insert_of_mem _ ⟨x,by simpa [mem_closedBall],rfl⟩
  have hj: InjOn Prod.fst K:=by
    rintro p (rfl|⟨x,_,rfl⟩) q (rfl|⟨y,_,rfl⟩) he
    · rfl
    · exact (h0 y (not_lt.mp fun h ↦ (shrinkCode_on ε y h).ne
        (congrFun he none))).symm
    · exact h0 x (not_lt.mp fun h ↦ (shrinkCode_on ε x h).ne' (congrFun he none))
    · rcases shrinkCode_eq ε x y he with rfl|⟨hx,hy⟩
      · rfl
      · exact (h0 x hx).trans (h0 y hy).symm
  refine ⟨K,inferInstance,inferInstance,this,fun p ↦ p.val.1,
    continuous_fst.comp continuous_subtype_val,fun p q he ↦ Subtype.ext
      (hj p.property q.property he),⟨fun p ↦ p.val.2,continuous_snd.comp continuous_subtype_val⟩,
    ⟨w,mem_insert _ _⟩,⟨fun x ↦ ⟨g x,hm x⟩,hg.subtype_mk _⟩,rfl,
    fun x hx ↦ Subtype.ext (h0 x hx),fun _ ↦ rfl⟩
variable [CompactSpace X] [Fintype J] [LinearOrder J]
def colorPath (F: X → E n) (s: C(X,Simplex J)) (g: J →o Fin (n+1)) (p: I × X):=
  blendVec (F p.2) (stdSimplex.map g (s p.2)) p.1
omit [CompactSpace X] in
lemma colorPath_cont {F: X → E n} (hF: Continuous F) (s: C(X,Simplex J))
    (g: J →o Fin (n+1)): Continuous (colorPath F s g):=by
  have h:=chartVec_cont.comp ((stdSimplex.continuous_map (g: J → Fin (n+1))).comp
    (s.continuous.comp (continuous_snd (X:=I))))
  unfold colorPath blendVec
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
    (hF.comp continuous_snd)).add ((continuous_subtype_val.comp continuous_fst).smul h)
lemma Colored.gap {A: Set X} {F: X → E n} (hF: Continuous F)
    {s: C(X,Simplex J)} {g: J →o Fin (n+1)} {l: Flag J n → ℚ}
    (h: Colored A F s g l):
    ∃ ε > (0: ℝ),(∀ t: Simplex (Fin (n+1)),(∃ i,t.val i = 0) → ε ≤ ‖chartVec t‖) ∧
      ∀ p: I × X,p.2 ∈ frontier A → ε ≤ ‖colorPath F s g p‖:=by
  obtain ⟨δ,hδ,hd⟩:=chart_gap n
  have hK: IsCompact ((Prod.snd: I × X → X) ⁻¹' frontier A):=
    (isClosed_frontier.preimage continuous_snd).isCompact
  obtain ⟨η,hη,he⟩:=norm_gap hK (colorPath_cont hF s g) fun p hp ↦ by
    obtain ⟨T,t,_,hx,_⟩:=h p.2
    exact hx hp p.1
  exact ⟨_,lt_min hδ hη,fun t ht ↦ (min_le_left _ _).trans (hd _ ht),
    fun p hp ↦ (min_le_right _ _).trans (he p hp)⟩
variable [T2Space X] {Y: Type} [TopologicalSpace Y] [T2Space Y] [TietzeExtension.{0,0} Y]
    {O: Set Y} {o: O}
omit [T2Space X] [CompactSpace X] in
lemma Colored.approx {A: Set X} {F: X → E n} (hF: Continuous F)
    {s: C(X,Simplex J)} {g: J →o Fin (n+1)} {l: Flag J n → ℚ}
    (h: Colored A F s g l) (hn: 0 < n)
    (d: C(E n,P)) (a: P)
    (h1: ∀ t: Simplex (Fin (n+1)),(∃ i,t.val i = 0) → d (chartVec t) = a)
    (h2: ∀ p: I × X,p.2 ∈ frontier A → d (colorPath F s g p) = a):
    ∃ b: C(X,P),Approx l s (d.comp ⟨chartVec,chartVec_cont⟩) b ∧
      ∃ H: C(I × X,P),(∀ x ∈ A,H (0,x) = d (F x)) ∧ (∀ x ∉ A,H (0,x) = a) ∧
        ∀ x,H (1,x) = b x:=by
  classical
  let H: C(I × X,P):=
    ⟨fun p ↦ if p.2 ∈ A then d (colorPath F s g p) else a,
      continuous_if (fun p hp ↦ h2 p (continuous_snd.frontier_preimage_subset A hp))
        (d.continuous.comp (colorPath_cont hF s g)).continuousOn continuous_const.continuousOn⟩
  let b: C(X,P):=⟨fun x ↦ H (1,x),H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨b,?_,H,?_,?_,fun _ ↦ rfl⟩
  · intro x
    obtain ⟨T,t,hs,_,hl⟩:=h x
    let p: T ↪o J:=OrderEmbedding.subtype _
    by_cases hx: x ∈ A
    · refine ⟨T,t,g.comp p.toOrderHom,hs,?_,fun u ↦ (hl u).trans (if_pos hx)⟩
      change d (chartVec (stdSimplex.map (g ∘ Subtype.val) t)) =
        if x ∈ A then d (colorPath F s g (1,x)) else a
      rw [if_pos hx,← stdSimplex.map_comp_apply,hs]
      simp [colorPath,blendVec]
    · let k: T →o Fin (n+1):=⟨fun _ ↦ 0,monotone_const⟩
      have hk: ¬ Surjective k:=tone_const_miss hn
      refine ⟨T,t,k,hs,?_,fun u ↦ (hl u).trans ((if_neg hx).trans (hit_not_surj k hk u).symm)⟩
      exact (h1 _ (map_missing _ hk t)).trans (if_neg hx).symm
  · intro x hx
    change (if x ∈ A then d (colorPath F s g (0,x)) else a) = _
    simp [hx,colorPath,blendVec]
  · exact fun x hx ↦ if_neg hx
theorem stable_hopf (R: NRetract X B) (A: Set X) (hA: IsOpen A)
    (F: X → E (n+1)) (hF: Continuous F) (hf: ∀ x ∈ frontier A,F x ≠ 0)
    (hc: cut A (Ω F) ∈ Ex univ univ (n+1)) (hO: IsOpen O):
    ∃ ε > (0: ℝ),∀ c: C(E (n+1),DL o),(∀ x,ε ≤ ‖x‖ → c x = GenLoop.const) →
    ∀ L: C(X,DL o),(∀ x ∈ A,L x = c (F x)) → (∀ x ∉ A,L x = GenLoop.const) →
      ∃ r: ℕ,0 < r ∧ r • cloop L = 0:=by
  classical
  obtain ⟨K,hK,ho,s,g,l,h⟩:=colored_exists R A hA F hF hf hc
  obtain ⟨ε,hε,h1,h2⟩:=h.gap hF
  refine ⟨ε,hε,fun c hcl L hL hL' ↦ ?_⟩
  obtain ⟨P,_,_,_,f,hf,hi,U,a,d,hz,ha,hd⟩:=compact_factor c _ hcl
  have hD:=fun t ht ↦ ha _ (h1 t ht)
  obtain ⟨b,hb,H,hi0,hi1,he⟩:=h.approx hF (Nat.succ_pos _) d a hD
    (fun p hp ↦ ha _ (h2 p hp))
  have heq: L.Homotopic (U.comp b):=by
    refine ⟨⟨U.comp H,fun x ↦ ?_,fun x ↦ congrArg U (he x)⟩⟩
    change U (H (0,x)) = _
    by_cases hx: x ∈ A
    · rw [hi0 x hx,hd,hL x hx]
    · rw [hi1 x hx,hz,hL' x hx]
  rw [cloop_eq.mpr heq]
  exact stable_hopf_aux hO f hf hi U a hz (Nat.succ_pos _) l s
    (d.comp ⟨chartVec,chartVec_cont⟩) hD b hb
theorem hopf_collapse (R: NRetract X B) (A: Set X) (hA: IsOpen A)
    (F: X → E (n+1)) (hF: Continuous F) (hf: ∀ x ∈ frontier A,F x ≠ 0)
    (hc: cut A (Ω F) ∈ Ex univ univ (n+1)) (hO: IsOpen O):
    ∃ ε > (0: ℝ),∀ c: C(E (n+1),DL o),(∀ x,ε ≤ ‖x‖ → c x = GenLoop.const) →
    ∃ L: C(X,DL o),(∀ x ∈ A,L x = c (F x)) ∧ (∀ x ∉ A,L x = GenLoop.const) ∧
      ∃ r: ℕ,0 < r ∧ r • cloop L = 0:=by
  classical
  obtain ⟨ε,hε,h⟩:=stable_hopf R A hA F hF hf hc (o:=o) hO
  obtain ⟨δ,hδ,hd⟩:=norm_gap isClosed_frontier.isCompact hF hf
  refine ⟨min ε δ,lt_min hε hδ,fun c hcl ↦ ?_⟩
  have he: Continuous fun x ↦ if x ∈ A then c (F x) else (GenLoop.const: DL o):=
    continuous_if (fun x hx ↦ hcl _ ((min_le_right _ _).trans (hd _ hx)))
      (c.continuous.comp hF).continuousOn continuous_const.continuousOn
  let L: C(X,DL o):=⟨_,he⟩
  have h1 (x) (hx: x ∈ A): L x = c (F x):=if_pos hx
  have h2 (x) (hx: x ∉ A): L x = GenLoop.const:=if_neg hx
  exact ⟨L,h1,h2,h c (fun x hx ↦ hcl x ((min_le_left _ _).trans hx)) L h1 h2⟩
end MGa
end
noncomputable section
namespace MGa
open OMA.S_mo_362233 Function Set Filter
open scoped Manifold ContDiff Topology
variable {X A B: Type} [TopologicalSpace X] [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
lemma extend_closed {Z: Type} [TopologicalSpace Z] [NormalSpace Z]
    {e: X → Z} (he: Topology.IsClosedEmbedding e) {K: Set X} (hk: IsClosed K)
    {f: X → A} (hf: ContinuousOn f K): ∃ g: C(Z,A),∀ x ∈ K,g (e x) = f x:=by
  let L: A ≃L[ℝ] E (Module.finrank ℝ A):=ContinuousLinearEquiv.ofFinrankEq (by simp [E])
  let u: C(K,E (Module.finrank ℝ A)):=
    ⟨fun x ↦ L (f x),L.continuous.comp (continuousOn_iff_continuous_restrict.mp hf)⟩
  obtain ⟨g,hg⟩:=ContinuousMap.exists_extension (he.comp hk.isClosedEmbedding_subtypeVal) u
  refine ⟨⟨L.symm ∘ g,L.symm.continuous.comp g.continuous⟩,fun x hx ↦ ?_⟩
  have eq: g (e x) = L (f x):=DFunLike.congr_fun hg ⟨x,hx⟩
  exact (congrArg L.symm eq).trans (L.symm_apply_apply _)
lemma local_pull (P: AtlasF X A) {e: X → B} (he: Topology.IsClosedEmbedding e) (x: X):
    ∃ r: C(B,B),(∀ y,r (e y) = e y) ∧ ∀ᶠ b in 𝓝 (e x),r b ∈ range e:=by
  letI:=P.lc
  haveI: T2Space X:=he.toIsEmbedding.t2Space
  let a:=P.e x
  obtain ⟨K,hk,hkx,hka⟩:=exists_compact_between (isCompact_singleton (x:=x)) a.open_source
    (singleton_subset_iff.mpr (P.mem x))
  have hx:=singleton_subset_iff.mp hkx
  obtain ⟨g,hg⟩:=extend_closed he hk.isClosed (a.continuousOn.mono hka)
  obtain ⟨L,hl,hlx,hla⟩:=exists_compact_between (isCompact_singleton (x:=a x)) a.open_target
    (singleton_subset_iff.mpr (a.map_source (P.mem x)))
  have he':=he.continuous.comp_continuousOn (a.continuousOn_symm.mono hla)
  obtain ⟨v,hv⟩:=extend_closed (Topology.IsClosedEmbedding.id (X:=A)) hl.isClosed he'
  let T:=e '' (interior K ∩ (g ∘ e) ⁻¹' interior L)ᶜ
  have ht: IsClosed T:=he.isClosedMap _ (isOpen_interior.inter
    (isOpen_interior.preimage (g.continuous.comp he.continuous))).isClosed_compl
  have hxt: e x ∉ T:=by
    rintro ⟨y,hy,h⟩
    have ey:=he.toIsEmbedding.injective h
    subst y
    apply hy
    refine ⟨hx,?_⟩
    simp only [mem_preimage,comp_apply,hg _ (interior_subset hx)]
    exact singleton_subset_iff.mp hlx
  obtain ⟨D,hd,hdx,hdt⟩:=exists_compact_between (isCompact_singleton (x:=e x))
    ht.isOpen_compl (singleton_subset_iff.mpr hxt)
  obtain ⟨w,hw,hwd,-⟩:=exists_continuous_zero_one_of_isClosed ht hd.isClosed
    (disjoint_left.mpr fun _ h h' ↦ hdt h' h)
  let r: C(B,B):=⟨fun b ↦ b + w b • (v (g b) - b),by fun_prop⟩
  refine ⟨r,fun y ↦ ?_,?_⟩
  · by_cases h: g (e y) ∈ L ∧ y ∈ K
    · have h₁: v (g (e y)) = e y:=by
        have h₂: v (g (e y)) = e (a.symm (g (e y))):=hv _ h.1
        exact h₂.trans (congrArg e ((congrArg a.symm (hg _ h.2)).trans (a.left_inv (hka h.2))))
      simp [r,h₁]
    · have h₁: w (e y) = 0:=hw ⟨y,by
        intro hy
        exact h ⟨interior_subset hy.2,interior_subset hy.1⟩,rfl⟩
      simp [r,h₁]
  · have hh: g (e x) ∈ interior L:=by
      rw [hg _ (interior_subset hx)]
      exact singleton_subset_iff.mp hlx
    filter_upwards [g.continuous.continuousAt.eventually (isOpen_interior.mem_nhds hh),
      isOpen_interior.mem_nhds (singleton_subset_iff.mp hdx)] with b hb hb'
    have h₁: w b = 1:=hwd (interior_subset hb')
    have h₂: v (g b) = e (a.symm (g b)):=hv _ (interior_subset hb)
    exact ⟨a.symm (g b),by simp [r,h₁,h₂]⟩
def Pulls (e: X → B) (K: Set X): Prop:=
  ∃ r: C(B,B),(∀ x,r (e x) = e x) ∧ ∀ x ∈ K,∀ᶠ b in 𝓝 (e x),r b ∈ range e
lemma pulls_compact (P: AtlasF X A) {e: X → B} (he: Topology.IsClosedEmbedding e)
    {K: Set X} (hk: IsCompact K): Pulls e K:=by
  refine hk.induction_on (p:=Pulls e) ?_ ?_ ?_ ?_
  · exact ⟨ContinuousMap.id _,fun _ ↦ rfl,by simp⟩
  · intro _ _ hsub h
    obtain ⟨r,hr,h⟩:=h
    exact ⟨r,hr,fun x hx ↦ h x (hsub hx)⟩
  · intro _ _ h h'
    obtain ⟨r,hr,h⟩:=h
    obtain ⟨s,hs,h'⟩:=h'
    refine ⟨r.comp s,fun x ↦ by simp [hr,hs],fun x hx ↦ ?_⟩
    rcases hx with hx|hx
    · have hd: Tendsto s (𝓝 (e x)) (𝓝 (e x)):=by
        simpa only [hs x] using s.continuous.tendsto (e x)
      exact hd.eventually (h x hx)
    · filter_upwards [h' x hx] with b hb
      obtain ⟨y,hy⟩:=hb
      exact ⟨y,by simp [← hy,hr]⟩
  · intro x hx
    obtain ⟨r,hr,h⟩:=local_pull P he x
    let U:=interior (r ⁻¹' range e)
    exact ⟨e ⁻¹' U,mem_nhdsWithin_of_mem_nhds
      ((isOpen_interior.preimage he.continuous).mem_nhds (mem_interior_iff_mem_nhds.mpr h)),
      r,hr,fun _ hy ↦ mem_interior_iff_mem_nhds.mp hy⟩
lemma AtlasF.retract [CompactSpace X] [T2Space X] [Nonempty X] (P: AtlasF X A):
    ∃ n,Nonempty (NRetract X (E n)):=by
  let:=P.chart
  let:=P.mfd
  obtain ⟨n,j,-,hj,-⟩:=exists_embedding_euclidean_of_compact (M:=X) (I:=𝓘(ℝ,A))
  let f:=(WithLp.ofLp: EuclideanSpace ℝ (Fin n) → E n) ∘ j
  have hf: Topology.IsClosedEmbedding f:=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _: Fin n ↦ ℝ)).toHomeomorph.isClosedEmbedding.comp hj
  obtain ⟨r,hr,h⟩:=pulls_compact P hf isCompact_univ
  let p:=invFun f ∘ r
  let O:=interior (r ⁻¹' range f)
  have pi: LeftInverse (invFun f) f:=leftInverse_invFun hf.toIsEmbedding.injective
  refine ⟨n,⟨f,hf.continuous,p,fun x ↦ by simp [p,hr,pi x],O,isOpen_interior,
    fun x ↦ mem_interior_iff_mem_nhds.mpr (h _ trivial),?_⟩⟩
  apply hf.toIsEmbedding.continuousOn_iff.mpr
  apply r.continuous.continuousOn.congr
  intro x hx
  obtain ⟨y,hy⟩:=(show r x ∈ range f from interior_subset (s:=r ⁻¹' range f) hx)
  change f (invFun f (r x)) = r x
  rw [← hy,pi y]
variable [T2Space X] [SecondCountableTopology X] {m: ℕ}
lemma smooth_partial (P: AtlasF X A) {F: X → E (m+1)} {V S: Set X}
    (hv: IsOpen V) (hf: Continuous F) (hs: IsClosed S)
    (hk: IsCompact (V ∩ F ⁻¹' {0}))
    (hr: ∀ x ∈ V,x ∈ S → F x = 0 →
      ∀ᶠ y in 𝓝 x,P.Smooth F y ∧ (F y = 0 → Regular P F y)):
    ∃ (G: X → E (m+1)) (U: Set X),IsOpen U ∧
      (∀ x,P.Smooth G x) ∧ (∀ x ∈ U,G x = 0 → Regular P G x) ∧
      IsCompact (U ∩ G ⁻¹' {0}) ∧
      (∀ x ∈ S,x ∈ V ∧ F x = 0 ↔ x ∈ U ∧ G x = 0) ∧
      ∀ x ∈ S,x ∈ V → F x = 0 → G =ᶠ[𝓝 x] F:=by
  let:=P.lc
  let T:=V ∩ F ⁻¹' {0}
  obtain ⟨K,hK,hTK,hKV⟩:=exists_compact_between hk hv inter_subset_left
  let R:={x | P.Smooth F x ∧ (F x = 0 → Regular P F x)}
  have hsR: T ∩ S ⊆ interior R:=fun x hx ↦
    mem_interior_iff_mem_nhds.mpr (hr x hx.1.1 hx.2 hx.1.2)
  obtain ⟨L,hL,hSL,hLR⟩:=exists_compact_between (hk.inter_right hs) isOpen_interior hsR
  let D:=K \ (interior K ∩ (Sᶜ ∪ interior L))
  have hD: IsCompact D:=
    hK.diff (isOpen_interior.inter (hs.isOpen_compl.union isOpen_interior))
  obtain ⟨ε,hε,he⟩:=norm_gap hD hf (by
    intro x hx hz
    have hxt: x ∈ T:=⟨hKV hx.1,hz⟩
    exact hx.2 ⟨hTK hxt,or_iff_not_imp_left.mpr (fun h ↦ hSL ⟨hxt,not_not.mp h⟩)⟩)
  obtain ⟨G,hg,hg',hg'',hreg⟩:=smooth_regular P hf hK hL isOpen_interior hLR
    (fun x hx ↦ (show x ∈ R from interior_subset hx).1)
    (fun x hx ↦ (show x ∈ R from interior_subset hx).2) hε
  have inside (x: X) (hx: x ∈ K) (hz: G x = 0):
      x ∈ interior K ∩ (Sᶜ ∪ interior L):=by
    by_contra h
    have hh:=hg'' x
    rw [hz,dist_zero_left] at hh
    exact (he x ⟨hx,h⟩).not_gt hh
  refine ⟨G,interior K,isOpen_interior,hg,fun x hx ↦ hreg x (interior_subset hx),
    ?_,fun x hx ↦ ⟨?_,?_⟩,fun x hx hx' hz ↦ hg' _ (interior_subset (hSL ⟨⟨hx',hz⟩,hx⟩))⟩
  · have hh: interior K ∩ G ⁻¹' {0} = K ∩ G ⁻¹' {0}:=by
      exact Subset.antisymm (inter_subset_inter_left _ interior_subset)
        (fun x hx ↦ ⟨(inside x hx.1 hx.2).1,hx.2⟩)
    rw [hh]
    exact hK.inter_right (isClosed_singleton.preimage
      (continuous_iff_continuousAt.mpr fun x ↦ (hg x).cont))
  · intro h
    exact ⟨hTK h,(hg' _ (interior_subset (hSL ⟨h,hx⟩))).eq_of_nhds.trans h.2⟩
  · rintro ⟨hy,hz⟩
    have hy':=interior_subset hy
    have hxl:=(inside x hy' hz).2.resolve_left (not_not.mpr hx)
    exact ⟨hKV hy',(hg' _ (interior_subset hxl)).eq_of_nhds.symm.trans hz⟩
lemma compact_level {U: Set X} {G: X → B} (hk: IsCompact (U ∩ G ⁻¹' {0})):
    CompactSpace (Level U G):=
  isCompact_iff_compactSpace.mp hk
end MGa
end
noncomputable section
namespace MGa
open OMA.S_mo_362233 Function Set Filter
open scoped Manifold ContDiff Topology
open scoped unitInterval
abbrev Plane:=ℝ × ℝ
abbrev Sky (n: ℕ):=(Plane × E n) × ℝ
abbrev air (n: ℕ): Set (Sky n):={0}ᶜ
def north (n: ℕ): air n:=⟨(0,1),by simp [air]⟩
def inside (t: Plane): Prop:=0 < t.1 ∧ t.1 < 1 ∧ 0 < t.2 ∧ t.2 < 1
def unSq (s: Square): Plane:=(s 0,s 1)
def clamp:=projIcc (0: ℝ) 1 zero_le_one
def sq (p: Plane): Square:=![clamp p.1,clamp p.2]
lemma clamp_cont: Continuous clamp:=continuous_projIcc
lemma sq_cont: Continuous sq:=by
  apply continuous_pi
  intro i
  fin_cases i
  · exact clamp_cont.comp continuous_fst
  · exact clamp_cont.comp continuous_snd
lemma unSq_cont: Continuous unSq:=by unfold unSq; fun_prop
lemma inside_open: IsOpen {p | inside p}:=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const)))
lemma inside_sq {p: Plane} (hp: inside p): unSq (sq p) = p:=by
  change ((clamp p.1: ℝ),(clamp p.2: ℝ)) = _
  rw [clamp,projIcc_of_mem _ ⟨hp.1.le,hp.2.1.le⟩,projIcc_of_mem _ ⟨hp.2.2.1.le,hp.2.2.2.le⟩]
lemma clamp_in {t: ℝ} (h: 0 < (clamp t: ℝ)) (h': (clamp t: ℝ) < 1):
    0 < t ∧ t < 1:=by
  constructor
  · by_contra! hn
    rw [clamp,projIcc_of_le_left _ hn] at h
    exact lt_irrefl _ h
  · by_contra! hn
    rw [clamp,projIcc_of_right_le _ hn] at h'
    exact lt_irrefl _ h'
lemma inside_of_sq {p: Plane} (hp: inside (unSq (sq p))): inside p:=
  ⟨(clamp_in hp.1 hp.2.1).1,(clamp_in hp.1 hp.2.1).2,clamp_in hp.2.2.1 hp.2.2.2⟩
lemma unSq_edge {s: Square} (hs: ¬ inside (unSq s)): s ∈ Cube.boundary (Fin 2):=by
  by_contra! h
  have ha (i: Fin 2): 0 < (s i: ℝ) ∧ (s i: ℝ) < 1:=by
    refine ⟨lt_of_le_of_ne (s i).2.1 (fun e ↦ h ⟨i,Or.inl (Subtype.ext e.symm)⟩),
      lt_of_le_of_ne (s i).2.2 (fun e ↦ h ⟨i,Or.inr (Subtype.ext e)⟩)⟩
  exact hs ⟨(ha 0).1,(ha 0).2,ha 1⟩
def mid: Plane:=(1/2,1/2)
lemma mid_in: inside mid:=by norm_num [mid,inside]
lemma outside_far (p: Plane) (h: ¬ inside p): (1:ℝ)/2 ≤ ‖p-mid‖:=by
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,Real.norm_eq_abs]
  by_contra! hn
  rw [max_lt_iff] at hn
  change |p.1-1/2| < 1/2 ∧ |p.2-1/2| < 1/2 at hn
  have h1:=abs_lt.mp hn.1
  have h2:=abs_lt.mp hn.2
  exact h (by unfold inside; constructor <;> [linarith; exact ⟨by linarith,by linarith,by linarith⟩])
variable {n: ℕ} {ε: ℝ}
def dimmer (ε: ℝ) (y: Plane × E n):=max 0 (min 1 (2 - 2 * ‖y‖ / ε))
lemma dimmer_near (he: 0 < ε) {y: Plane × E n} (hy: ‖y‖ < ε/2):
    dimmer ε y = 1:=by
  have hd: 2 * ‖y‖ / ε ≤ 1:=(div_le_iff₀ he).mpr (by linarith)
  unfold dimmer
  rw [min_eq_left (by linarith),max_eq_right zero_le_one]
lemma dimmer_far (he: 0 < ε) {y: Plane × E n} (hy: ε ≤ ‖y‖):
    dimmer ε y = 0:=by
  have hd: 2 ≤ 2 * ‖y‖ / ε:=(le_div_iff₀ he).mpr (by linarith)
  exact max_eq_left ((min_le_right _ _).trans (by linarith))
def sky (he: 0 < ε) (y: Plane × E n): air n:=
  ⟨(dimmer ε y • y,1 - 2 * dimmer ε y),by
    change (dimmer ε y • y,1 - 2 * dimmer ε y) ≠ (0,0)
    intro h
    obtain ⟨h1,h2⟩:=Prod.mk.inj h
    rcases smul_eq_zero.mp h1 with h|h
    · linarith
    · subst y
      rw [dimmer_near he (by simpa using half_pos he)] at h2
      norm_num at h2⟩
lemma sky_cont (he: 0 < ε): Continuous (sky (n:=n) he):=by
  unfold sky dimmer
  fun_prop
lemma sky_far (he: 0 < ε) {y: Plane × E n} (hy: ε ≤ ‖y‖):
    sky he y = north n:=by
  apply Subtype.ext
  simp [sky,north,dimmer_far he hy]
def South (z: air n): Prop:=z.val.2 < 0 ∧ z.val.1 = 0
lemma south_sky (he: 0 < ε) (y: Plane × E n): South (sky he y) ↔ y = 0:=by
  change 1 - 2 * dimmer ε y < 0 ∧ dimmer ε y • y = 0 ↔ _
  constructor
  · exact fun h ↦ (smul_eq_zero.mp h.2).resolve_left (by linarith [h.1])
  · rintro rfl
    rw [dimmer_near he (by simpa using half_pos he)]
    norm_num
lemma not_south: ¬ South (north n):=fun h ↦ not_lt.mpr zero_le_one h.1
def capsule (he: 0 < ε) (he': ε ≤ 1/2): C(E n,DL (north n)):=by
  let c: C(E n × Square,air n):=⟨fun p ↦ sky he (unSq p.2 - mid,p.1),
    (sky_cont he).comp (((unSq_cont.comp continuous_snd).sub continuous_const).prodMk
      continuous_fst)⟩
  have bdry (x: E n): c.curry x ∈ GenLoop (Fin 2) _ (north n):=by
    rintro s ⟨i,hi⟩
    change sky he (unSq s - mid,x) = north n
    apply sky_far he
    rw [Prod.norm_def]
    apply le_max_of_le_left
    refine he'.trans (outside_far _ fun h ↦ ?_)
    unfold inside unSq at h
    fin_cases i <;> rcases hi with hi|hi <;> norm_num at hi <;>
      simp [hi] at h
  exact ⟨fun x ↦ ⟨_,bdry x⟩,c.curry.continuous.subtype_mk _⟩
lemma capsule_far (he: 0 < ε) (he': ε ≤ 1/2) (x: E n) (h: ε ≤ ‖x‖):
    capsule he he' x = GenLoop.const:=by
  apply GenLoop.ext
  intro s
  change sky he (unSq s - mid,x) = north n
  exact sky_far he (by rw [Prod.norm_def]; exact le_max_of_le_right h)
variable {X: Type} [TopologicalSpace X] {A: Set X} {F: X → E n}
structure Patches (A: Set X) (F: X → E n) (L: C(X,DL (north n))) (r: ℕ) where
  q: Fin r → Plane → Plane
  pos: ∀ i p,Up (q i) p
  bd: ∀ i,inside (q i 0)
  inj: Injective (fun i ↦ q i 0)
  zero: ∀ s x,South (L x s) ↔ (∃ i,unSq s = q i 0) ∧ x ∈ A ∧ F x = 0
  near: ∀ i x,x ∈ A → F x = 0 → ∀ᶠ p in 𝓝 ((0:Plane),x),
    (L p.2 (sq (q i p.1))).val.1 = (p.1,F p.2)
lemma up_add (v x: Plane): Up (fun t ↦ t + v) x:=by
  refine ⟨by fun_prop,?_⟩
  erw [((hasFDerivAt_id (𝕜:=ℝ) x).add_const v).fderiv]
  change 0 < LinearMap.det (LinearMap.id: Plane →ₗ[ℝ] Plane)
  simp
lemma patches_one (hA: IsOpen A) (hF: Continuous F) (he: 0 < ε) (he': ε ≤ 1/2)
    (L: C(X,DL (north n))) (h1: ∀ x ∈ A,L x = capsule he he' (F x))
    (h2: ∀ x ∉ A,L x = GenLoop.const): Nonempty (Patches A F L 1):=by
  refine ⟨⟨fun _ t ↦ t + mid,fun _ p ↦ up_add _ p,fun _ ↦ by simpa using mid_in,
    injective_of_subsingleton _,?_,?_⟩⟩
  · intro s x
    by_cases h: x ∈ A
    · rw [h1 x h]
      change South (sky he (unSq s - mid,F x)) ↔ _
      rw [south_sky]
      simp [Prod.ext_iff,h,sub_eq_zero]
    · rw [h2 x h]
      change South (north n) ↔ _
      simp [not_south,h]
  · intro i x hx h
    have hi: ∀ᶠ p: Plane × X in 𝓝 (0,x),inside (p.1 + mid):=
      ((continuous_fst.add continuous_const).continuousAt (x:=((0:Plane),x))).eventually
        (inside_open.eventually_mem (by simpa using mid_in))
    have hn: ∀ᶠ p: Plane × X in 𝓝 (0,x),‖(p.1,F p.2)‖ < ε/2:=
      ((continuous_fst.prodMk (hF.comp continuous_snd)).norm.continuousAt).eventually
        (gt_mem_nhds (by simpa [h] using half_pos he))
    filter_upwards [hi,hn,continuous_snd.continuousAt.eventually (hA.eventually_mem hx)]
      with p hp hn' hx'
    rw [h1 p.2 hx']
    change (sky he (unSq (sq (p.1 + mid)) - mid,F p.2)).val.1 = _
    rw [inside_sq hp,add_sub_cancel_right]
    simp [sky,dimmer_near he hn']
open MGe MTo
theorem lift_patches [CompactSpace X] [T2Space X] {B: Type} [NormedAddCommGroup B]
    [NormedSpace ℝ B] (R: NRetract X B) (hA: IsOpen A) (f: X → E (n+1))
    (hf: Continuous f) (hz: ∀ x ∈ frontier A,f x ≠ 0)
    (hc: cut A (Ω f) ∈ Ex univ univ (n+1)):
    ∃ L: C(X,DL (north (n+1))),Nonempty (Patches A f L 1) ∧
      ∃ r: ℕ,0 < r ∧ r • cloop L = 0:=by
  obtain ⟨ε,he,h⟩:=hopf_collapse R A hA f hf hz hc (o:=north (n+1))
    isClosed_singleton.isOpen_compl
  have hδ: 0 < min ε (1/2):=lt_min he (by norm_num)
  obtain ⟨L,h1,h2,hr⟩:=h (capsule hδ (min_le_right _ _))
    (fun x hx ↦ capsule_far _ _ _ ((min_le_left _ _).trans hx))
  exact ⟨L,patches_one hA hf hδ _ L h1 h2,hr⟩
end MGa
end
noncomputable section
namespace MGa
open OMA.S_mo_362233 Function Set Filter
open scoped Manifold ContDiff Topology
open scoped unitInterval
def halve (b: ℝ) (p: Plane): Plane:=((1/2) * p.1 + b/2,p.2)
lemma up_halve (b: ℝ) (p: Plane): Up (halve b) p:=by
  have h: Up (fun x: ℝ ↦ 1/2 * x + b/2) p.1:=by
    refine ⟨by fun_prop,?_⟩
    have d:=((hasFDerivAt_id (𝕜:=ℝ) p.1).const_smul ((1:ℝ)/2)).add_const (b/2)
    erw [d.fderiv]
    change 0 < LinearMap.det (((1:ℝ)/2) • (LinearMap.id: ℝ →ₗ[ℝ] ℝ))
    simp
  exact h.prod (Up.id p.2)
lemma halve_inj (b: ℝ): Injective (halve b):=by
  intro p q h
  apply Prod.ext
  · have H:=congrArg Prod.fst h
    simp only [halve] at H
    linarith
  · have e:=congrArg Prod.snd h
    exact e
lemma inside_halve {p: Plane} (h: inside p) {b: ℝ} (hb: b ∈ I):
    inside (halve b p):=by
  exact ⟨by dsimp [halve]; linarith [h.1,hb.1],
    by dsimp [halve]; linarith [h.2.1,hb.2],h.2.2⟩
lemma sep_halve {p q: Plane} (hp: inside p) (hq: inside q):
    halve 0 p ≠ halve 1 q:=by
  intro e
  have H:=congrArg Prod.fst e
  simp only [halve] at H
  linarith [hp.2.1,hq.1]
def stretchSq (b: ℝ) (s: Square): Square:=update s 0 (clamp (2 * (s 0: ℝ) - b))
lemma halve_stretchSq {s: Square} {b: ℝ} (h: 2 * (s 0: ℝ) - b ∈ I):
    halve b (unSq (stretchSq b s)) = unSq s:=by
  apply Prod.ext
  · simp [halve,unSq,stretchSq,clamp,projIcc_of_mem zero_le_one h]
    <;> ring
  · simp [halve,unSq,stretchSq]
lemma stretchSq_halve {p: Plane} (hp: inside p) {b: ℝ} (hb: b ∈ I):
    stretchSq b (sq (halve b p)) = sq p:=by
  have h: (sq (halve b p) 0: ℝ) = 1/2 * p.1 + b/2:=
    congrArg Prod.fst (inside_sq (inside_halve hp hb))
  funext i
  fin_cases i
  · simp only [stretchSq,update_self,h,show 2 * (1/2*p.1+b/2)-b = p.1 by ring]
    rfl
  · simp [stretchSq,sq,halve]
variable {X: Type} [TopologicalSpace X] {n r: ℕ} {A: Set X} {F: X → E n}
  {L M: C(X,DL (north n))}
lemma plus_eval (s: Square) (x: X): dadd L M x s =
    if (s 0: ℝ) ≤ 1/2 then L x (stretchSq 0 s) else M x (stretchSq 1 s):=by
  change GenLoop.transAt 0 (L x) (M x) s = _
  simp only [GenLoop.transAt,GenLoop.coe_copy,stretchSq,clamp,sub_zero]
lemma plus_left (x: X) {p: Plane} (hp: inside p):
    dadd L M x (sq (halve 0 p)) = L x (sq p):=by
  have h: (sq (halve 0 p) 0: ℝ) = 1/2 * p.1 + 0/2:=
    congrArg Prod.fst (inside_sq (inside_halve hp unitInterval.zero_mem))
  rw [plus_eval,if_pos (by linarith [hp.2.1]),stretchSq_halve hp unitInterval.zero_mem]
lemma plus_right (x: X) {p: Plane} (hp: inside p):
    dadd L M x (sq (halve 1 p)) = M x (sq p):=by
  have h: (sq (halve 1 p) 0: ℝ) = 1/2 * p.1+1/2:=
    congrArg Prod.fst (inside_sq (inside_halve hp unitInterval.one_mem))
  rw [plus_eval,if_neg (by linarith [hp.1]),stretchSq_halve hp unitInterval.one_mem]
lemma sq_unSq (s: Square): sq (unSq s) = s:=by
  funext i
  fin_cases i
  · exact Subtype.ext (congrArg Subtype.val (projIcc_of_mem zero_le_one (s 0).property))
  · exact Subtype.ext (congrArg Subtype.val (projIcc_of_mem zero_le_one (s 1).property))
def moreQ (D: Patches A F L 1) (C: Patches A F M r): Fin (r+1) → Plane → Plane:=
  Fin.cases (halve 0 ∘ D.q 0) (fun i ↦ halve 1 ∘ C.q i)
lemma moreQ_inj (D: Patches A F L 1) (C: Patches A F M r):
    Injective (fun i ↦ moreQ D C i 0):=by
  intro i j h
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [moreQ,Fin.cases_zero,Fin.cases_succ,comp_apply] at h
  · rfl
  · exact (sep_halve (D.bd _) (C.bd _) h).elim
  · exact (sep_halve (D.bd _) (C.bd _) h.symm).elim
  · exact congrArg Fin.succ (C.inj (halve_inj 1 h))
lemma plus_south (D: Patches A F L 1) (C: Patches A F M r) (s: Square) (x: X):
    South (dadd L M x s) ↔ (∃ i,unSq s = moreQ D C i 0) ∧ x ∈ A ∧ F x = 0:=by
  constructor
  · rw [plus_eval]
    split
    · intro h
      obtain ⟨⟨i,hi⟩,hx⟩:=(D.zero _ _).mp h
      have ht: 2 * (s 0: ℝ) - 0 ∈ I:=
        ⟨by linarith [(s 0).2.1],by linarith⟩
      have hz:=halve_stretchSq ht
      rw [hi,Subsingleton.elim i 0] at hz
      exact ⟨⟨0,hz.symm⟩,hx⟩
    · intro h
      obtain ⟨⟨i,hi⟩,hx⟩:=(C.zero _ _).mp h
      have ht: 2 * (s 0: ℝ) - 1 ∈ I:=
        ⟨by linarith,by linarith [(s 0).2.2]⟩
      have hz:=halve_stretchSq ht
      rw [hi] at hz
      exact ⟨⟨i.succ,hz.symm⟩,hx⟩
  · rintro ⟨⟨i,hi⟩,hx⟩
    rw [← sq_unSq s,hi]
    cases i using Fin.cases with
    | zero =>
      rw [show moreQ D C 0 0 = halve 0 (D.q 0 0) from rfl,plus_left _ (D.bd _)]
      exact (D.zero _ _).mpr ⟨⟨0,inside_sq (D.bd _)⟩,hx⟩
    | succ i =>
      rw [show moreQ D C i.succ 0 = halve 1 (C.q i 0) from rfl,plus_right _ (C.bd _)]
      exact (C.zero _ _).mpr ⟨⟨i,inside_sq (C.bd _)⟩,hx⟩
lemma Patches.interior (D: Patches A F L r) (i: Fin r) (x: X):
    ∀ᶠ p: Plane × X in 𝓝 (0,x),inside (D.q i p.1):=
  ((D.pos i 0).1.continuousAt.comp (f:=Prod.fst) (x:=((0:Plane),x)) continuous_fst.continuousAt).eventually
    (inside_open.eventually_mem (D.bd i))
def Patches.add (D: Patches A F L 1) (C: Patches A F M r):
    Patches A F (dadd L M) (r+1) where
  q:=moreQ D C
  pos:=by
    intro i p
    cases i using Fin.cases with
    | zero => exact (up_halve 0 _).comp (D.pos 0 p)
    | succ j => exact (up_halve 1 _).comp (C.pos j p)
  bd:=by
    intro i
    cases i using Fin.cases with
    | zero => exact inside_halve (D.bd 0) unitInterval.zero_mem
    | succ j => exact inside_halve (C.bd j) unitInterval.one_mem
  inj:=moreQ_inj D C
  zero:=plus_south D C
  near:=by
    intro i x hx h
    cases i using Fin.cases with
    | zero =>
      filter_upwards [D.interior 0 x,D.near 0 x hx h] with p hp he
      change (dadd L M p.2 (sq (halve 0 (D.q 0 p.1)))).val.1 = _
      rw [plus_left _ hp,he]
    | succ j =>
      filter_upwards [C.interior j x,C.near j x hx h] with p hp he
      change (dadd L M p.2 (sq (halve 1 (C.q j p.1)))).val.1 = _
      rw [plus_right _ hp,he]
lemma Patches.times (D: Patches A F L 1) (r: ℕ):
    ∃ M: C(X,DL (north n)),Nonempty (Patches A F M r) ∧ cloop M = r • cloop L:=by
  induction r with
  | zero =>
    refine ⟨dzero X _,⟨⟨Fin.elim0,(fun i ↦ i.elim0),(fun i ↦ i.elim0),injective_of_subsingleton _,
      fun s x ↦ ?_,(fun i ↦ i.elim0)⟩⟩,by simp⟩
    change South (north n) ↔ _
    simp [not_south]
  | succ r ih =>
    obtain ⟨M,⟨C⟩,hm⟩:=ih
    exact ⟨dadd L M,⟨D.add C⟩,by rw [cloop_add,hm,succ_nsmul,add_comm]⟩
open MGe MTo
theorem hom_patches [CompactSpace X] [T2Space X] {B: Type} [NormedAddCommGroup B]
    [NormedSpace ℝ B] (R: NRetract X B) (hA: IsOpen A) (f: X → E (n+1))
    (hf: Continuous f) (hz: ∀ x ∈ frontier A,f x ≠ 0)
    (hc: cut A (Ω f) ∈ Ex univ univ (n+1)):
    ∃ (r: ℕ) (M: C(X,DL (north (n+1)))),0 < r ∧ Nonempty (Patches A f M r) ∧
      M.Homotopic (dzero X _):=by
  obtain ⟨L,⟨D⟩,r,hr,he⟩:=lift_patches R hA f hf hz hc
  obtain ⟨M,hM,h⟩:=D.times r
  exact ⟨r,M,hr,hM,cloop_eq.mp (h.trans he)⟩
end MGa
end
noncomputable section
namespace MGa
open OMA.S_mo_362233 Function Set Filter
open scoped Manifold ContDiff Topology
open scoped unitInterval
abbrev Scene (X: Type):=ℝ × (Plane × X)
variable {X Y: Type} [TopologicalSpace X] [TopologicalSpace Y]
  {n m r: ℕ} {L: C(X,DL (north n))} {A: Set X} {F: X → E n}
def film (H: L.Homotopy (dzero X _)) (x: Scene X): air n:=
  H (clamp (|x.1| - 1),x.2.2) (sq x.2.1)
lemma film_cont (H: L.Homotopy (dzero X _)): Continuous (film H):=by
  have h: Continuous (fun x: Scene X ↦ H (clamp (|x.1| - 1),x.2.2)):=
    H.continuous.comp ((clamp_cont.comp (continuous_fst.abs.sub continuous_const)).prodMk
      (continuous_snd.comp continuous_snd))
  exact (continuous_subtype_val.comp h).eval
    (sq_cont.comp (continuous_fst.comp continuous_snd))
lemma film_start (H: L.Homotopy (dzero X _)) {t: ℝ} (ht: |t| ≤ 1) (p: Plane) (x: X):
    film H (t,p,x) = L x (sq p):=by
  have h: clamp (|t|-1) = 0:=projIcc_of_le_left _ (sub_nonpos.mpr ht)
  simp only [film,h,H.apply_zero]
lemma film_stop (H: L.Homotopy (dzero X _)) {x: Scene X} (hx: South (film H x)):
    |x.1| < 2 ∧ inside x.2.1:=by
  constructor
  · by_contra! hn
    have h: clamp (|x.1|-1) = 1:=projIcc_of_right_le _ (by linarith)
    rw [film,h,H.apply_one] at hx
    exact not_south hx
  · apply inside_of_sq
    by_contra h
    have e: film H x = north n:=(H _).property _ (unSq_edge h)
    rw [e] at hx
    exact not_south hx
lemma closed_south: IsClosed {z: air n | South z}:=by
  have h: {z: air n | South z} = {z: air n | z.val.2 ≤ 0} ∩
      {z: air n | z.val.1 = 0}:=by
    ext z
    exact ⟨fun hz ↦ ⟨hz.1.le,hz.2⟩,fun hz ↦
      ⟨lt_of_le_of_ne hz.1 (fun he ↦ z.2 (Prod.ext hz.2 he)),hz.2⟩⟩
  rw [h]
  exact (isClosed_le (by fun_prop) continuous_const).inter
    (isClosed_eq (by fun_prop) continuous_const)
lemma film_compact [CompactSpace X] (H: L.Homotopy (dzero X _)):
    IsCompact {x | South (film H x)}:=by
  have h:=(isCompact_Icc (a:=(-2:ℝ)) (b:=2)).prod
    (((isCompact_Icc (a:=(0:ℝ)) (b:=1)).prod
      (isCompact_Icc (a:=(0:ℝ)) (b:=1))).prod (isCompact_univ (X:=X)))
  refine h.of_isClosed_subset (closed_south.preimage (film_cont H)) ?_
  intro x hx
  obtain ⟨ht,hp,hq,hu,hv⟩:=film_stop H hx
  exact ⟨abs_le.mp ht.le,⟨⟨hp.le,hq.le⟩,hu.le,hv.le⟩,trivial⟩
abbrev Zoom (n m: ℕ):=(Plane × E n) ≃L[ℝ] E (m+1)
def zoom (n: ℕ): Zoom n (n+1):=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Plane,E,Module.finrank_prod]; omega)
def stage (H: L.Homotopy (dzero X _)): Set (Scene X):={x | (film H x).val.2 < 0}
def track (J: Zoom n m) (H: L.Homotopy (dzero X _)) (x: Scene X): E (m+1):=
  J (film H x).val.1
lemma stage_open (H: L.Homotopy (dzero X _)): IsOpen (stage H):=
  isOpen_lt (continuous_subtype_val.comp (film_cont H)).snd continuous_const
lemma track_cont (J: Zoom n m) (H: L.Homotopy (dzero X _)): Continuous (track J H):=
  J.continuous.comp (continuous_subtype_val.comp (film_cont H)).fst
lemma track_iff (J: Zoom n m) (H: L.Homotopy (dzero X _)) (x: Scene X):
    x ∈ stage H ∧ track J H x = 0 ↔ South (film H x):=by
  simp only [track,map_eq_zero_iff J J.injective]
  rfl
lemma track_compact [CompactSpace X] (J: Zoom n m) (H: L.Homotopy (dzero X _)):
    IsCompact (stage H ∩ track J H ⁻¹' {0}):=by
  rw [show stage H ∩ track J H ⁻¹' {0} = {x | South (film H x)} by
    ext x; exact track_iff J H x]
  exact film_compact H
lemma Patches.track_zero (D: Patches A F L r) (J: Zoom n m)
    (H: L.Homotopy (dzero X _)) (p: Plane) (x: X):
    (0,p,x) ∈ stage H ∧ track J H (0,p,x) = 0 ↔
    (∃ i,p = D.q i 0) ∧ x ∈ A ∧ F x = 0:=by
  rw [track_iff,film_start H (by simp),D.zero]
  refine and_congr_left (fun _ ↦ ⟨?_,?_⟩)
  · rintro ⟨i,h⟩
    have hi: inside (unSq (sq p)):=h.symm ▸ D.bd i
    rw [inside_sq (inside_of_sq hi)] at h
    exact ⟨i,h⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,inside_sq (D.bd i)⟩
def display (q: Plane → Plane) (f: E n × Y → X) (J: Zoom n m)
    (x: E (m+1) × ℝ × Y): Scene X:=
  (x.2.1,q (J.symm x.1).1,f ((J.symm x.1).2,x.2.2))
lemma display_zero (q: Plane → Plane) (f: E n × Y → X) (J: Zoom n m)
    (t: ℝ) (y: Y): display q f J (0,t,y) = (t,q 0,f (0,y)):=by
  simp [display]
lemma Patches.track_near (D: Patches A F L r) (J: Zoom n m)
    (H: L.Homotopy (dzero X _)) (i: Fin r) (f: E n × Y → X) (y: Y)
    (ha: f (0,y) ∈ A) (hf: ContinuousAt f (0,y))
    (he: (F ∘ f) =ᶠ[𝓝 (0,y)] Prod.fst):
    (track J H ∘ display (D.q i) f J) =ᶠ[𝓝 (0,0,y)] Prod.fst:=by
  let b (x: E (m+1) × ℝ × Y): E n × Y:=((J.symm x.1).2,x.2.2)
  have hb: Tendsto b (𝓝 (0,0,y)) (𝓝 (0,y)):=by
    simpa [b] using (show Continuous b by unfold b; fun_prop).tendsto (0,0,y)
  have hu: Tendsto (fun x: E (m+1) × ℝ × Y ↦ ((J.symm x.1).1,f (b x)))
      (𝓝 (0,0,y)) (𝓝 (0,f (0,y))):=by
    have h:=(J.symm.continuous.comp
      (continuous_fst (Y:=ℝ × Y))).fst.tendsto (0,0,y)
    simp only [comp_apply,map_zero,Prod.fst_zero] at h
    exact h.prodMk_nhds (hf.tendsto.comp hb)
  have ht: ∀ᶠ x: E (m+1) × ℝ × Y in 𝓝 (0,0,y),|x.2.1| < 1:=
    ((continuous_fst.comp continuous_snd).abs.tendsto _).eventually (gt_mem_nhds (by simp))
  filter_upwards [hu.eventually (D.near i _ ha he.eq_of_nhds),hb.eventually he,ht]
    with x h e ht'
  change (L (f (b x)) (sq (D.q i (J.symm x.1).1))).val.1 =
    ((J.symm x.1).1,F (f (b x))) at h
  change F (f (b x)) = (J.symm x.1).2 at e
  change J (film H (x.2.1,D.q i (J.symm x.1).1,f (b x))).val.1 = x.1
  rw [film_start H ht'.le,h,e,J.apply_symm_apply]
variable {d: ℕ}
def reorder (J: Zoom n m) (d: ℕ): Scene (E n × E d) ≃L[ℝ] E (m+1) × ℝ × E d where
  toFun x:=(J (x.2.1,x.2.2.1),x.1,x.2.2.2)
  invFun y:=(y.2.1,(J.symm y.1).1,(J.symm y.1).2,y.2.2)
  map_add' x y:=by
    simp only [Prod.fst_add,Prod.snd_add]
    rw [← Prod.mk_add_mk,map_add]
    rfl
  map_smul' c x:=by
    simp only [Prod.smul_fst,Prod.smul_snd,RingHom.id_apply]
    change (J (c • (x.2.1,x.2.2.1)),_,_) = _
    rw [map_smul]
    rfl
  left_inv x:=by simp
  right_inv y:=by simp
  continuous_toFun:=by fun_prop
  continuous_invFun:=by fun_prop
def theater (P: AtlasF X (E n × E d)) (J: Zoom n m):=
  ((AtlasF.flat ℝ).prod ((AtlasF.flat Plane).prod P)).model (reorder J d)
lemma display_up (P: AtlasF X (E n × E d)) (Q: AtlasF Y (E d)) (J: Zoom n m)
    {q: Plane → Plane} {f: E n × Y → X} (z: E (m+1) × ℝ × Y)
    (hq: Up q (J.symm z.1).1)
    (hf: LocalUp ((AtlasF.flat (E n)).prod Q) P f ((J.symm z.1).2,z.2.2)):
    LocalUp ((AtlasF.flat (E (m+1))).prod ((AtlasF.flat ℝ).prod Q)) (theater P J)
      (display q f J) z:=by
  have hq': LocalUp (AtlasF.flat Plane) (AtlasF.flat Plane) q (J.symm z.1).1:=
    ⟨hq.1.continuousAt,hq⟩
  have h:=((LocalUp.refl (AtlasF.flat ℝ) z.2.1).prod (hq'.prod hf)).2.model (reorder J d)
  refine ⟨?_,?_⟩
  · exact continuousAt_snd.fst.prodMk
      ((hq'.1.comp (f:=fun z: E (m+1) × ℝ × Y ↦ (J.symm z.1).1) (x:=z) ((J.symm.continuous.comp continuous_fst).fst.continuousAt)).prodMk
      (hf.1.comp (f:=fun z: E (m+1) × ℝ × Y ↦ ((J.symm z.1).2,z.2.2)) (x:=z) ((J.symm.continuous.comp continuous_fst).snd.prodMk
        (continuous_snd.comp continuous_snd)).continuousAt))
  · change Up _ (reorder J d (z.2.1,(J.symm z.1).1,(J.symm z.1).2,Q.e z.2.2 z.2.2)) at h
    rw [show reorder J d (z.2.1,(J.symm z.1).1,(J.symm z.1).2,Q.e z.2.2 z.2.2) =
        (z.1,z.2.1,Q.e z.2.2 z.2.2) from Prod.ext (J.apply_symm_apply _) rfl] at h
    exact h
lemma theater_time (P: AtlasF X (E n × E d)) (J: Zoom n m) (x: Scene X):
    (theater P J).Smooth Prod.fst x:=by
  change ContDiffAt ℝ ∞ (fun z: E (m+1) × ℝ × E d ↦ z.2.1)
    ((theater P J).e x x)
  fun_prop
lemma Patches.display_zero (D: Patches A F L r) (J: Zoom n m) (q: E n × Y → X)
    (H: L.Homotopy (dzero X _)) (i: Fin r) (y: Y)
    (ha: q (0,y) ∈ A) (he: F (q (0,y)) = 0):
    display (D.q i) q J (0,0,y) ∈ stage H ∧
      track J H (display (D.q i) q J (0,0,y)) = 0:=by
  rw [MGa.display_zero,D.track_zero]
  exact ⟨⟨i,rfl⟩,ha,he⟩
end MGa
end
noncomputable section
namespace MGa
open OMA.S_mo_362233 Function Set Filter
open scoped Manifold ContDiff Topology
open scoped unitInterval
variable {X Y A B: Type} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
lemma LocalUp.projection {P: AtlasF X (A × B)} {Q: AtlasF Y B}
    {F: X → A} {f: A × Y → X} {z: A × Y}
    (hf: LocalUp ((AtlasF.flat A).prod Q) P f z)
    (he: (F ∘ f) =ᶠ[𝓝 z] Prod.fst):
    P.Smooth F (f z) ∧ Regular P F (f z):=by
  obtain ⟨a,ha,heq⟩:=hf.chart
  have h:=(hf.congr heq).inverse ha
  rw [← heq.eq_of_nhds]
  let b:=P.e (a z)
  have hb:=P.mem (a z)
  let g:=((AtlasF.flat A).prod Q).e (a.symm (a z)) ∘ a.symm ∘ b.symm
  have hg: Up g (b (a z)):=h.2
  have ev: F ∘ b.symm =ᶠ[𝓝 (b (a z))] (ContinuousLinearMap.fst ℝ A B) ∘ g:=by
    have h₁:=back_tendsto hb
    have h₂:=(back_tendsto ha).comp h₁
    filter_upwards [h₂.eventually he,h₂.eventually heq,
      h₁.eventually (a.eventually_right_inverse (a.map_source ha))] with x hx hx' hx''
    change F (b.symm x) = (a.symm (b.symm x)).1
    change F (f (a.symm (b.symm x))) = (a.symm (b.symm x)).1 at hx
    rw [← show a (a.symm (b.symm x)) = f (a.symm (b.symm x)) from hx',hx''] at hx
    exact hx
  obtain ⟨L,hL⟩:=hg.hasDeriv
  refine ⟨(contDiffAt_fst.comp _ hg.1).congr_of_eventuallyEq ev,?_⟩
  change Surjective (fderiv ℝ (F ∘ b.symm) (b (a z)))
  rw [ev.fderiv_eq,((ContinuousLinearMap.fst ℝ A B).hasFDerivAt.comp _ hL).fderiv]
  exact (show Surjective (ContinuousLinearMap.fst ℝ A B) from
    fun x ↦ ⟨(x,0),rfl⟩).comp L.surjective
def Tubular (P: AtlasF X (A × B)) (Q: AtlasF Y B) (F: X → A)
    (f: A × Y → X) (y: Y): Prop:=
  (∀ᶠ z in 𝓝 ((0:A),y),LocalUp ((AtlasF.flat A).prod Q) P f z) ∧
    (F ∘ f) =ᶠ[𝓝 (0,y)] Prod.fst
lemma Tubular.reg {P: AtlasF X (A × B)} {Q: AtlasF Y B} {F: X → A}
    {f: A × Y → X} {y: Y} (h: Tubular P Q F f y):
    ∀ᶠ x in 𝓝 (f (0,y)),P.Smooth F x ∧ (F x = 0 → Regular P F x):=by
  rw [← h.1.self_of_nhds.map_nhds,eventually_map]
  filter_upwards [h.1,h.2.eventuallyEq_nhds] with z hz he
  exact ⟨(hz.projection he).1,fun _ ↦ (hz.projection he).2⟩
lemma Tubular.congr {P: AtlasF X (A × B)} {Q: AtlasF Y B} {F G: X → A}
    {f: A × Y → X} {y: Y} (h: Tubular P Q F f y) (he: G =ᶠ[𝓝 (f (0,y))] F):
    Tubular P Q G f y:=
  ⟨h.1,(he.comp_tendsto h.1.self_of_nhds.1.tendsto).trans h.2⟩
def Cuff (P: AtlasF X (ℝ × B)) (Q: AtlasF Y B) (h: X → ℝ)
    (f: ℝ × Y → X): Prop:=
  ∀ y,∀ᶠ z in 𝓝 ((0:ℝ),y),LocalUp ((AtlasF.flat ℝ).prod Q) P f z ∧ h (f z) = z.1
lemma Tubular.cuff {P: AtlasF X (A × ℝ × B)} {Q: AtlasF Y B} {F: X → A}
    {U: Set X} (hU: IsOpen U) (a: Slices P U F) {h: X → ℝ}
    (f: A × ℝ × Y → X) (hm: ∀ y,f (0,0,y) ∈ U)
    (ht: ∀ y,Tubular P ((AtlasF.flat ℝ).prod Q) F f (0,y))
    (he: ∀ z,h (f (0,z)) = z.1):
    ∃ g: ℝ × Y → Level U F,Cuff a.atlas Q (h ∘ Subtype.val) g ∧
      ∀ y,(g (0,y)).val = f (0,0,y):=by
  classical
  have ev (y: Y): ∀ᶠ z in 𝓝 ((0:ℝ),y),f (0,z) ∈ U ∧ F (f (0,z)) = 0:=by
    have t: Tendsto (fun z: ℝ × Y ↦ ((0:A),z)) (𝓝 (0,y)) (𝓝 (0,0,y)):=
      continuousAt_const.tendsto.prodMk_nhds tendsto_id
    exact (t.eventually ((ht y).1.self_of_nhds.1.eventually
      (hU.eventually_mem (hm y)))).and (t.eventually (ht y).2)
  let g (z: ℝ × Y): Level U F:=if hv: f (0,z) ∈ U ∧ F (f (0,z)) = 0 then ⟨_,hv⟩
    else ⟨_,(ev z.2).self_of_nhds⟩
  have eg (y: Y): (fun z ↦ (g z).val) =ᶠ[𝓝 (0,y)] fun z ↦ f (0,z):=by
    filter_upwards [ev y] with z hz
    simp [g,hz]
  refine ⟨g,fun y ↦ ?_,fun y ↦ (eg y).eq_of_nhds⟩
  have t: Tendsto (fun z: ℝ × Y ↦ ((0:A),z)) (𝓝 (0,y)) (𝓝 (0,0,y)):=
    continuousAt_const.tendsto.prodMk_nhds tendsto_id
  filter_upwards [t.eventually (ht y).1,t.eventually (ht y).2.eventuallyEq_nhds,
    (eg y).eventuallyEq_nhds] with z hz he' hg
  exact ⟨hz.slice a he' hg,(congrArg h (show (g z).val = f (0,z) from
    (show (fun z ↦ (g z).val) =ᶠ[𝓝 z] fun z ↦ f (0,z) from hg).eq_of_nhds)).trans (he z)⟩
variable {n m d r: ℕ} {V: Set X} {F: X → E n} {L: C(X,DL (north n))}
    {P: AtlasF X (E n × E d)} {Q: AtlasF Y (E d)}
lemma Tubular.display {f: E n × Y → X} {y: Y} (ht: Tubular P Q F f y)
    (D: Patches V F L r) (J: Zoom n m) (H: L.Homotopy (dzero X _)) (i: Fin r)
    (hm: f (0,y) ∈ V):
    Tubular (theater P J) ((AtlasF.flat ℝ).prod Q) (track J H)
      (MGa.display (D.q i) f J) (0,y):=by
  refine ⟨?_,D.track_near J H i f y hm ht.1.self_of_nhds.1 ht.2⟩
  let b (z: E (m+1) × ℝ × Y):=((J.symm z.1).2,z.2.2)
  have hb: Tendsto b (𝓝 (0,0,y)) (𝓝 (0,y)):=by
    simpa [b] using (show Continuous b by unfold b; fun_prop).tendsto (0,0,y)
  filter_upwards [hb.eventually ht.1] with z hz
  exact display_up P Q J z (D.pos i _) hz
def Produced (P: AtlasF X (E n × E d)) (V: Set X) (F: X → E n) (r: ℕ): Prop:=
  ∃ (W: Type) (_: TopologicalSpace W) (_: T2Space W) (_: CompactSpace W)
    (T: AtlasF W (ℝ × E d)) (h: W → ℝ) (b: W → Scene X) (q: Fin r → Plane),
    (∀ x,T.Smooth h x) ∧ Injective b ∧ Injective q ∧
    (∀ w,h w = 0 → ∃ i x,x ∈ V ∧ F x = 0 ∧ b w = (0,q i,x)) ∧
    ∀ (Y: Type) [TopologicalSpace Y] (Q: AtlasF Y (E d)) (f: E n × Y → X),
      (∀ y,f (0,y) ∈ V) → (∀ y,Tubular P Q F f y) →
      ∀ i,∃ g,Cuff T Q h g ∧ ∀ y,b (g (0,y)) = (0,q i,f (0,y))
def Covered (P: AtlasF X (E n × E d)) (V: Set X) (F: X → E n): Prop:=
  ∀ x ∈ V,F x = 0 → ∃ (Y: Type) (_: TopologicalSpace Y)
    (Q: AtlasF Y (E d)) (f: E n × Y → X) (y: Y),f (0,y) = x ∧ Tubular P Q F f y
variable [T2Space X] [CompactSpace X] [SecondCountableTopology X]
lemma Patches.produce (D: Patches V F L r) (J: Zoom n m) (H: L.Homotopy (dzero X _))
    (hc: Covered P V F): Produced P V F r:=by
  let T:=theater P J
  let S:={x: Scene X | x.1 = 0}
  have hs: IsClosed S:=isClosed_eq continuous_fst continuous_const
  have reg: ∀ z ∈ stage H,z ∈ S → track J H z = 0 →
      ∀ᶠ w in 𝓝 z,T.Smooth (track J H) w ∧
        (track J H w = 0 → Regular T (track J H) w):=by
    rintro ⟨t,p,x⟩ hz (ht: t = 0) h
    subst t
    obtain ⟨⟨i,rfl⟩,hx,hx'⟩:=(D.track_zero J H p x).mp ⟨hz,h⟩
    obtain ⟨Y,_,Q,f,y,rfl,hy⟩:=hc x hx hx'
    have hh:=(hy.display D J H i hx).reg
    rwa [MGa.display_zero] at hh
  obtain ⟨G,U,hu,hg,hr,hk,he,he'⟩:=
    smooth_partial T (stage_open H) (track_cont J H) hs (track_compact J H) reg
  let W:=Level U G
  let:=compact_level hk
  let a: Slices T U G:=
    regularSlices hu (fun x _ ↦ hg x) (by simp [Module.finrank_prod]) hr
  refine ⟨W,inferInstance,inferInstance,inferInstance,a.atlas,Prod.fst ∘ Subtype.val,
    Subtype.val,fun i ↦ D.q i 0,fun w ↦ (theater_time P J w.val).slice a,
    Subtype.val_injective,D.inj,?_,?_⟩
  · rintro ⟨⟨t,p,x⟩,h⟩ (ht: t = 0)
    subst t
    obtain ⟨⟨i,rfl⟩,hx,hx'⟩:=
      (D.track_zero J H p x).mp ((he (0,p,x) rfl).mpr h)
    exact ⟨i,x,hx,hx',rfl⟩
  intro Y _ Q f hm ht i
  let g:=display (D.q i) f J
  have h₁ (y: Y): g (0,0,y) ∈ stage H ∧ track J H (g (0,0,y)) = 0:=
    D.display_zero J f H i y (hm y) (ht y).2.eq_of_nhds
  have h₂ (y: Y): Tubular T ((AtlasF.flat ℝ).prod Q) G g (0,y):=
    ((ht y).display D J H i (hm y)).congr (he' _ rfl (h₁ y).1 (h₁ y).2)
  obtain ⟨v,hv,hv'⟩:=Tubular.cuff hu a (h:=Prod.fst) g
    (fun y ↦ ((he _ rfl).mp (h₁ y)).1) h₂ (fun _ ↦ rfl)
  exact ⟨v,hv,fun y ↦ (hv' y).trans (MGa.display_zero _ _ _ _ _)⟩
open MGe MTo
theorem produce [Nonempty X] {G: X → E (n+1)} {R: AtlasF X (E (n+1) × E d)}
    (hc: Covered R V G) (hV: IsOpen V) (hg: Continuous G)
    (hz: ∀ x ∈ frontier V,G x ≠ 0)
    (he: cut V (Ω G) ∈ Ex univ univ (n+1)):
    ∃ r,0 < r ∧ Produced R V G r:=by
  obtain ⟨_,⟨S⟩⟩:=R.retract
  obtain ⟨r,M,hr,⟨D⟩,⟨H⟩⟩:=hom_patches S hV G hg hz he
  exact ⟨r,hr,D.produce (zoom _) H hc⟩
omit [CompactSpace X] [SecondCountableTopology X] [T2Space X] in
lemma Cuff.band [CompactSpace Y] {T: AtlasF X (ℝ × B)} {R: AtlasF Y B} {h: X → ℝ}
    {g: ℝ × Y → X} (hc: Cuff T R h g):
    ∃ ε > (0:ℝ),∀ t,|t| < ε → ∀ y,
      LocalUp ((AtlasF.flat ℝ).prod R) T g (t,y) ∧ h (g (t,y)) = t:=by
  let s:={z: ℝ × Y | LocalUp ((AtlasF.flat ℝ).prod R) T g z ∧ h (g z) = z.1}
  have hs: ({0}: Set ℝ) ×ˢ (univ: Set Y) ⊆ interior s:=by
    rintro ⟨t,y⟩ ⟨(ht: t = 0),-⟩
    subst t
    exact mem_interior_iff_mem_nhds.mpr (hc y)
  obtain ⟨u,v,hu,-,h₁,h₂,h₃⟩:=generalized_tube_lemma
    isCompact_singleton isCompact_univ isOpen_interior hs
  obtain ⟨ε,hε,h⟩:=Metric.mem_nhds_iff.mp (hu.mem_nhds (h₁ rfl))
  refine ⟨ε,hε,fun t ht y ↦ show (t,y) ∈ s from interior_subset (h₃ ⟨h ?_,h₂ (mem_univ y)⟩)⟩
  simpa [Metric.mem_ball,Real.dist_eq] using ht
omit [CompactSpace X] [SecondCountableTopology X] [T2Space X] in
lemma Cuff.inject {T: AtlasF X (ℝ × B)} {R: AtlasF Y B} {h: X → ℝ}
    {g: ℝ × Y → X} (hc: Cuff T R h g)
    (hi: Injective (fun y ↦ g (0,y))):
    InjOn g ({0} ×ˢ (univ: Set Y)):=by
  rintro ⟨t,x⟩ ⟨(ht: t = 0),-⟩ ⟨u,y⟩ ⟨(hu: u = 0),-⟩ he
  subst t u
  exact Prod.ext rfl (hi he)
end MGa
end
noncomputable section
namespace MGa
open OMA.S_mo_362233 Function Set Filter
open scoped Manifold ContDiff Topology
open scoped unitInterval
variable {X W: Type} [TopologicalSpace X] [TopologicalSpace W] {d n: ℕ}
abbrev stack (d: ℕ): (ℝ × E d) ≃L[ℝ] E (d+1):=Fin.consEquivL ℝ (fun _ ↦ ℝ)
abbrev AtlasF.stack (P: AtlasF W (ℝ × E d)):=P.model (MGa.stack d)
def dilate (c: ℝ) (t: ℝ):=c * t * (⟨1,2,by norm_num,by norm_num⟩: ContDiffBump (0:ℝ)) t
lemma dilate_sm (c: ℝ): ContDiff ℝ ∞ (dilate c):=
  (contDiff_const.mul contDiff_id).mul (ContDiffBump.contDiff _)
lemma dilate_eq (c t: ℝ) (ht: |t| < 1): dilate c t = c * t:=by
  unfold dilate
  rw [ContDiffBump.one_of_mem_closedBall,mul_one]
  simpa [Metric.mem_closedBall,Real.dist_eq] using ht.le
lemma dilate_lt {c: ℝ} (hc: 0 < c) (t: ℝ): |dilate c t| < 3*c:=by
  let b: ContDiffBump (0:ℝ):=⟨1,2,by norm_num,by norm_num⟩
  change |c*t*b t| < _
  by_cases h: |t| < 2
  · rw [abs_mul,abs_mul,abs_of_pos hc,abs_of_nonneg b.nonneg]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) b.le_one)
      (by nlinarith)
  rw [b.zero_of_le_dist (by simpa [b,Real.dist_eq] using le_of_not_gt h),mul_zero,abs_zero]
  positivity
lemma dilate_up {c: ℝ} (hc: 0 < c): Up (dilate c) 0:=by
  let l:=c • ContinuousLinearMap.id ℝ ℝ
  have hl: Up l 0:=by
    refine ⟨l.contDiff.contDiffAt,?_⟩
    rw [l.hasFDerivAt.fderiv]
    change 0 < LinearMap.det (c • (LinearMap.id: ℝ →ₗ[ℝ] ℝ))
    simpa [LinearMap.det_smul]
  apply hl.congr
  filter_upwards [continuousAt_id.abs.eventually (gt_mem_nhds
    (show |id (0:ℝ)| < 1 by simp))] with t ht
  exact dilate_eq c t ht
variable {P: AtlasF W (ℝ × E d)} {Q: AtlasF X (E d)} {g: ℝ × X → W} {h: W → ℝ}
def Band (P: AtlasF W (ℝ × E d)) (Q: AtlasF X (E d)) (h: W → ℝ) (g: ℝ × X → W)
    (c: ℝ): Prop:=
  ∀ t,|t| < 3*c → ∀ x,
    LocalUp ((AtlasF.flat ℝ).prod Q) P g (t,x) ∧ h (g (t,x)) = t
def reduceTime (g: ℝ × X → W) (c: ℝ):=g ∘ Prod.map (dilate c) id
lemma reduceTime_zero (g: ℝ × X → W) (c: ℝ) (x: X):
    reduceTime g c (0,x) = g (0,x):=by simp [reduceTime,dilate]
variable {c: ℝ}
lemma Band.collar [ChartedSpace (E d) X] (hb: Band P Q h g c)
    (hc: 0 < c) (he: ∀ x,chartAt (E d) x = Q.e x):
    let:=P.stack.chart
    PositiveCollar (d:=d) (fun w ↦ h w / c) (reduceTime g c):=by
  let:=P.stack.chart
  refine ⟨fun z ↦ ?_,fun t ht x ↦ ?_,fun x ↦ ?_⟩
  · let v:=Prod.map (dilate c) (@id X)
    have hg:=(hb _ (dilate_lt hc z.1) z.2).1
    have h₁: ContMDiffAt (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E d)) 𝓘(ℝ,E (d+1)) ∞ g (v z):=by
      refine contMDiffAt_iff.mpr ⟨hg.1,?_⟩
      change ContDiffWithinAt ℝ ∞ (stack d ∘ P.e (g (v z)) ∘ g ∘
        ((OpenPartialHomeomorph.refl ℝ).prod (chartAt (E d) z.2)).symm) _
        (dilate c z.1,chartAt (E d) z.2 z.2)
      rw [he]
      exact ((stack d).contDiff.contDiffAt.comp _ hg.2.1).contDiffWithinAt
    exact h₁.comp z (((contMDiff_iff_contDiff.mpr (dilate_sm c)).comp
      contMDiff_fst).prodMk contMDiff_snd).contMDiffAt
  · change h (g (dilate c t,x)) / c = t
    rw [(hb _ (dilate_lt hc t) x).2,dilate_eq c t ht,mul_div_cancel_left₀ _ hc.ne']
  · have hu:=(LocalUp.prod (P:=AtlasF.flat ℝ) (Q:=AtlasF.flat ℝ)
      (f:=dilate c) (x:=0) ⟨(dilate_sm c).continuous.continuousAt,dilate_up hc⟩
      (LocalUp.refl Q x))
    have hg: LocalUp ((AtlasF.flat ℝ).prod Q) P (reduceTime g c) (0,x):=
      hu.comp (hb _ (dilate_lt hc 0) x).1
    dsimp only
    rw [he]
    exact (hg.model (stack d)).2.2
lemma Band.cuff (hb: Band P Q h g c) (hc: 0 < c): Cuff P Q h g:=by
  intro x
  have ht: |(0:ℝ)| < 3*c:=by simpa using (show 0 < 3*c by positivity)
  filter_upwards [continuousAt_fst.abs.eventually
    (gt_mem_nhds (show |((0:ℝ),x).1| < 3*c from ht))] with z hz
  exact hb _ hz _
lemma Band.smoothSlice [ChartedSpace (E (n+1)) X] [CompactSpace X] [Nonempty X] [T2Space W]
    {P: AtlasF W (ℝ × E (n+1))} {Q: AtlasF X (E (n+1))}
    (hb: Band P Q h g c) (hc: 0 < c) (hi: Injective fun x ↦ g (0,x))
    (L: E (n+1) ≃L[ℝ] E (n+1))
    (he: ∀ x,Q.e x = (chartAt (E (n+1)) x).transHomeomorph L.toHomeomorph):
    let:=P.stack.chart
    SmoothSlice (n:=n) (fun w ↦ h w / c) (fun x ↦ reduceTime g c (0,x)):=by
  let:=P.stack.chart
  simp only [reduceTime_zero]
  have ht:=hb.cuff hc
  have hm (x: X):=(ht x).self_of_nhds
  refine ⟨fun x ↦ ?_,fun x ↦ by simp [(hm x).2],?_⟩
  · refine contMDiffAt_iff.mpr ⟨(hm x).1.1.comp (continuousAt_const.prodMk continuousAt_id),?_⟩
    let e:=chartAt (E (n+1)) x
    let j (z: E (n+1)):=((0:ℝ),L z)
    have ht': ContDiffAt ℝ ∞ (P.e (g (0,x)) ∘ g ∘
        ((OpenPartialHomeomorph.refl ℝ).prod (Q.e x)).symm) (0,Q.e x x):=(hm x).1.2.1
    rw [he] at ht'
    have hj: ContDiffAt ℝ ∞ j (e x):=contDiffAt_const.prodMk L.contDiff.contDiffAt
    have H:=(stack (n+1)).contDiff.contDiffAt.comp _ (ht'.comp (e x) hj)
    change ContDiffWithinAt ℝ ∞ (fun z ↦ stack (n+1) (P.e (g (0,x)) (g (0,e.symm z)))) _
      (e x)
    apply (H.congr_of_eventuallyEq _).contDiffWithinAt
    filter_upwards with z
    change _ = stack (n+1) (P.e (g (0,x)) (g (0,e.symm (L.symm (L z)))))
    rw [L.symm_apply_apply]
  obtain ⟨a,ha,hs⟩:=LocalUp.tube (isCompact_singleton.prod isCompact_univ)
    (singleton_nonempty 0 |>.prod univ_nonempty) (ht.inject hi)
    (by rintro ⟨t,x⟩ ⟨(rfl: t = 0),-⟩; exact (hm x).1)
  let V:=a.target ∩ a.symm ⁻¹' {z | |z.1| < 3*c}
  have hv: IsOpen V:=a.isOpen_inter_preimage_symm
    (isOpen_lt continuous_fst.abs continuous_const)
  have h₁ (x: X): a.symm (g (0,x)) = (0,x):=ha ▸ a.left_inv (hs ⟨rfl,trivial⟩)
  refine ⟨V,Prod.snd ∘ a.symm,hv,?_,?_,fun x ↦ congrArg Prod.snd (h₁ x)⟩
  · rintro _ ⟨x,rfl⟩
    refine ⟨ha ▸ a.map_source (hs ⟨rfl,trivial⟩),?_⟩
    change |(a.symm (g (0,x))).1| < 3*c
    rw [h₁]; simp [hc]
  intro w hw
  have h': LocalUp ((AtlasF.flat ℝ).prod Q) P a (a.symm w):=by
    rw [ha]
    exact (hb _ hw.2 _).1
  have hh:=h'.inverse (a.map_target hw.1)
  rw [a.right_inv hw.1] at hh
  apply ContMDiffAt.contMDiffWithinAt
  refine contMDiffAt_iff.mpr ⟨continuousAt_snd.comp hh.1,?_⟩
  let e:=chartAt (E (n+1)) (a.symm w).2
  have ht': ContDiffAt ℝ ∞ (((OpenPartialHomeomorph.refl ℝ).prod (Q.e (a.symm w).2)) ∘
      a.symm ∘ (P.e w).symm) (P.e w w):=hh.2.1
  rw [he,← (stack (n+1)).symm_apply_apply (P.e w w)] at ht'
  have H:=L.symm.contDiff.contDiffAt.comp _
    (contDiffAt_snd.comp _ (ht'.comp (stack (n+1) (P.e w w))
      (stack (n+1)).symm.contDiff.contDiffAt))
  change ContDiffWithinAt ℝ ∞ (fun z ↦ e (a.symm ((P.e w).symm
    ((stack (n+1)).symm z))).2) _ (stack (n+1) (P.e w w))
  apply (H.congr_of_eventuallyEq _).contDiffWithinAt
  filter_upwards with z
  exact (L.symm_apply_apply _).symm
lemma AtlasF.stack_height {P: AtlasF W (ℝ × E d)} (hs: ∀ w,P.Smooth h w) (c: ℝ):
    let:=P.stack.chart
    ContMDiff 𝓘(ℝ,E (d+1)) 𝓘(ℝ,ℝ) ∞ (fun w ↦ h w / c):=by
  let:=P.stack.chart
  intro _ w
  apply (P.stack.smooth_iff _ _).mp
  have H:=hs w
  unfold Smooth at H
  rw [← (MGa.stack d).symm_apply_apply (P.e w w)] at H
  exact (H.comp _ (MGa.stack d).symm.contDiff.contDiffAt).div_const c
lemma collar_sub [ChartedSpace (E d) X] [ChartedSpace (E (d+1)) W]
    (hs: ContMDiff 𝓘(ℝ,E (d+1)) 𝓘(ℝ,ℝ) ∞ h)
    (hg: PositiveCollar (d:=d) h g) (x: X):
    Surjective (mfderiv 𝓘(ℝ,E (d+1)) 𝓘(ℝ,ℝ) h (g (0,x))):=by
  let f (t: ℝ):=g (t,x)
  have hf: ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E (d+1)) ∞ f:=
    hg.1.comp (contMDiff_id.prodMk contMDiff_const)
  have he: h ∘ f =ᶠ[𝓝 0] id:=by
    filter_upwards [continuousAt_id.abs.eventually (gt_mem_nhds
      (show |id (0:ℝ)| < 1 by simp))] with t ht
    exact hg.2.1 t ht x
  have e:=mfderiv_comp 0 (hs.contMDiffAt.mdifferentiableAt (by simp))
    (hf.contMDiffAt.mdifferentiableAt (by simp))
  rw [he.mfderiv_eq,mfderiv_id] at e
  intro v
  exact ⟨mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E (d+1)) f 0 v,DFunLike.congr_fun e.symm v⟩
lemma Sheets.sub [ChartedSpace (E (n+1)) X] [ChartedSpace (E (n+2)) W]
    {S: Set W} {a: ℤ}
    (hs: ContMDiff 𝓘(ℝ,E (n+2)) 𝓘(ℝ,ℝ) ∞ h)
    (ht: Sheets n h S X a):
    ∀ w ∈ S,Surjective (mfderiv 𝓘(ℝ,E (n+2)) 𝓘(ℝ,ℝ) h w):=by
  rcases ht with ⟨-,rfl⟩ | ⟨-,r,e,-,rfl,-,-,b,_,_,hp⟩
  · simp
  rintro _ ⟨⟨i,x⟩,rfl⟩
  exact collar_sub hs (hp i) x
end MGa
end
noncomputable section
namespace MGa
open OMA.S_mo_362233 Function Set Filter
open scoped Manifold ContDiff Topology
open scoped unitInterval
variable {n m r: ℕ} {X W: Type} [TopologicalSpace X] [TopologicalSpace W]
abbrev Turn (d: ℕ):=E d ≃L[ℝ] E d
def adjusted (M: ClosedM n) (L: Turn (n+1)):=(AtlasF.ofPos M.pos).model L
variable {T: AtlasF W (ℝ × E (n+1))} {h: W → ℝ} {c: ℝ}
lemma band_sheets [T2Space W] (M: ClosedM n) (L: Turn (n+1))
    (a: ℤ) (ha: 0 < a → L = ContinuousLinearEquiv.refl ℝ _)
    {J: Type} [Fintype J] (hj: Nonempty J ↔ a ≠ 0)
    (g: J → ℝ × M.X → W)
    (hi: Injective fun p: J × M.X ↦ g p.1 (0,p.2))
    (hc: 0 < c) (hb: ∀ i,Band T (adjusted M L) h (g i) c):
    let:=T.stack.chart
    Sheets n (fun w ↦ h w / c) (range fun p: J × M.X ↦ g p.1 (0,p.2)) M.X a:=by
  let:=T.stack.chart
  by_cases H: a = 0
  · refine Or.inl ⟨H,eq_empty_of_forall_notMem ?_⟩
    rintro _ ⟨p,rfl⟩
    exact hj.mp ⟨p.1⟩ H
  have:=hj.mpr H
  obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α:=J))
  let e:=(Fintype.equivFinOfCardEq hk).symm
  let f i:=reduceTime (g (e i)) c
  let Q:=adjusted M L
  refine Or.inr ⟨H,k,f,?_,?_,?_,?_,Q.chart,Q.mfd,Q.pos,?_⟩
  case refine_5 =>
    let:=Q.chart
    exact fun i ↦ (hb (e i)).collar hc (fun _ ↦ rfl)
  · rintro ⟨i,x⟩ ⟨j,y⟩ he
    simp only [rim,f,reduceTime_zero] at he
    have hh:=@hi (e i,x) (e j,y) he
    exact Prod.ext (e.injective (congrArg Prod.fst hh)) (Prod.mk.inj hh).2
  · ext w
    constructor
    · rintro ⟨⟨i,x⟩,rfl⟩
      exact ⟨(e i,x),(reduceTime_zero (g (e i)) c x).symm⟩
    rintro ⟨⟨i,x⟩,rfl⟩
    exact ⟨(e.symm i,x),by simp only [rim,f,reduceTime_zero,e.apply_symm_apply]⟩
  · exact fun i ↦ (hb _).smoothSlice hc
      (fun x y hxy ↦ congrArg Prod.snd (@hi (e i,x) (e i,y) hxy)) L (fun _ ↦ rfl)
  intro h' i
  apply (hb (e i)).collar hc
  intro x
  rw [ha h']
  exact OpenPartialHomeomorph.ext _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) rfl
variable {ι: Type} [Fintype ι] {M: ι → ClosedM n} {a: ι → ℤ}
abbrev Copy (a: ι → ℤ) (i: ι):=Fin (a i).natAbs
lemma common_band (L: ι → Turn (n+1))
    (g: ∀ i,(Fin r × Copy a i) → ℝ × (M i).X → W)
    (hg: ∀ i j,Cuff T (adjusted (M i) (L i)) h (g i j)):
    ∃ c > (0:ℝ),∀ i j,Band T (adjusted (M i) (L i)) h (g i j) c:=by
  suffices ∀ᶠ c in 𝓝[>] (0:ℝ),∀ i j,Band T (adjusted (M i) (L i)) h (g i j) c from
    ((eventually_mem_nhdsWithin).and this).exists
  refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
  obtain ⟨ε,hε,he⟩:=(hg i j).band
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0 < ε/3 by positivity))]
    with c hc
  exact fun t ht ↦ he t (ht.trans (by change c < ε/3 at hc; linarith))
open MGe MTo
structure Framing (M: ι → ClosedM n) (a: ι → ℤ)
    (P: AtlasF X (E (m+1) × E (n+1))) (V: Set X) (F: X → E (m+1)) where
  L: ι → Turn (n+1)
  pos: ∀ i,0 < a i → L i = ContinuousLinearEquiv.refl ℝ _
  f: ∀ i,Copy a i → E (m+1) × (M i).X → X
  mem: ∀ i j x,f i j (0,x) ∈ V
  tube: ∀ i j x,Tubular P (adjusted (M i) (L i)) F (f i j) x
  inj: ∀ i j k x y,f i j (0,x) = f i k (0,y) → j = k ∧ x = y
  sep: ∀ i i' j k x y,f i j (0,x) = f i' k (0,y) → i = i'
  cov: ∀ x ∈ V,F x = 0 → ∃ i j y,f i j (0,y) = x
variable {P: AtlasF X (E (m+1) × E (n+1))} {V: Set X} {F: X → E (m+1)}
lemma Framing.covered (D: Framing M a P V F): Covered P V F:=by
  intro x hx hf
  obtain ⟨i,j,y,rfl⟩:=D.cov x hx hf
  exact ⟨_,inferInstance,_,_,_,rfl,D.tube i j y⟩
lemma Framing.pack (D: Framing M a P V F) (hr: 0 < r)
    (hp: Produced P V F r): Bounds M a:=by
  classical
  obtain ⟨W,t,s,k,T,h,b,q,hs,hi,hq,h0,hg⟩:=hp
  have hh (i: ι) (j: Fin r × Copy a i):=
    hg _ _ (D.f i j.2) (D.mem i j.2) (D.tube i j.2) j.1
  choose g hg' he using hh
  obtain ⟨c,hc,hb⟩:=common_band D.L g hg'
  let S (i: ι):=range fun p: (Fin r × Copy a i) × (M i).X ↦ g i p.1 (0,p.2)
  have hc' (w: W) (hw: h w / c = 0): ∃ i,w ∈ S i:=by
    obtain ⟨j,x,hx,hf,h'⟩:=h0 w ((div_eq_zero_iff.mp hw).resolve_right hc.ne')
    obtain ⟨i,l,y,rfl⟩:=D.cov x hx hf
    exact ⟨i,((j,l),y),hi ((he i (j,l) y).trans h'.symm)⟩
  let:=T.stack.chart
  have hm:=AtlasF.stack_height hs c
  have ht (i: ι): Sheets n (fun w ↦ h w / c) (S i) (M i).X (a i):=by
    refine band_sheets (M i) (D.L i) _ (D.pos i) ?_ (g i) ?_ hc (hb i)
    · simp [Copy,nonempty_prod,Fin.pos_iff_nonempty.symm,hr,Nat.pos_iff_ne_zero,
        Int.natAbs_eq_zero,hr.ne']
    rintro ⟨j,x⟩ ⟨k,y⟩ hxy
    have e:=((he i j x).symm.trans (congrArg b hxy)).trans (he i k y)
    obtain ⟨_,h₁,h₂⟩:=Prod.mk.inj e |>.imp_right Prod.mk.inj
    obtain ⟨h₃,h₄⟩:=D.inj _ _ _ _ _ h₂
    exact Prod.ext (Prod.ext (hq h₁) h₃) h₄
  refine ⟨_,t,s,k,_,T.stack.mfd,T.stack.pos,_,hm,?_,S,?_,ht,hc'⟩
  · intro w hw
    obtain ⟨i,hwi⟩:=hc' w hw
    exact (ht i).sub hm w hwi
  intro i _ j _ hij
  apply disjoint_left.mpr
  rintro _ ⟨⟨l,x⟩,rfl⟩ ⟨⟨u,y⟩,hy⟩
  have e:=((he j u y).symm.trans (congrArg b hy)).trans (he i l x)
  exact hij (D.sep _ _ _ _ _ _ (Prod.mk.inj (Prod.mk.inj e).2).2).symm
lemma Framing.bounds [T2Space X] [CompactSpace X] [SecondCountableTopology X] [Nonempty X]
    (D: Framing M a P V F) (hv: IsOpen V) (hf: Continuous F)
    (hz: ∀ x ∈ frontier V,F x ≠ 0)
    (he: cut V (Ω F) ∈ Ex univ univ (m+1)): Bounds M a:=by
  obtain ⟨r,hr,hp⟩:=produce D.covered hv hf hz he
  exact D.pack hr hp
def merge (d: ℕ): ∀ k,(E k × E d) ≃L[ℝ] E (d+k)
  | 0 => ContinuousLinearEquiv.uniqueProd ℝ _ _
  | k+1 =>
    (((stack k).symm.prodCongr (ContinuousLinearEquiv.refl ℝ (E d))).trans
      (ContinuousLinearEquiv.prodAssoc ℝ ℝ (E k) (E d))).trans
      (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (merge d k)).trans (stack (d+k)))
lemma merge_cons (d k: ℕ) (x: E (k+1)) (y: E d):
    merge d (k+1) (x,y) = Fin.cons (x 0) (merge d k (fun i ↦ x i.succ,y)):=by
  rw [merge]
  rfl
lemma Ω_cons {d: ℕ} (f: X → E (d+1)):
    Ω f = cu (d+1) (δ (chi (po fun x ↦ f x 0))) (Ω fun x i ↦ f x i.succ):=by
  rw [Ω,MGe.ω]
lemma Ω_merge {d: ℕ} (g: X → E d): ∀ {k: ℕ} (f: X → E k),
    Ω (fun x ↦ merge d k (f x,g x)) = cu (d+k) (Ω f) (Ω g)
  | 0,f => by
    change Ω _ = cu d one (Ω g)
    rw [cu_one]
    rfl
  | k+1,f => by
    rw [Ω_cons,Ω_cons f,cu_assoc _ _ _ (by omega) (l:=d+k) (by omega) (by omega)]
    simp only [merge_cons,Fin.cons_zero,Fin.cons_succ]
    exact congrArg (cu (d+(k+1)) (δ (chi (po fun x ↦ f x 0))))
      (Ω_merge g (fun x i ↦ f x i.succ))
lemma Ω_merge_sub {d k: ℕ} (f: X → E k) (g: X → E d) (y: X) (hy: f y = 0):
    Ω (fun x ↦ merge d k (f x,g x) - merge d k (f y,g y)) =
      cu (d+k) (Ω f) (Ω fun x ↦ g x - g y):=by
  simp only [← map_sub,hy,Prod.mk_sub_mk,sub_zero]
  exact Ω_merge _ _
def AtlasF.join {d k: ℕ} (P: AtlasF X (E k × E d)):=P.model (merge d k)
lemma bounds_zero (M: ι → ClosedM n) (a: ι → ℤ) (ha: ∀ i,a i = 0): Bounds M a:=by
  let Q: AtlasF Empty (E (n+2)):=⟨Empty.elim,fun x ↦ x.elim,fun x ↦ x.elim⟩
  let:=Q.chart
  refine ⟨Empty,inferInstance,inferInstance,inferInstance,_,Q.mfd,Q.pos,fun _ ↦ 0,
    ?_,fun x ↦ x.elim,fun _ ↦ ∅,?_,fun i ↦ Or.inl ⟨ha i,rfl⟩,fun x ↦ x.elim⟩
  · intro x
    exact x.elim
  exact fun _ _ _ _ _ ↦ disjoint_bot_left
lemma Framing.nonempty (D: Framing M a P V F) {i: ι} (hi: a i ≠ 0): Nonempty X:=by
  obtain ⟨x⟩:=(inferInstance: Nonempty (M i).X)
  have ha: 0 < (a i).natAbs:=Int.natAbs_pos.mpr hi
  exact ⟨D.f i ⟨0,ha⟩ (0,x)⟩
end MGa
end
noncomputable section
namespace MGa
open OMA.S_mo_362233 Function Set Filter
open scoped Manifold ContDiff Topology
open scoped unitInterval
open MGe MTo
variable {X W: Type} [TopologicalSpace X] [TopologicalSpace W] {d k p: ℕ}
lemma shifted {a b: OpenPartialHomeomorph W (E d)} {x: W}
    (ha: x ∈ a.source) (hb: x ∈ b.source) (h: Shift a b x):
    ∃ O,IsOpen O ∧ x ∈ O ∧ Ω (fun y ↦ b y - b x) - Ω (fun y ↦ a y - a x) ∈ Ex O {x} d:=by
  have ho:=a.symm.continuousOn.isOpen_inter_preimage a.open_target b.open_source
  have hc: ContinuousOn (fun z ↦ b (a.symm z) - b x) (a.target ∩ a.symm ⁻¹' b.source):=
    (b.continuousOn.comp (a.symm.continuousOn.mono inter_subset_left)
      fun _ e ↦ e.2).sub continuousOn_const
  obtain ⟨O,_,hO,hx,he⟩:=Ω_diff ho (x₀:=a x) ⟨a.map_source ha,by
    rwa [mem_preimage,a.left_inv ha]⟩ hc (by rw [a.left_inv ha,sub_self])
    ((Up.diff h).hasFDerivAt.sub_const _) h.2
  have hu:=a.continuousOn.isOpen_inter_preimage a.open_source hO
  refine ⟨_,hu,⟨ha,hx⟩,?_⟩
  have hr:=Ex_pull (S:={a x}) (S':={x}) hu (a.continuousOn.mono inter_subset_left)
    (fun _ hy ↦ hy.2) (fun y hy ↦ a.injOn hy.1.1 ha hy.2) he
  rw [map_sub,pull_Ω,pull_Ω] at hr
  have ht:=add_mem (V_le_Ex _ {x} d (Ω_congr hu (f:=fun y ↦ b y - b x)
    (f':=fun y ↦ b (a.symm (a y)) - b x) fun y hy ↦ by rw [a.left_inv hy.1])) hr
  rwa [sub_add_sub_cancel] at ht
abbrev Pipe (X W: Type) [TopologicalSpace X] [TopologicalSpace W] (k: ℕ):=
  OpenPartialHomeomorph (E k × X) W
def coreMap (e: Pipe X W k) (x: X):=e (0,x)
def neck (e: Pipe X W k) (w: W):=(e.symm w).2
structure Tube (P: AtlasF W (E k × E d)) (Q: AtlasF X (E d))
    (e: Pipe X W k) (u: Cochain W k): Prop where
  mem: ∀ x,(0,x) ∈ e.source
  up: ∀ x,LocalUp ((AtlasF.flat (E k)).prod Q) P e (0,x)
  off: u ∈ V (univ \ range (coreMap e))
  near: u - Ω (fun y ↦ (e.symm y).1) ∈ V (range (coreMap e))
  closed: δ u ∈ V univ
namespace Tube
variable {P: AtlasF W (E k × E d)} {Q: AtlasF X (E d)} {e: Pipe X W k}
  {u: Cochain W k} (h: Tube P Q e u)
include h
lemma cont: Continuous (coreMap e):=
  continuous_iff_continuousAt.mpr fun x ↦ (e.continuousAt (h.mem x)).comp
    (continuousAt_const.prodMk continuousAt_id)
lemma target (x: X): coreMap e x ∈ e.target:=e.map_source (h.mem x)
lemma neck_eq (x: X): neck e (coreMap e x) = x:=congrArg Prod.snd (e.left_inv (h.mem x))
lemma retr [CompactSpace X] {z: Cochain W p} (hz: δ z ∈ V univ):
    z - pull (neck e) (pull (coreMap e) z) ∈ Ex (range (coreMap e)) univ p:=by
  let D (p: W × ℝ):=(p.2 • (e.symm p.1).1,neck e p.1)
  have hd: ContinuousOn D (e.target ×ˢ univ):=by
    have hc:=e.symm.continuousOn.comp (s:=e.target ×ˢ (univ: Set ℝ))
      continuous_fst.continuousOn fun _ hy ↦ hy.1
    exact (continuous_snd.continuousOn.smul hc.fst).prodMk hc.snd
  obtain ⟨U,V',ho,_,hu,hv,hs⟩:=generalized_tube_lemma (isCompact_range h.cont)
    (isCompact_Icc (a:=(0:ℝ)) (b:=1))
    (hd.isOpen_inter_preimage (e.open_target.prod isOpen_univ) e.open_source) (by
      rintro ⟨_,t⟩ ⟨⟨x,rfl⟩,_⟩
      refine ⟨⟨h.target x,trivial⟩,?_⟩
      simp only [mem_preimage,D,neck,coreMap,e.left_inv (h.mem x),smul_zero]
      exact h.mem x)
  have hc:=(continuous_fst.prodMk (cl_c.comp (continuous_snd (X:=W)))).continuousOn
    (s:=U ×ˢ univ)
  have hh (p: W × ℝ) (hp: p ∈ U ×ˢ univ):=
    hs (show (p.1,cl p.2) ∈ U ×ˢ V' from ⟨hp.1,hv ⟨cl_nn _,cl_le _⟩⟩)
  have hm:=hom_loc (G:=univ) ho (F:=fun p ↦ e (D (p.1,cl p.2)))
    (e.continuousOn.comp (hd.comp hc fun p hp ↦ (hh p hp).1) fun p hp ↦ (hh p hp).2)
    (fun _ _ _ ↦ trivial) hz
  simp only [D,cl0,cl1,zero_smul,one_smul] at hm
  have hi: z - pull (fun y ↦ e ((e.symm y).1,neck e y)) z ∈ V U:=by
    refine V_one ho fun s hs' ↦ sub_eq_zero.mpr (congrArg z (funext fun t ↦ ?_))
    exact (e.right_inv (hh (s t,0) ⟨hs' t,trivial⟩).1.1).symm
  have he:=add_mem (V_le_Ex U univ p hi) hm
  rw [sub_add_sub_cancel] at he
  exact Ex_sub hu _ he
lemma point {x: X} {w: Cochain X d} (hw: let:=Q.chart; Pt x w):
    let:=P.join.chart
    Pt (coreMap e x) (cu (d+k) u (pull (neck e) w)):=by
  let:=Q.chart
  let:=P.join.chart
  obtain ⟨hw1,O,ho,hx,hw2⟩:=hw
  have hr: ContinuousOn (neck e) e.target:=e.symm.continuousOn.snd
  refine ⟨fun y hy ↦ ?_,?_⟩
  · by_cases hi: y ∈ range (coreMap e)
    · obtain ⟨v,rfl⟩:=hi
      refine V_cur _ (V_pull hw1 e.open_target hr) _ ⟨h.target v,trivial,?_⟩
      rw [h.neck_eq,mem_singleton_iff]
      exact fun hv ↦ hy.2 (congrArg _ hv)
    exact V_cul h.off _ y ⟨trivial,hi⟩
  let a:=chartAt (E d) x
  let b:=P.join.e (coreMap e x)
  let c:=((AtlasF.flat (E k)).prod Q).join.e (0,x)
  have he: e.symm (coreMap e x) = (0,x):=e.left_inv (h.mem x)
  have hc: coreMap e x ∈ (e.symm.trans c).source:=
    ⟨h.target x,by change e.symm (coreMap e x) ∈ c.source; rw [he]; exact ((AtlasF.flat (E k)).prod Q).join.mem _⟩
  have hs:=((h.up x).inverse (h.mem x)).model (merge d k) |>.2
  rw [e.left_inv (h.mem x)] at hs
  obtain ⟨B,hB,hb,hc'⟩:=shifted (P.join.mem (coreMap e x)) hc hs
  obtain ⟨G,hG,hg,hG'⟩:=V_open (c:=u - Ω fun y ↦ (e.symm y).1)
  have ht:=hr.isOpen_inter_preimage e.open_target ho
  have hp:=Ex_pull (S':=(neck e) ⁻¹' {x}) ht (hr.mono inter_subset_left)
    (fun _ h' ↦ h'.2) (fun _ h' ↦ h'.2) hw2
  rw [map_sub,pull_Ω] at hp
  let A:=e.target ∩ neck e ⁻¹' O ∩ G ∩ B
  have ha:=(ht.inter hG).inter hB
  refine ⟨A,ha,⟨⟨⟨h.target x,by rwa [mem_preimage,h.neck_eq]⟩,
    hG' _ (h.near _ (mem_range_self _))⟩,hb⟩,?_⟩
  have h₁:=cu_Ex_r (m:=d+k) (O':=A) (S:={coreMap e x}) (by omega) hp
    (V_sub h.closed (subset_univ _)) fun y hy ↦ by
      by_cases hi: y ∈ range (coreMap e)
      · obtain ⟨v,rfl⟩:=hi
        refine Or.inr ⟨hy.1.1,fun hne hv ↦ hne ?_⟩
        rw [mem_preimage,h.neck_eq,mem_singleton_iff] at hv
        exact congrArg _ hv
      exact Or.inl (h.off _ ⟨trivial,hi⟩)
  have h₂:=V_le_Ex A {coreMap e x} _ (V_cul (n:=d+k)
    (V_sub hg fun _ (hy: _ ∈ A) ↦ hy.1.2) (Ω fun y ↦ a (neck e y) - a x))
  have h₃:=Ex_sub (O':=A) (fun _ hy ↦ hy.2) _ hc'
  have heq:=Ω_merge_sub (fun y ↦ (e.symm y).1) (fun y ↦ a (neck e y)) (coreMap e x)
    (congrArg Prod.fst he)
  rw [h.neck_eq] at heq
  change Ω (fun y ↦ merge d k ((e.symm y).1,a (neck e y)) -
    merge d k ((e.symm (coreMap e x)).1,a (neck e (coreMap e x)))) -
    Ω (fun y ↦ b y - b (coreMap e x)) ∈ Ex A {coreMap e x} (d+k) at h₃
  rw [h.neck_eq,heq] at h₃
  rw [map_sub] at h₁
  rw [map_sub,LinearMap.sub_apply] at h₂
  have h':=add_mem (add_mem h₁ h₂) h₃
  rw [sub_add_sub_cancel,sub_add_sub_cancel] at h'
  exact h'
end Tube
def Normalized (P: AtlasF X (E d)) (l: Cochain X d →ₗ[ℝ] ℝ): Prop:=
  let:=P.chart
  (∀ c ∈ Ex univ univ d,l c = 0) ∧ ∀ x w,Pt x w → l w = 1
lemma Normalized.sub {Q: AtlasF X (E d)} {l: Cochain X d →ₗ[ℝ] ℝ} (hl: Normalized Q l)
    {v w: Cochain X d} (h: v - w ∈ Ex univ univ d): l v = l w:=
  sub_eq_zero.mp ((map_sub l _ _).symm.trans (hl.1 _ h))
lemma Tube.pair [CompactSpace X] [T2Space X] {P: AtlasF W (E k × E d)}
    {Q: AtlasF X (E d)} {e: Pipe X W k} {u: Cochain W k} (h: Tube P Q e u)
    {l: Cochain W (d+k) →ₗ[ℝ] ℝ} {m: Cochain X d →ₗ[ℝ] ℝ}
    (hl: Normalized P.join l) (hm: Normalized Q m) {z: Cochain W d} (hz: δ z ∈ V univ):
    l (cu (d+k) u z) = m (pull (coreMap e) z):=by
  let:=Q.chart
  let:=P.join.chart
  have he:=cu_Ex_r (m:=d+k) (S:=univ) (by omega) (h.retr hz) h.closed fun y _ ↦ by
    by_cases hy: y ∈ range (coreMap e)
    · exact Or.inr ⟨hy,id⟩
    exact Or.inl (h.off y ⟨trivial,hy⟩)
  rw [map_sub] at he
  rw [hl.sub he]
  let μ:=l ∘ₗ cu (q:=d) (d+k) u ∘ₗ pull (neck e) - m
  suffices μ (pull (coreMap e) z) = 0 from sub_eq_zero.mp this
  have hc: pull (coreMap e) z ∈ Cy univ univ d:=
    Cy_pull (O:=univ) (S:=univ) isOpen_univ h.cont.continuousOn
      (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) ⟨fun _ hx ↦ absurd trivial hx.2,hz⟩
  obtain ⟨_,_,_,_,hp⟩:=orient Q.pos
  obtain ⟨c,he,w,hw,hcw⟩:=Submodule.mem_sup.mp (hp.span hc)
  rw [← hcw,map_add]
  have he': μ c = 0:=by
    have hh:=Ex_pull (O':=e.target) (S':=univ) (O:=univ) (S:=univ) (g:=neck e)
      e.open_target e.symm.continuousOn.snd (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) he
    have hr:=cu_Ex_r (m:=d+k) (S:=univ) (by omega) hh h.closed fun y _ ↦ by
      by_cases hy: y ∈ range (coreMap e)
      · obtain ⟨x,rfl⟩:=hy
        exact Or.inr ⟨h.target x,id⟩
      exact Or.inl (h.off y ⟨trivial,hy⟩)
    exact sub_eq_zero.mpr ((hl.1 _ hr).trans (hm.1 _ he).symm)
  rw [he',zero_add]
  clear hcw
  induction hw using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨x,_,hv⟩:=hv
    exact sub_eq_zero.mpr ((hl.2 _ _ (h.point hv)).trans (hm.2 _ _ hv).symm)
  | zero => exact map_zero _
  | add _ _ _ _ ha hb => rw [map_add,ha,hb,add_zero]
  | smul _ _ _ ha => rw [map_smul,ha,smul_zero]
end MGa
end
noncomputable section
namespace MGa
open OMA.S_mo_362233 Function Set Filter
open scoped Manifold ContDiff Topology
open scoped unitInterval
open MGe MTo
variable {X W: Type} [TopologicalSpace X] [TopologicalSpace W] {n k d: ℕ}
def flipSign (L: Turn d):=sg (LinearMap.det L.toLinearEquiv.toLinearMap)
lemma flip_sq (L: Turn d): flipSign L * flipSign L = 1:=by
  have hn: LinearMap.det L.toLinearEquiv.toLinearMap ≠ 0:=
    L.toLinearEquiv.isUnit_det'.ne_zero
  rw [flipSign,← sg_mul,sg_pos (mul_self_pos.mpr hn)]
lemma Normalized.turn {Q: AtlasF X (E d)} {l: Cochain X d →ₗ[ℝ] ℝ} (hl: Normalized Q l)
    (L: Turn d): Normalized (Q.model L) (flipSign L • l):=by
  refine ⟨fun c hc ↦ by rw [LinearMap.smul_apply,hl.1 c hc,smul_zero],?_⟩
  intro x w hw
  let a:=Q.e x
  obtain ⟨ho,O,hO,hx,he⟩:=hw
  have hn: LinearMap.det L.toLinearEquiv.toLinearMap ≠ 0:=
    L.toLinearEquiv.isUnit_det'.ne_zero
  have h:=Ω_lin (LinearMap.toMatrix' L.toLinearEquiv.toLinearMap)
    (by rwa [LinearMap.det_toMatrix'])
  rw [LinearMap.det_toMatrix'] at h
  have h':=Ex_pull (g:=fun y ↦ a y - a x) (O':=O ∩ a.source) (S':={x}) (S:={0}) (O:=univ)
    (hO.inter a.open_source) ((a.continuousOn.mono inter_subset_right).sub continuousOn_const)
    (fun _ _ ↦ trivial) (fun y hy ↦ a.injOn hy.1.2 (Q.mem x) (sub_eq_zero.mp hy.2)) h
  rw [map_sub,pull_Ω,map_smul,pull_Ω] at h'
  change w - Ω (fun y ↦ L (a y) - L (a x)) ∈ Ex O {x} d at he
  simp only [LinearMap.toMatrix'_mulVec,LinearEquiv.coe_coe,map_sub] at h'
  change Ω (fun y ↦ L (a y) - L (a x)) - flipSign L • Ω (fun y ↦ a y - a x) ∈
    Ex (O ∩ a.source) {x} d at h'
  have ht:=add_mem (Ex_sub inter_subset_left _ he) h'
  rw [sub_add_sub_cancel] at ht
  rw [LinearMap.smul_apply,← map_smul]
  refine hl.2 x _ ⟨Submodule.smul_mem _ _ ho,O ∩ a.source,hO.inter a.open_source,
    ⟨hx,Q.mem x⟩,?_⟩
  change w - flipSign L • Ω (fun y ↦ a y - a x) ∈ _ at ht
  have hh:=Submodule.smul_mem _ (flipSign L) ht
  rwa [smul_sub,smul_smul,flip_sq,one_smul] at hh
lemma signs (d: ℕ) (hd: 0 < d) (a: ℤ):
    ∃ L: Turn d,(0 < a → L = ContinuousLinearEquiv.refl ℝ _) ∧
      ∀ _: Fin a.natAbs,flipSign L = (a.sign: ℝ):=by
  by_cases h: a < 0
  · obtain ⟨L,hL⟩:=neg_det (A:=E d) (by simpa [E])
    exact ⟨L,fun hp ↦ (lt_asymm hp h).elim,fun _ ↦ by
      rw [flipSign,hL,Int.sign_eq_neg_one_of_neg h]; norm_num [sg]⟩
  refine ⟨.refl ℝ _,fun _ ↦ rfl,fun i ↦ ?_⟩
  have hp: 0 < a:=lt_of_le_of_ne (not_lt.mp h)
    (Ne.symm (mt Int.natAbs_eq_zero.mpr (Nat.ne_of_gt i.pos)))
  rw [Int.sign_eq_one_of_pos hp,Int.cast_one]
  exact sg_pos (by change 0 < LinearMap.det (LinearMap.id: E d →ₗ[ℝ] E d); simp)
variable {ι: Type} [Fintype ι] {M: ι → ClosedM n} {a: ι → ℤ}
def Fundamental (M: ClosedM n) (v: Ch M.X (n+1)):=
  bd v = 0 ∧ ∃ l,Integral (n:=n) (X:=M.X) l ∧ ∀ z,Cocycle z → ev z v = l z
structure Family (M: ι → ClosedM n) (a: ι → ℤ)
    (P: AtlasF W (E k × E (n+1))) where
  L: ι → Turn (n+1)
  pos: ∀ i,0 < a i → L i = ContinuousLinearEquiv.refl ℝ _
  sign: ∀ i (_: Copy a i),flipSign (L i) = ((a i).sign: ℝ)
  e: ∀ i,Copy a i → Pipe (M i).X W k
  mem: ∀ i j x,(0,x) ∈ (e i j).source
  up: ∀ i j x,∀ᶠ z in 𝓝 ((0: E k),x),
    LocalUp ((AtlasF.flat (E k)).prod (adjusted (M i) (L i))) P (e i j) z
  disj: ∀ i j i' j' x y,coreMap (e i j) x = coreMap (e i' j') y →
    (⟨i,j⟩: Σ i,Copy a i) = ⟨i',j'⟩
namespace Family
variable {P: AtlasF W (E k × E (n+1))} (D: Family M a P)
def core (i: ι) (j: Copy a i): C((M i).X,W):=
  ⟨coreMap (D.e i j),continuous_iff_continuousAt.mpr fun x ↦
    ((D.e i j).continuousAt (D.mem i j x)).comp (continuousAt_const.prodMk continuousAt_id)⟩
def boundary (v: ∀ i,Ch (M i).X (n+1)):=
  ∑ i,∑ j,(a i).sign • push (D.core i j) (v i)
lemma duality [CompactSpace W] [T2Space W] (v: ∀ i,Ch (M i).X (n+1))
    (hv: ∀ i,Fundamental (M i) (v i)) (hb: ∃ w,bd w = D.boundary v)
    (u: ∀ i,Copy a i → Cochain W k)
    (hu: ∀ i j,Tube P (adjusted (M i) (D.L i)) (D.e i j) (u i j)):
    (∑ i,∑ j,u i j) ∈ Ex univ univ k:=by
  let:=P.join.chart
  obtain ⟨l,hl,hp,hd,-⟩:=orient P.join.pos
  have hc: δ (∑ i,∑ j,u i j) ∈ V univ:=by
    simp only [map_sum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ (hu i j).closed
  refine (hd _ isOpen_univ k (n+1) (by omega)).1 _ hc fun z hz ↦ ?_
  obtain ⟨y,hy,-,he⟩:=MGe.lift isClosed_univ hz
  have h:=lam_Exr hl (by omega) hc he
  rw [map_sub,map_sub,sub_eq_zero] at h
  rw [← h]
  have hy': δ y ∈ V univ:=fun _ _ ↦
    ⟨univ,isOpen_univ,trivial,fun s hs _ ↦ hy _ hs⟩
  obtain ⟨w,hw⟩:=hb
  have h0:=(cocycle_iff _).mp hy w
  rw [hw,boundary] at h0
  simp only [map_sum,map_zsmul] at h0
  refine Eq.trans ?_ h0
  simp only [map_sum,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  obtain ⟨_,m,hm,hm'⟩:=hv i
  have hm0: Normalized (AtlasF.ofPos (M i).pos) m:=⟨hm.ex,hm.pt⟩
  rw [(hu i j).pair ⟨hl,hp⟩ (hm0.turn (D.L i)) hy',LinearMap.smul_apply,D.sign i j,
    ev_push,hm' _ (cocycle_pre (D.core i j) _ hy),Int.cast_smul_eq_zsmul]
  rfl
end Family
lemma on_cycle {v: Ch X (n+1)} (hv: bd v = 0) {f g: C(X,W)}
    (h: f.Homotopic g) {z: Cochain W (n+1)} (hz: Cocycle z):
    ev z (push f v) = ev z (push g v):=by
  have hc: Cocycle (pre g z - pre f z):=by
    intro s hs
    change δ (pre g z - pre f z) s = 0
    rw [map_sub,Pi.sub_apply]
    exact sub_eq_zero.mpr ((cocycle_pre g _ hz s hs).trans (cocycle_pre f _ hz s hs).symm)
  have he:=(exact_iff _).mp ((exact_germ hc).mpr (homotopic_ex h hz)) v hv
  rw [ev_sub,sub_eq_zero] at he
  rw [ev_push,ev_push,he]
lemma sum_centers (v: ∀ i,Ch (M i).X (n+1))
    (hv: ∀ i,Fundamental (M i) (v i))
    (f: ∀ i,Copy a i → C((M i).X,W))
    (g: ∀ i,C((M i).X,W))
    (hfg: ∀ i j,(f i j).Homotopic (g i))
    (hg: ∃ w,bd w = ∑ i,a i • push (g i) (v i)):
    ∃ w,bd w = ∑ i,∑ j,(a i).sign • push (f i j) (v i):=by
  obtain ⟨w,hw⟩:=hg
  rw [bd_detection]
  intro z hz
  have h:=(cocycle_iff _).mp hz w
  rw [hw] at h
  simp only [map_sum,map_zsmul] at h ⊢
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) h
  simp only [fun j ↦ on_cycle (hv i).1 (hfg i j) hz,Finset.sum_const,
    Finset.card_univ,Copy,Fintype.card_fin,← natCast_zsmul,← mul_smul,
    mul_comm _ (Int.sign _),Int.sign_mul_natAbs]
lemma Tube.make {P: AtlasF W (E k × E d)} {Q: AtlasF X (E d)}
    {e: Pipe X W k} (hm: ∀ x,(0,x) ∈ e.source)
    (hu: ∀ x,LocalUp ((AtlasF.flat (E k)).prod Q) P e (0,x))
    {A: Set W} (ha: IsOpen A) (hc: range (coreMap e) ⊆ A)
    {F: W → E k} (hf: Continuous F)
    (hz: ∀ y ∈ closure A,F y = 0 → y ∈ range (coreMap e))
    (he: ∀ x,F =ᶠ[𝓝 (coreMap e x)] (fun y ↦ (e.symm y).1)):
    Tube P Q e (cut A (Ω F)):=by
  have ho: cut A (Ω F) ∈ V (univ \ range (coreMap e)):=by
    refine V_cut' fun y hy ↦ V_Ω isOpen_univ hf.continuousOn y ⟨trivial,?_⟩
    exact fun h ↦ hy.1.2 (hz _ hy.2 h)
  have hn: cut A (Ω F) - Ω F ∈ V A:=by
    rw [← neg_sub,sub_eq_iff_eq_add'.mpr (cut_compl A (Ω F)).symm]
    exact neg_mem (V_sub (V_cut_compl _ _) (by rw [ha.isClosed_compl.closure_eq]; simp))
  refine ⟨hm,hu,ho,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    obtain ⟨O,hO,hopen,hx⟩:=mem_nhds_iff.mp (he x)
    have h:=add_mem (V_pt.mpr (hn _ (hc (mem_range_self x))))
      (V_pt.mpr (Ω_congr hopen (f:=F) (f':=fun y ↦ (e.symm y).1)
        (fun y hy ↦ hO hy) _ hx))
    rw [sub_add_sub_cancel] at h
    exact V_pt.mp h
  intro y _
  by_cases h: y ∈ range (coreMap e)
  · have h':=V_δ hn
    rw [map_sub,Ω,δ_ω,sub_zero] at h'
    exact h' y (hc h)
  exact V_δ ho y ⟨trivial,h⟩
lemma cut_union {J: Type} [Fintype J] (A: J → Set W) (h: Pairwise (fun i j ↦ Disjoint (A i) (A j)))
    (u: Cochain W k):
    cut (⋃ j,A j) u = ∑ j,cut (A j) u:=by
  classical
  funext t
  rw [Finset.sum_apply,cut_apply]
  by_cases he: t (MSm.vtx 0) ∈ ⋃ j,A j
  · rw [indicator_of_mem he]
    obtain ⟨i,hi⟩:=mem_iUnion.mp he
    rw [Finset.sum_eq_single i]
    · rw [cut_apply,indicator_of_mem hi]
    · intro j _ hn
      rw [cut_apply,indicator_of_notMem (fun hj ↦ Set.disjoint_left.mp (h hn) hj hi),zero_mul]
    simp
  rw [indicator_of_notMem he,zero_mul]
  exact (Finset.sum_eq_zero fun i _ ↦ by
    rw [cut_apply,indicator_of_notMem (fun hi ↦ he (mem_iUnion.mpr ⟨i,hi⟩)),zero_mul]).symm
end MGa
end
noncomputable section
namespace MGa
open OMA.S_mo_362233 Function Set Filter
open scoped Manifold ContDiff Topology
open scoped unitInterval
open MGe MTo
variable {W: Type} [TopologicalSpace W] {n k: ℕ} {J: Type} [Fintype J]
lemma separate_finite [NormalSpace W] (K T: J → Set W)
    (hc: ∀ i,IsClosed (K i)) (ht: ∀ i,IsOpen (T i)) (hk: ∀ i,K i ⊆ T i)
    (hd: Pairwise fun i j ↦ Disjoint (K i) (K j)):
    ∃ A: J → Set W,(∀ i,IsOpen (A i)) ∧ (∀ i,K i ⊆ A i) ∧
      (∀ i,closure (A i) ⊆ T i) ∧ Pairwise fun i j ↦ Disjoint (closure (A i)) (closure (A j)):=by
  let S (F: J → Set W) (i: J):=⋃ j: {j // j ≠ i},F j.val
  have cs (F: J → Set W) (hF: ∀ j,IsClosed (F j)) (i: J): IsClosed (S F i):=
    isClosed_iUnion_of_finite fun _ ↦ hF _
  have h (i: J): K i ⊆ (S K i)ᶜ:=by
    intro x hx he
    obtain ⟨j,hj⟩:=mem_iUnion.mp he
    exact disjoint_left.mp (hd j.property) hj hx
  choose B hb hkb hb' using fun i ↦
    normal_exists_closure_subset (hc i) (cs K hc i).isOpen_compl (h i)
  let C:=fun i ↦ closure (B i)
  have h' (i: J): K i ⊆ T i ∩ B i ∩ (S C i)ᶜ:=by
    refine subset_inter (subset_inter (hk i) (hkb i)) ?_
    intro x hx he
    obtain ⟨j,hj⟩:=mem_iUnion.mp he
    exact hb' j.val hj (mem_iUnion.mpr ⟨⟨i,j.property.symm⟩,hx⟩)
  choose A ha hka ha' using fun i ↦ normal_exists_closure_subset (hc i)
    (((ht i).inter (hb i)).inter (cs C (fun _ ↦ isClosed_closure) i).isOpen_compl) (h' i)
  refine ⟨A,ha,hka,fun i _ hx ↦ (ha' i hx).1.1,fun i j hij ↦ disjoint_left.mpr ?_⟩
  intro x hx hy
  exact (ha' i hx).2 (mem_iUnion.mpr ⟨⟨j,hij.symm⟩,subset_closure (ha' j hy).1.2⟩)
lemma extend_finite [NormalSpace W] (A: J → Set W) (hc: ∀ i,IsClosed (A i))
    (hd: Pairwise fun i j ↦ Disjoint (A i) (A j))
    (f: J → W → E k) (hf: ∀ i,ContinuousOn (f i) (A i)):
    ∃ F: C(W,E k),∀ i,EqOn F (f i) (A i):=by
  classical
  let g (x: W):=if h: ∃ i,x ∈ A i then f h.choose x else 0
  have he (i: J): EqOn g (f i) (A i):=by
    intro x hx
    have h: ∃ j,x ∈ A j:=⟨i,hx⟩
    have hi: h.choose = i:=by
      by_contra hn
      exact disjoint_left.mp (hd hn) h.choose_spec hx
    simp [g,h,hi]
  have h:=(locallyFinite_of_finite A).continuousOn_iUnion hc
    (fun i ↦ (hf i).congr (he i))
  obtain ⟨F,hF⟩:=extend_closed Topology.IsClosedEmbedding.id (isClosed_iUnion_of_finite hc) h
  exact ⟨F,fun i x hx ↦ (hF x (mem_iUnion.mpr ⟨i,hx⟩)).trans (he i hx)⟩
variable {ι: Type} [Fintype ι] {M: ι → ClosedM n} {a: ι → ℤ}
namespace Family
abbrev Idx (a: ι → ℤ):=Σ i,Copy a i
variable {P: AtlasF W (E (k+1) × E (n+1))} (D: Family M a P)
def K (i: Idx a):=range (D.core i.1 i.2)
lemma compact (i: Idx a): IsCompact (D.K i):=
  isCompact_range (D.core i.1 i.2).continuous
lemma apart: Pairwise fun i j ↦ Disjoint (D.K i) (D.K j):=by
  rintro ⟨i,j⟩ ⟨i',j'⟩ hn
  apply disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,he⟩
  exact hn (D.disj i j i' j' x y he.symm)
variable [T2Space W] [CompactSpace W]
lemma patches:
    ∃ (A: Idx a → Set W) (F: C(W,E (k+1))),
      (∀ i,IsOpen (A i)) ∧ (∀ i,D.K i ⊆ A i) ∧
      (Pairwise fun i j ↦ Disjoint (A i) (A j)) ∧
      (∀ i y,y ∈ closure (A i) → F y = 0 → y ∈ D.K i) ∧
      ∀ i,EqOn F (fun y ↦ ((D.e i.1 i.2).symm y).1) (A i):=by
  let e:=fun i: Idx a ↦ D.e i.1 i.2
  obtain ⟨A,ha,hk,ht,hd⟩:=separate_finite D.K (fun i ↦ (e i).target)
    (fun i ↦ (D.compact i).isClosed) (fun i ↦ (e i).open_target)
    (by rintro i _ ⟨x,rfl⟩; exact (e i).map_source (D.mem _ _ _)) D.apart
  obtain ⟨F,hf⟩:=extend_finite (fun i ↦ closure (A i)) (fun _ ↦ isClosed_closure) hd
    (fun i y ↦ ((e i).symm y).1) (fun i ↦ ((e i).symm.continuousOn.mono (ht i)).fst)
  refine ⟨A,F,ha,hk,fun i j hn ↦ (hd hn).mono subset_closure subset_closure,?_,
    fun i ↦ (hf i).mono subset_closure⟩
  intro i y hy h
  have hz: ((e i).symm y).1 = 0:=(hf i hy).symm.trans h
  refine ⟨((e i).symm y).2,?_⟩
  change e i (0,((e i).symm y).2) = y
  rw [← hz,Prod.mk.eta,(e i).right_inv (ht i hy)]
lemma bounds [SecondCountableTopology W] (v: ∀ i,Ch (M i).X (n+1))
    (hv: ∀ i,Fundamental (M i) (v i)) (hb: ∃ w,bd w = D.boundary v):
    Bounds M a:=by
  by_cases h: ∀ i,a i = 0
  · exact bounds_zero M a h
  obtain ⟨i,hi⟩:=not_forall.mp h
  obtain ⟨A,F,ha,hk,hd,hz,he⟩:=D.patches
  have hg (i: ι) (j: Copy a i) (x: (M i).X):
      ⇑F =ᶠ[𝓝 (coreMap (D.e i j) x)] fun y ↦ ((D.e i j).symm y).1:=
    Filter.eventuallyEq_of_mem
      ((ha ⟨i,j⟩).mem_nhds (hk ⟨i,j⟩ (mem_range_self x))) (fun _ h ↦ he _ h)
  let V:=⋃ i,A i
  have H: cut V (Ω ⇑F) ∈ Ex univ univ (k+1):=by
    rw [cut_union A hd,Fintype.sum_sigma]
    exact D.duality v hv hb _ fun i j ↦ Tube.make (D.mem i j)
      (fun x ↦ (D.up i j x).self_of_nhds) (ha ⟨i,j⟩) (hk ⟨i,j⟩)
      F.continuous (hz ⟨i,j⟩) (hg i j)
  have hf: IsOpen V:=isOpen_iUnion ha
  have H': Framing M a P V F:=by
    refine ⟨D.L,D.pos,fun i j ↦ D.e i j,fun i j x ↦ mem_iUnion.mpr
      ⟨⟨i,j⟩,hk ⟨i,j⟩ (mem_range_self x)⟩,?_,?_,?_,?_⟩
    · intro i j x
      refine ⟨D.up i j x,?_⟩
      have h:=(D.e i j).continuousAt (D.mem i j x)
      filter_upwards [h.eventually (hg i j x),
        (D.e i j).eventually_left_inverse (D.mem i j x)] with z h₁ h₂
      exact h₁.trans (congrArg Prod.fst h₂)
    · intro i j l x y e
      have h:=(Sigma.mk.inj (D.disj _ _ _ _ _ _ e)).2
      obtain rfl:=eq_of_heq h
      exact ⟨rfl,(Prod.mk.inj ((D.e i j).injOn (D.mem i j x) (D.mem i j y) e)).2⟩
    · intro i i' j j' x y e
      exact (Sigma.mk.inj (D.disj _ _ _ _ _ _ e)).1
    intro x hx hx'
    obtain ⟨⟨i,j⟩,hx⟩:=mem_iUnion.mp hx
    exact ⟨i,j,hz ⟨i,j⟩ x (subset_closure hx) hx'⟩
  haveI:=H'.nonempty hi
  refine H'.bounds hf F.continuous (fun x hx hx' ↦ ?_) H
  rw [frontier,hf.interior_eq,show V = ⋃ i,A i from rfl,closure_iUnion_of_finite] at hx
  obtain ⟨j,hj⟩:=mem_iUnion.mp hx.1
  exact hx.2 (mem_iUnion.mpr ⟨j,hk j (hz j x hj hx')⟩)
end Family
lemma support_bd (w: Ch W (n+1)):
    ∃ K: Set W,IsCompact K ∧ ∀ {Z: Type} [TopologicalSpace Z] (f: W → Z),
      ContinuousOn f K → ∀ c: Cochain Z n,Cocycle c →
        ev (fun s ↦ c (f ∘ s)) (bd w) = 0:=by
  induction w using Finsupp.induction with
  | zero => exact ⟨∅,isCompact_empty,fun _ _ _ _ ↦ by simp⟩
  | single_add s b w _ _ ih =>
    obtain ⟨K,hK,h⟩:=ih
    refine ⟨K ∪ range s.val,hK.union (isCompact_range s.property),?_⟩
    intro Z _ f hf c hc
    have e: Finsupp.single s b = b • sx s:=by simp [sx]
    rw [e,map_add,map_add,h _ (hf.mono subset_union_left) _ hc,add_zero,map_smul,
      map_smul,ev_bd,ev_sx]
    have t: Continuous (f ∘ s.val):=
      (hf.mono subset_union_right).comp_continuous s.property (fun x ↦ mem_range_self x)
    change b • delta c (f ∘ s.val) = 0
    rw [hc _ t,smul_zero]
lemma Family.all_compact {P: AtlasF W (E (k+1) × E (n+1))} (D: Family M a P):
    IsCompact (⋃ i,D.K i):=
  isCompact_iUnion D.compact
lemma Family.all_nonempty {P: AtlasF W (E (k+1) × E (n+1))} (D: Family M a P)
    (h: ¬ ∀ i,a i = 0): (⋃ i,D.K i).Nonempty:=by
  obtain ⟨i,hi⟩:=not_forall.mp h
  obtain ⟨x⟩:=(inferInstance: Nonempty (M i).X)
  let j: Copy a i:=⟨0,Int.natAbs_pos.mpr hi⟩
  exact ⟨D.core i j x,mem_iUnion.mpr ⟨⟨i,j⟩,mem_range_self x⟩⟩
end MGa
end
noncomputable section
namespace MGa
open OMA.S_mo_362233 Function Set Filter
open scoped Manifold ContDiff Topology
variable {W X: Type} [TopologicalSpace W] [TopologicalSpace X] {n k: ℕ}
  {ι: Type} [Fintype ι] {M: ι → ClosedM n} {a: ι → ℤ}
  {P: AtlasF W (E (k+1) × E (n+1))}
lemma open_tube [CompactSpace X] [Nonempty X] [T2Space W] {Q: AtlasF X (E (n+1))}
    (f: E (k+1) × X → W)
    (h: ∀ x,LocalUp ((AtlasF.flat (E (k+1))).prod Q) P f (0,x))
    (hi: Injective (fun x ↦ f (0,x))):
    ∃ e: Pipe X W (k+1),⇑e = f ∧ ∀ x,(0,x) ∈ e.source:=by
  let z (x: X):=((0:E (k+1)),x)
  obtain ⟨e,he,hm⟩:=LocalUp.tube
    (isCompact_range (show Continuous z from continuous_const.prodMk continuous_id))
    (range_nonempty z) (f:=f) (by
      rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ e
      exact congrArg z (hi e))
    (by rintro _ ⟨x,rfl⟩; exact h x)
  exact ⟨e,he,fun x ↦ hm (mem_range_self x)⟩
lemma Family.ofMaps [T2Space W] (L: ι → Turn (n+1))
    (hp: ∀ i,0 < a i → L i = ContinuousLinearEquiv.refl ℝ _)
    (hs: ∀ i (_: Copy a i),flipSign (L i) = ((a i).sign: ℝ))
    (f: ∀ i,Copy a i → E (k+1) × (M i).X → W)
    (hu: ∀ i j x,∀ᶠ z in 𝓝 ((0: E (k+1)),x),
      LocalUp ((AtlasF.flat (E (k+1))).prod (adjusted (M i) (L i))) P (f i j) z)
    (hi: ∀ i j,Injective (fun x ↦ f i j (0,x)))
    (hd: ∀ i j i' j' x y,f i j (0,x) = f i' j' (0,y) →
      (⟨i,j⟩: Family.Idx a) = ⟨i',j'⟩):
    ∃ D: Family M a P,∀ i j x,D.core i j x = f i j (0,x):=by
  choose e he hm using fun i j ↦
    open_tube (f i j) (fun x ↦ (hu i j x).self_of_nhds) (hi i j)
  refine ⟨⟨L,hp,hs,e,hm,?_,?_⟩,?_⟩
  · intro i j x
    rw [he]
    exact hu i j x
  · intro i j i' j' x y h
    unfold coreMap at h
    rw [he,he] at h
    exact hd _ _ _ _ _ _ h
  · intro i j x
    exact congrFun (he i j) (0,x)
lemma Family.local_bounds [T2Space W] [SecondCountableTopology W] (D: Family M a P)
    (v: ∀ i,Ch (M i).X (n+1))
    (hv: ∀ i,Fundamental (M i) (v i)) (hb: ∃ w,bd w = D.boundary v):
    Bounds M a:=by
  by_cases h: ∀ i,a i = 0
  · exact bounds_zero M a h
  obtain ⟨w,hw⟩:=hb
  obtain ⟨K,hK,hk⟩:=support_bd w
  obtain ⟨Y,t,t₂,t₃,c,Q,g,V,ho,hv',hi,hu⟩:=
    compact_double P (D.all_compact.union hK) ((D.all_nonempty h).mono subset_union_left)
      (by simp [E,Module.finrank_prod])
  have hm (i: ι) (j: Copy a i) (x: (M i).X): D.core i j x ∈ V:=
    hv' (.inl (mem_iUnion.mpr ⟨⟨i,j⟩,mem_range_self x⟩))
  obtain ⟨B,hB⟩:=Family.ofMaps (P:=Q) (M:=M) (a:=a) D.L D.pos D.sign
    (fun i j ↦ g ∘ D.e i j) (by
      intro i j x
      filter_upwards [D.up i j x,((D.e i j).continuousAt
        (D.mem i j x)).eventually (ho.mem_nhds (hm i j x))] with y hy hy'
      exact hy.comp (hu _ hy')) (by
      intro i j x y e
      exact (Prod.mk.inj ((D.e i j).injOn (D.mem i j x) (D.mem i j y)
        (hi (hm i j x) (hm i j y) e))).2) (by
      intro i j i' j' x y e
      exact D.disj i j i' j' x y (hi (hm i j x) (hm i' j' y) e))
  refine B.bounds v hv ?_
  rw [bd_detection]
  intro u hu'
  have H:=hk g (fun x hx ↦ (hu x (hv' (.inr hx))).1.continuousWithinAt) u hu'
  rw [hw,boundary] at H
  rw [boundary]
  simp only [map_sum,map_zsmul,ev_push] at H ⊢
  refine Eq.trans ?_ H
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have he: ⇑(B.core i j) = g ∘ D.core i j:=funext (hB i j)
  unfold pre
  rw [he]
  rfl
lemma push_comp {Y: Type} [TopologicalSpace Y] (g: C(W,Y)) (f: C(X,W))
    (v: Ch X n): push (g.comp f) v = push g (push f v):=by
  suffices push (g.comp f) = push g ∘ₗ (push f: Ch X n →ₗ[ℚ] Ch W n) from
    LinearMap.congr_fun this v
  apply sx_ext
  intro s
  simp only [LinearMap.comp_apply,push_sx]
  rfl
lemma Family.from_hom [T2Space W] [SecondCountableTopology W] (D: Family M a P)
    (v: ∀ i,Ch (M i).X (n+1)) (hv: ∀ i,Fundamental (M i) (v i))
    (g: ∀ i,C((M i).X,G (n+1))) (r: C(G (n+1),W))
    (hr: ∀ i j,(D.core i j).Homotopic (r.comp (g i)))
    (hb: ∃ w,bd w = ∑ i,a i • push (g i) (v i)):
    Bounds M a:=by
  obtain ⟨w,hw⟩:=hb
  apply D.local_bounds v hv
  apply sum_centers v hv D.core _ hr
  refine ⟨push r w,?_⟩
  rw [bd_push,hw]
  simp only [map_sum,map_zsmul,push_comp]
def Room (B: Type) [NormedAddCommGroup B] [NormedSpace ℝ B] (n: ℕ): Prop:=
  ∃ (k: ℕ) (Y: Type) (_: TopologicalSpace Y) (_: T2Space Y)
    (_: SecondCountableTopology Y) (P: AtlasF Y (E (k+1) × E (n+1)))
    (r: C(G (n+1),Y)) (label: Y → ℝ),
    ∀ (N: ClosedM n) (g: C(N.X,G (n+1))),Realized g →
      ∀ (e: N.X → B),ContMDiff 𝓘(ℝ,E (n+1)) 𝓘(ℝ,B) ∞ e → Injective e →
      ∀ (L: Turn (n+1)) (t: ℝ),∃ (f: E (k+1) × N.X → Y) (q: C(N.X,Y)),
        (∀ x,∀ᶠ z in 𝓝 ((0: E (k+1)),x),
          LocalUp ((AtlasF.flat (E (k+1))).prod (adjusted N L)) P f z) ∧
        (∀ x,q x = f (0,x)) ∧ Injective q ∧ (∀ x,label (q x) = t) ∧
        q.Homotopic (r.comp g)
lemma room_bounds {B: Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (p: Room B n) (e: ∀ i,(M i).X → B)
    (he: ∀ i,ContMDiff 𝓘(ℝ,E (n+1)) 𝓘(ℝ,B) ∞ (e i))
    (hi: ∀ i,Injective (e i)) (hb: ∃ w,bd w = ∑ i,a i • (M i).z):
    Bounds M a:=by
  classical
  obtain ⟨k,Y,ty,t₂,t₃,P,r,label,h⟩:=p
  choose g hg v hv hv' heq using fun i ↦ (M i).im
  choose L hp hs using fun i ↦ signs (n+1) (Nat.succ_pos n) (a i)
  let t (u: Family.Idx a): ℝ:=(Fintype.equivFin _ u).val
  have ht: Injective t:=fun _ _ h ↦ (Fintype.equivFin _).injective
    (Fin.ext (Nat.cast_injective (R:=ℝ) h))
  choose f q hu hq hq' hl hh using fun i (j: Copy a i) ↦
    h (M i) (g i) (hg i) (e i) (he i) (hi i) (L i) (t ⟨i,j⟩)
  obtain ⟨D,hD⟩:=Family.ofMaps (M:=M) (a:=a) L hp hs f hu (by
    intro i j x y h
    exact hq' i j (((hq i j x).trans h).trans (hq i j y).symm)) (by
    intro i j i' j' x y h
    apply ht
    rw [← hl i j x,← hl i' j' y,hq,hq,h])
  refine D.from_hom v (fun i ↦ ⟨hv i,hv' i⟩) g r (fun i j ↦ ?_) ?_
  · have h: D.core i j = q i j:=
      ContinuousMap.ext fun x ↦ (hD i j x).trans (hq i j x).symm
    rw [h]
    exact hh i j
  · simpa only [heq] using hb
lemma room_thom
    (h: ∀ (B: Type) [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      (n: ℕ),Nonempty (ClosedM n) → Room B n): Thom:=by
  classical
  intro n ι _ M a hb
  by_cases hM: Nonempty (ClosedM n)
  swap
  · exact bounds_zero M a fun i ↦ (hM ⟨M i⟩).elim
  choose m b hb' hi _ using fun i ↦
    exists_embedding_euclidean_of_compact (I:=𝓘(ℝ,E (n+1))) (M:=(M i).X)
  let T (i: ι):=EuclideanSpace ℝ (Fin (m i))
  let L (i: ι):=ContinuousLinearMap.single ℝ T i
  refine room_bounds (h (∀ i,T i) n hM) (fun i ↦ L i ∘ b i)
    (fun i ↦ (L i).contDiff.comp_contMDiff (hb' i)) ?_ hb
  intro i x y hxy
  apply (hi i).injective
  simpa [L] using congrFun hxy i
lemma extend_clopen {U: Set X} (hu: IsClopen U) (hne: U.Nonempty) (f: U → W)
    (hf: Continuous f): ∃ r: C(X,W),∀ x: U,r x = f x:=by
  classical
  obtain ⟨x,hx⟩:=hne
  let g (z: X):=if h: z ∈ U then f ⟨z,h⟩ else f ⟨x,hx⟩
  have he (z: U): g z.val = f z:=dif_pos z.property
  refine ⟨⟨g,continuous_iff_continuousAt.mpr fun z ↦ ?_⟩,he⟩
  by_cases h: z ∈ U
  · have hm: g ∘ ((↑): U → X) = f:=funext he
    have hc: ContinuousOn g U:=continuousOn_iff_continuous_restrict.mpr
      (show Continuous (g ∘ ((↑): U → X)) from hm.symm ▸ hf)
    exact hc.continuousAt (hu.isOpen.mem_nhds h)
  refine (show ContinuousAt (fun _ ↦ f ⟨x,hx⟩) z from continuousAt_const).congr ?_
  filter_upwards [hu.isClosed.isOpen_compl.mem_nhds h] with y hy
  simp [g,show y ∉ U from hy]
lemma ClosedM.data (N: ClosedM n): ∃ g: C(N.X,G (n+1)),Realized g:=by
  obtain ⟨g,hg,-⟩:=N.im
  exact ⟨g,hg⟩
lemma ClosedM.jet (N: ClosedM n) {g: C(N.X,G (n+1))} (hg: Realized g):
    let: ChartedSpace (ℝ × E (n+1)) (ℝ × N.X):=prodChartedSpace ℝ ℝ (E (n+1)) N.X
    ∃ j: ℝ × N.X → D (n+1),ContMDiff 𝓘(ℝ,ℝ × E (n+1)) 𝓘(ℝ,D (n+1)) ∞ j ∧
      ∀ x, let f:=mfderiv 𝓘(ℝ,ℝ × E (n+1)) 𝓘(ℝ,D (n+1)) j (0,x)
           Injective f ∧ range (g x).1 = range f:=by
  let: ChartedSpace (ℝ × E (n+1)) (ℝ × N.X):=prodChartedSpace ℝ ℝ (E (n+1)) N.X
  obtain ⟨j,hj,h⟩:=hg
  rw [← modelWithCornersSelf_prod] at hj h
  exact ⟨j,hj,h⟩
end MGa
end
noncomputable section
namespace MGa
open OMA.S_mo_362233 Function Set Filter
open scoped Manifold ContDiff Topology
open scoped unitInterval
variable {R: Type} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
def sqOp (x: R):=x * x
lemma sqOp_diff (x u: R): fderiv ℝ sqOp x u = x * u + u * x:=by
  have h:=(hasFDerivAt_id (𝕜:=ℝ) x).mul' (hasFDerivAt_id x)
  change fderiv ℝ (_root_.id * _root_.id) x u = _
  rw [h.fderiv]
  rfl
lemma sqOp_up: Up sqOp (1: R):=by
  refine ⟨by unfold sqOp; fun_prop,?_⟩
  have h: (fderiv ℝ sqOp (1:R)).toLinearMap = (2:ℝ) • LinearMap.id:=by
    ext u
    simp [sqOp_diff,two_smul]
  change 0 < LinearMap.det _
  rw [h,LinearMap.det_smul,LinearMap.det_id]
  positivity
lemma sqOp_comm {x y: R} (h: Up sqOp x) (he: x * x * y = y * (x * x)):
    x * y = y * x:=by
  obtain ⟨L,hL⟩:=h.hasDeriv
  apply sub_eq_zero.mp
  apply L.injective
  rw [map_zero]
  change ((L: R →L[ℝ] R) _) = _
  rw [← hL.fderiv,sqOp_diff]
  rw [mul_sub,sub_mul,← mul_assoc,he,mul_assoc y x x,← mul_assoc x y x]
  abel
lemma root_exists (R: Type) [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]:
    ∃ S: R → R,S 1 = 1 ∧ ∀ᶠ u in 𝓝 (1:R),
      ContDiffAt ℝ ∞ S u ∧ IsUnit (S u) ∧ S u * S u = u ∧
        ∀ y: R,u * y = y * u → S u * y = y * S u:=by
  let:=FiniteDimensional.complete ℝ R
  have h: Up sqOp (1:R):=sqOp_up
  obtain ⟨p,hp,e⟩:=h.oph
  have he: p 1 = 1:=by rw [e,sqOp,one_mul]
  have ht: 1 ∈ p.target:=he ▸ p.map_source hp
  have hr: p.symm 1 = 1:=by simpa only [he] using p.left_inv hp
  have hc: Tendsto p.symm (𝓝 1) (𝓝 1):=by
    simpa only [hr] using (p.symm.continuousAt ht).tendsto
  refine ⟨p.symm,hr,?_⟩
  filter_upwards [hc.eventually h.eventually_det,
    hc.eventually (Units.isOpen.mem_nhds (show (1:R) ∈ {x | IsUnit x} from isUnit_one)),
    p.open_target.mem_nhds ht] with u hu hi ht'
  have hp': Up sqOp (p.symm u):=⟨by unfold sqOp; fun_prop,hu⟩
  have hl:=p.right_inv ht'
  have he': p.symm u * p.symm u = u:=by rw [e] at hl; exact hl
  have hu': Up p (p.symm u):=by rwa [e]
  have hs:=Up.inverse (p.map_target ht') hu'
  rw [hl] at hs
  exact ⟨hs.1,hi,he',fun y hy ↦ sqOp_comm hp' (by rwa [he'])⟩
lemma root_div {x y: R} (hi: IsUnit x) (he: x * x = y * y) (hc: x * y = y * x):
    sqOp (y * Ring.inverse x) = 1:=by
  have he': Ring.inverse x * y = y * Ring.inverse x:=by
    apply hi.mul_left_inj.mp
    rw [mul_assoc,← hc,← mul_assoc,Ring.inverse_mul_cancel _ hi,one_mul,
      mul_assoc,Ring.inverse_mul_cancel _ hi,mul_one]
  rw [sqOp,← mul_assoc,mul_assoc y (Ring.inverse x),he',← mul_assoc,
    ← he,mul_assoc x x,Ring.mul_inverse_cancel _ hi,mul_one,Ring.mul_inverse_cancel _ hi]
lemma smooth_inv {x: R} (hi: IsUnit x): ContDiffAt ℝ ∞ Ring.inverse x:=by
  let:=FiniteDimensional.complete ℝ R
  obtain ⟨x,rfl⟩:=hi
  exact contDiffAt_ringInverse ℝ x
def mir (x: R):=x + x - 1
def divMir (x: R):=(2:ℝ)⁻¹ • (x+1)
lemma mir_sq {x: R} (h: x*x = x): sqOp (mir x) = 1:=by
  simp only [sqOp,mir,sub_mul,add_mul,mul_sub,mul_add,h,mul_one,one_mul]
  abel
lemma divMir_sq {x: R} (h: sqOp x = 1): divMir x * divMir x = divMir x:=by
  change x*x = 1 at h
  rw [divMir,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,h,mul_one,one_mul]
  rw [add_comm (1:R) x,← two_smul ℝ,inv_smul_smul₀ (by norm_num)]
lemma retract_exists (R: Type) [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]:
    ∃ (Q: R → R) (V: Set R),IsOpen V ∧ (∀ x: R,x*x=x → x ∈ V ∧ Q x = x) ∧
      ∀ x ∈ V,ContDiffAt ℝ ∞ Q x ∧ Q x * Q x = Q x:=by
  obtain ⟨S,hS,h⟩:=root_exists R
  obtain ⟨U,hu,ho,hm⟩:=mem_nhds_iff.mp h
  let Q (x: R):=divMir (mir x * Ring.inverse (S (sqOp (mir x))))
  have hs: ContDiff ℝ ∞ (fun x: R ↦ sqOp (mir x)):=by unfold sqOp mir; fun_prop
  refine ⟨Q,(fun x ↦ sqOp (mir x)) ⁻¹' U,ho.preimage hs.continuous,?_,?_⟩
  · intro x hx
    constructor
    · change sqOp (mir x) ∈ U
      rwa [mir_sq hx]
    · unfold Q
      rw [mir_sq hx,hS,Ring.inverse_one,mul_one,divMir,mir,
        sub_add_cancel,← two_smul ℝ,inv_smul_smul₀ (by norm_num)]
  intro x hx
  obtain ⟨hd,hi,he,hc⟩:=hu hx
  change ContDiffAt ℝ ∞ S (sqOp (mir x)) at hd
  change IsUnit (S (sqOp (mir x))) at hi
  refine ⟨?_,divMir_sq (root_div hi he (hc _ (mul_assoc _ _ _)))⟩
  have hg: ContDiffAt ℝ ∞ (fun x ↦ Ring.inverse (S (sqOp (mir x)))) x:=
    by
      have h1: ContDiffAt ℝ ∞ (S ∘ fun x ↦ sqOp (mir x)) x:=hd.comp x hs.contDiffAt
      exact (smooth_inv hi).comp x h1
  unfold Q divMir
  have ht: ContDiffAt ℝ ∞ mir x:=by unfold mir; fun_prop
  fun_prop
def mover (P Q: R):=Q * P + (1-Q) * (1-P)
lemma mover_self {P: R} (hp: P*P=P): mover P P = 1:=by
  simp only [mover,sub_mul,mul_sub,one_mul,mul_one,hp]
  abel
lemma mover_swap {P Q: R} (hp: P*P=P) (hq: Q*Q=Q):
    mover P Q * P = Q * mover P Q:=by
  rw [mover,add_mul,mul_assoc,mul_assoc,sub_mul 1 P P,one_mul,hp,sub_self,mul_zero,add_zero,
    mul_add,← mul_assoc,← mul_assoc,mul_sub Q 1 Q,mul_one,hq,sub_self,zero_mul,add_zero]
lemma mover_unit {P: R} (hp: P*P=P):
    ∀ᶠ Q in 𝓝 P,IsUnit (mover P Q) ∧ IsUnit (mover Q P):=by
  let:=FiniteDimensional.complete ℝ R
  have hi: mover P P ∈ {x | IsUnit x}:=by rw [mover_self hp]; exact isUnit_one
  have h₁: Continuous (mover P):=by unfold mover; fun_prop
  have h₂: Continuous (fun x ↦ mover x P):=by unfold mover; fun_prop
  exact (h₁.continuousAt.eventually (Units.isOpen.mem_nhds hi)).and
    (h₂.continuousAt.eventually (Units.isOpen.mem_nhds hi))
abbrev JetSpace (d: ℕ):=ℝ × E d
abbrev MatD (d: ℕ):=D d →L[ℝ] D d
abbrev BasisD (d: ℕ):=JetSpace d →L[ℝ] D d
abbrev DualD (d: ℕ):=D d →L[ℝ] JetSpace d
variable {d: ℕ}
def OnPlane (P: MatD d) (A: BasisD d) (T: DualD d): Prop:=
  A ∘L T = P ∧ T ∘L A = 1
def correct (P: MatD d): Prop:=∃ A T,OnPlane P A T
lemma OnPlane.move {P Q: MatD d} {A: BasisD d} {T: DualD d}
    (h: OnPlane P A T) (hp: P*P=P) (hq: Q*Q=Q) (hi: IsUnit (mover P Q)):
    OnPlane Q (mover P Q ∘L A) (T ∘L Ring.inverse (mover P Q)):=by
  constructor
  · rw [ContinuousLinearMap.comp_assoc,← ContinuousLinearMap.comp_assoc A,h.1]
    change mover P Q * (P * Ring.inverse (mover P Q)) = _
    rw [← mul_assoc,mover_swap hp hq,mul_assoc,Ring.mul_inverse_cancel _ hi,mul_one]
  · rw [ContinuousLinearMap.comp_assoc,← ContinuousLinearMap.comp_assoc (Ring.inverse _)]
    have he: Ring.inverse (mover P Q) ∘L mover P Q = ContinuousLinearMap.id ℝ _:=
      Ring.inverse_mul_cancel _ hi
    rw [he,ContinuousLinearMap.id_comp,h.2]
lemma correct_move {P Q: MatD d} (hp: P*P=P) (hq: Q*Q=Q)
    (hi: IsUnit (mover P Q)) (h: correct P): correct Q:=by
  obtain ⟨A,T,ha⟩:=h
  exact ⟨_,_,ha.move hp hq hi⟩
lemma correct_clopen (d: ℕ): IsClopen {x: G d | correct x.val}:=by
  have h (p: G d): ∀ᶠ q: G d in 𝓝 p,correct p.val ↔ correct q.val:=by
    have he: p.val * p.val = p.val:=p.property
    filter_upwards [continuous_subtype_val.continuousAt.eventually (mover_unit he)]
      with q hq
    exact ⟨correct_move he q.property hq.1,correct_move q.property he hq.2⟩
  constructor
  swap
  · exact isOpen_iff_mem_nhds.mpr fun x hx ↦ (h x).mono fun y hy ↦ hy.mp hx
  · exact isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x hx ↦
      (h x).mono fun y hy ↦ mt hy.mpr hx)
structure Ret (d: ℕ) where
  Q: MatD d → MatD d
  V: Set (MatD d)
  ho: IsOpen V
  fix: ∀ p: G d,correct p.val → p.val ∈ V ∧ Q p.val = p.val
  smooth: ∀ x ∈ V,ContDiffAt ℝ ∞ Q x
  idem: ∀ x ∈ V,Q x * Q x = Q x
  rk: ∀ x ∈ V,correct (Q x)
lemma ret_exists (d: ℕ): Nonempty (Ret d):=by
  obtain ⟨Q,V,ho,hf,h⟩:=retract_exists (MatD d)
  let U:={x ∈ V | correct (Q x)}
  refine ⟨⟨Q,U,?_,?_,fun x hx ↦ (h x hx.1).1,fun x hx ↦ (h x hx.1).2,fun x hx ↦ hx.2⟩⟩
  · apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hc:=(h x hx.1).1.continuousAt
    have he:=(h x hx.1).2
    filter_upwards [ho.mem_nhds hx.1,hc.eventually (mover_unit he)] with y hy hi
    exact ⟨hy,correct_move he (h y hy).2 hi.1 hx.2⟩
  · intro x hx
    obtain ⟨hm,e⟩:=hf x.val x.property
    exact ⟨⟨hm,e.symm ▸ hx⟩,e⟩
end MGa
end
noncomputable section
namespace MGa
open OMA.S_mo_362233 Function Set Filter
open scoped Manifold ContDiff Topology
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/27191c86d652364c8d273d38d8106421dd49cfc7/proofs/mo-440761.lean#L464-L467 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/27191c86d652364c8d273d38d8106421dd49cfc7/statements/mo-440761.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/27191c86d652364c8d273d38d8106421dd49cfc7/proofs/mo-376590.lean#L928-L930 (via LTS Wiki)
variable {W: Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
lemma smooth_det: ContDiff ℝ ∞ (fun L: W →L[ℝ] W ↦ L.det):=by
  let b:=Module.finBasis ℝ W
  change ContDiff ℝ ∞ (fun L: W →L[ℝ] W ↦ LinearMap.det L.toLinearMap)
  simp only [← LinearMap.det_toMatrix b,Matrix.det_apply',LinearMap.toMatrix_apply,
    ← Module.Basis.coord_apply]
  have h (i j): ContDiff ℝ ∞ (fun L: W →L[ℝ] W ↦ b.coord i (L (b j))):=
    ((b.coord i).toContinuousLinearMap.contDiff).comp
      (contDiff_id.clm_apply contDiff_const)
  fun_prop
lemma det_comp' (f g: W →L[ℝ] W): (f ∘L g).det = f.det * g.det:=
  LinearMap.det_comp (f: W →ₗ[ℝ] W) g
lemma det_one': (1: W →L[ℝ] W).det = 1:=
  LinearMap.det_id
abbrev Vert (d: ℕ):=JetSpace d × ℝ
abbrev Raw (d: ℕ):=D d × (DualD d → ℝ)
variable {d: ℕ} {P: MatD d} {A A': BasisD d} {T T': DualD d}
def wrap (A: BasisD d) (v: Vert d): Raw d:=
  (A v.1,fun R ↦ v.2 * (R ∘L A).det)
def unwrap (T: DualD d) (w: Raw d): Vert d:=
  (T w.1,w.2 T)
def act (L: JetSpace d →L[ℝ] JetSpace d) (v: Vert d): Vert d:=
  (L v.1,v.2 * L.det)
lemma unwrap_wrap (T: DualD d) (A: BasisD d) (v: Vert d):
    unwrap T (wrap A v) = act (T ∘L A) v:=rfl
lemma act_one (v: Vert d): act 1 v = v:=by
  simp [act,det_one']
lemma wrap_act (A: BasisD d) (L: JetSpace d →L[ℝ] JetSpace d) (v: Vert d):
    wrap A (act L v) = wrap (A ∘L L) v:=by
  refine Prod.ext rfl ?_
  funext R
  simp only [wrap,act,← ContinuousLinearMap.comp_assoc,det_comp']
  ring
lemma OnPlane.pA (h: OnPlane P A T): P ∘L A = A:=by
  rw [← h.1,ContinuousLinearMap.comp_assoc,h.2]
  rfl
lemma OnPlane.Tp (h: OnPlane P A T): T ∘L P = T:=by
  rw [← h.1,← ContinuousLinearMap.comp_assoc,h.2]
  rfl
lemma OnPlane.back (h: OnPlane P A T) (v: Vert d): unwrap T (wrap A v) = v:=by
  rw [unwrap_wrap,h.2,act_one]
lemma OnPlane.fwd (h: OnPlane P A T) (h': OnPlane P A' T') (v: Vert d):
    wrap A (unwrap T (wrap A' v)) = wrap A' v:=by
  rw [unwrap_wrap,wrap_act,← ContinuousLinearMap.comp_assoc,h.1,h'.pA]
lemma OnPlane.det_ne (h: OnPlane P A T) (h': OnPlane P A' T'): (T ∘L A').det ≠ 0:=by
  have e: (T ∘L A') ∘L (T' ∘L A) = 1:=by
    rw [ContinuousLinearMap.comp_assoc,← ContinuousLinearMap.comp_assoc A',h'.1,h.pA,h.2]
  have i:=congrArg ContinuousLinearMap.det e
  rw [det_comp',det_one'] at i
  exact left_ne_zero_of_mul (i.symm ▸ one_ne_zero)
lemma act_up (L: JetSpace d →L[ℝ] JetSpace d) (hl: L.det ≠ 0) (v: Vert d):
    Up (act L) v:=by
  let f:=L.prodMap ((ContinuousLinearMap.id ℝ ℝ).smulRight L.det)
  change Up f v
  refine ⟨f.contDiff.contDiffAt,?_⟩
  rw [f.fderiv]
  let g:=(ContinuousLinearMap.id ℝ ℝ).smulRight L.det
  change 0 < LinearMap.det (L.toLinearMap.prodMap g.toLinearMap)
  rw [LinearMap.det_prodMap]
  change 0 < L.det * g.det
  simp only [g,ContinuousLinearMap.det_smulRight,ContinuousLinearMap.id_apply,one_mul]
  exact mul_self_pos.mpr hl
lemma transition_up {M: W → JetSpace d →L[ℝ] JetSpace d} {x: W}
    (h: ContDiffAt ℝ ∞ M x) (h': (M x).det ≠ 0) (v: Vert d):
    Up (fun p: W × Vert d ↦ (p.1,act (M p.1) p.2)) (x,v):=by
  have hs: ContDiffAt ℝ ∞ (fun p: W × Vert d ↦ (p.1,act (M p.1) p.2)) (x,v):=by
    have h1: ContDiffAt ℝ ∞ (fun p: W × Vert d ↦ M p.1) (x,v):=
      h.comp _ contDiffAt_fst
    exact contDiffAt_fst.prodMk ((h1.clm_apply contDiffAt_snd.fst).prodMk
      (contDiffAt_snd.snd.mul (smooth_det.contDiffAt.comp _ h1)))
  exact (slice_up hs (Eventually.of_forall fun _ ↦ rfl)).mpr (act_up _ h' v)
def PlaneSpace (Q: MatD d → MatD d) (V: Set (MatD d)):=
  {p: MatD d × Raw d | p.1 ∈ V ∧ ∃ A T v,OnPlane (Q p.1) A T ∧ p.2 = wrap A v}
abbrev Tot (R: Ret d):=↥(PlaneSpace R.Q R.V)
lemma wrap_cont: Continuous (fun p: BasisD d × Vert d ↦ wrap p.1 p.2):=by
  apply Continuous.prodMk (by fun_prop)
  apply continuous_pi
  intro i
  exact continuous_snd.snd.mul (smooth_det.continuous.comp
    (continuous_const.clm_comp continuous_fst))
lemma mk_zero (R: Ret d) (P: MatD d) (h: P ∈ R.V): (P,0) ∈ PlaneSpace R.Q R.V:=by
  obtain ⟨A,T,hA⟩:=R.rk _ h
  exact ⟨h,A,T,0,hA,by ext <;> simp [wrap]⟩
lemma unwrap_cont_at {R: Ret d} {p: Tot R} {T: MatD d → DualD d}
    (ht: ContinuousAt T p.val.1):
    ContinuousAt (fun p: Tot R ↦ unwrap (T p.val.1) p.val.2) p:=by
  obtain ⟨A,S,h⟩:=R.rk _ p.property.1
  let P:=R.Q p.val.1
  let B (q: Tot R):=mover P (R.Q q.val.1) ∘L A
  have hQ: ContinuousAt (fun q: Tot R ↦ R.Q q.val.1) p:=
    (R.smooth _ p.property.1).continuousAt.comp (f:=fun q: Tot R ↦ q.val.1) continuous_subtype_val.fst.continuousAt
  have hb: ContinuousAt B p:=by
    unfold B mover
    fun_prop
  have hs: ContinuousAt (fun q: Tot R ↦ (S ∘L B q).det) p:=
    smooth_det.continuous.continuousAt.comp (continuousAt_const.clm_comp hb)
  have he: (S ∘L B p).det = 1:=by
    simp only [B,P,mover_self (R.idem _ p.property.1)]
    exact (congrArg ContinuousLinearMap.det (show S ∘L A = 1 from h.2)).trans det_one'
  have hu: ContinuousAt (fun q: Tot R ↦ T q.val.1) p:=
    ht.comp (f:=fun q: Tot R ↦ q.val.1) continuous_subtype_val.fst.continuousAt
  have hv: Continuous (fun q: Tot R ↦ q.val.2):=continuous_subtype_val.snd
  have h1: ContinuousAt (fun q: Tot R ↦ q.val.2.2 S) p:=
    (continuous_apply S).continuousAt.comp (f:=fun q: Tot R ↦ q.val.2.2) hv.snd.continuousAt
  have h2: ContinuousAt (fun q: Tot R ↦ (T q.val.1 ∘L B q).det) p:=
    smooth_det.continuous.continuousAt.comp (hu.clm_comp hb)
  refine (ContinuousAt.prodMk (hu.clm_apply hv.fst.continuousAt)
    ((h1.mul h2).div hs (he.symm ▸ one_ne_zero))).congr ?_
  filter_upwards [hQ.eventually (mover_unit (R.idem _ p.property.1)),
    hs.eventually (eventually_ne_nhds (he.symm ▸ one_ne_zero))] with q hi hn
  obtain ⟨A',S',v,h',e⟩:=q.property.2
  have ha: OnPlane (R.Q q.val.1) (B q) (S ∘L Ring.inverse (mover P (R.Q q.val.1))):=
    h.move (R.idem _ p.property.1) (R.idem _ q.property.1) hi.1
  have ee: q.val.2 = wrap (B q) (unwrap (S ∘L Ring.inverse (mover P (R.Q q.val.1))) q.val.2):=
    by rw [e,ha.fwd h']
  generalize unwrap _ q.val.2 = z at ee
  simp only [Pi.div_apply,Pi.mul_apply,unwrap,ee,wrap]
  congr 1
  field_simp
structure BaseChart (R: Ret d) (p: MatD d) where
  U: Set (MatD d)
  ho: IsOpen U
  mem: p ∈ U
  sub: U ⊆ R.V
  A: MatD d → BasisD d
  T: MatD d → DualD d
  eq: ∀ x ∈ U,OnPlane (R.Q x) (A x) (T x)
  sa: ∀ x ∈ U,ContDiffAt ℝ ∞ A x
  st: ∀ x ∈ U,ContDiffAt ℝ ∞ T x
lemma baseChart_exists (R: Ret d) (p: MatD d) (hp: p ∈ R.V):
    Nonempty (BaseChart R p):=by
  obtain ⟨A,T,h⟩:=R.rk _ hp
  let L:=fun x ↦ mover (R.Q p) (R.Q x)
  have hl (x) (hx: x ∈ R.V): ContDiffAt ℝ ∞ L x:=by
    have:=R.smooth x hx
    unfold L mover
    fun_prop
  have he: L p = 1:=mover_self (R.idem p hp)
  let:=FiniteDimensional.complete ℝ (MatD d)
  let U:=R.V ∩ {x | IsUnit (L x)}
  refine ⟨⟨U,?_,⟨hp,show IsUnit (L p) by rw [he]; exact isUnit_one⟩,
    inter_subset_left,fun x ↦ L x ∘L A,fun x ↦ T ∘L Ring.inverse (L x),
    fun x hx ↦ h.move (R.idem _ hp) (R.idem _ hx.1) hx.2,
    fun x hx ↦ (hl x hx.1).clm_comp contDiffAt_const,
    fun x hx ↦ contDiffAt_const.clm_comp
      ((smooth_inv (show IsUnit (L x) from hx.2)).comp _ (hl _ hx.1))⟩⟩
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  exact inter_mem (R.ho.mem_nhds hx.1)
    ((hl x hx.1).continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds hx.2))
lemma OnPlane.idem (h: OnPlane P A T): P * P = P:=by
  change P ∘L P = P
  conv_lhs => rhs; rw [← h.1]
  rw [← ContinuousLinearMap.comp_assoc,h.pA,h.1]
end MGa
end
noncomputable section
namespace MGa
open OMA.S_mo_362233 Function Set Filter
open scoped Manifold ContDiff Topology
open scoped unitInterval
variable {d: ℕ} {R: Ret d} {p: MatD d}
namespace BaseChart
variable (C: BaseChart R p)
def f (x: Tot R): MatD d × Vert d:=
  (x.val.1,unwrap (C.T x.val.1) x.val.2)
def b (x: MatD d × Vert d): Tot R:=by
  classical
  exact if h: x.1 ∈ C.U then
      ⟨(x.1,wrap (C.A x.1) x.2),C.sub h,_,_,_,C.eq _ h,rfl⟩
    else ⟨(p,0),mk_zero R p (C.sub C.mem)⟩
lemma b_val {x: MatD d × Vert d} (h: x.1 ∈ C.U):
    (C.b x).val = (x.1,wrap (C.A x.1) x.2):=by
  classical
  simp [b,h]
def chart: OpenPartialHomeomorph (Tot R) (MatD d × Vert d) where
  toFun:=C.f
  invFun:=C.b
  source:={x | x.val.1 ∈ C.U}
  target:={x | x.1 ∈ C.U}
  map_source':=fun _ h ↦ h
  map_target':=by
    intro x hx
    change (C.b x).val.1 ∈ C.U
    rw [C.b_val hx]
    exact hx
  left_inv':=by
    intro x hx
    apply Subtype.ext
    obtain ⟨A,T,v,h,e⟩:=x.property.2
    rw [C.b_val (x:=C.f x) hx]
    exact Prod.ext rfl (show wrap (C.A x.val.1) (unwrap (C.T x.val.1) x.val.2) = x.val.2 by
      rw [e,(C.eq _ hx).fwd h])
  right_inv':=by
    intro x hx
    simp only [f,C.b_val hx,(C.eq _ hx).back]
  open_source:=C.ho.preimage continuous_subtype_val.fst
  open_target:=C.ho.preimage continuous_fst
  continuousOn_toFun:=fun x hx ↦ (continuous_subtype_val.fst.continuousAt.prodMk
    (unwrap_cont_at (C.st _ hx).continuousAt)).continuousWithinAt
  continuousOn_invFun:=by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
    refine (continuousAt_fst.prodMk (wrap_cont.continuousAt.comp
      (((C.sa _ hx).continuousAt.comp continuousAt_fst).prodMk continuousAt_snd))).congr ?_
    filter_upwards [continuousAt_fst.eventually (C.ho.mem_nhds hx)] with y hy
    exact (C.b_val hy).symm
lemma shift {p': MatD d} (C': BaseChart R p') (x: Tot R)
    (h: x.val.1 ∈ C.U) (h': x.val.1 ∈ C'.U):
    Shift C.chart C'.chart x:=by
  have ht:=transition_up (((C'.st _ h').clm_comp (C.sa _ h)))
    ((C'.eq _ h').det_ne (C.eq _ h)) (C.f x).2
  refine ht.congr ?_
  filter_upwards [continuousAt_fst.eventually (C.ho.mem_nhds h)] with y hy
  change C'.f (C.b y) = _
  simp only [f,C.b_val hy,unwrap_wrap]
end BaseChart
def baseC (R: Ret d) (p: MatD d) (hp: p ∈ R.V): BaseChart R p:=
  (baseChart_exists R p hp).some
def Ret.atlas (R: Ret d): AtlasF (Tot R) (MatD d × Vert d) where
  e:=fun x ↦ (baseC R _ x.property.1).chart
  mem:=fun x ↦ (baseC R _ x.property.1).mem
  shift:=fun i j ↦ (baseC R _ i.property.1).shift (baseC R _ j.property.1)
instance tot_sct (R: Ret d): SecondCountableTopology (Tot R):=by
  let C (p: R.V):=baseC R _ p.property
  obtain ⟨T,ht,he⟩:=TopologicalSpace.isOpen_iUnion_countable (fun p ↦ (C p).U)
    (fun p ↦ (C p).ho)
  let:=ht.to_subtype
  let U (p: T):=(C p).chart.source
  have: ∀ p,SecondCountableTopology (U p):=
    fun p ↦ (C p).chart.toHomeomorphSourceTarget.secondCountableTopology
  apply TopologicalSpace.secondCountableTopology_of_countable_cover (U:=U)
    (fun p ↦ (C p).chart.open_source)
  refine eq_univ_of_forall fun x ↦ ?_
  have hx: x.val.1 ∈ ⋃ p ∈ T,(C p).U:=by
    rw [he]
    exact mem_iUnion.mpr ⟨⟨_,x.property.1⟩,(C ⟨_,x.property.1⟩).mem⟩
  obtain ⟨p,hp,h⟩:=mem_iUnion₂.mp hx
  exact mem_iUnion.mpr ⟨⟨p,hp⟩,h⟩
def Ret.pack (R: Ret d) [Nonempty (Tot R)] (x: MatD d) (v: Raw d): Tot R:=by
  classical
  exact if h: (x,v) ∈ PlaneSpace R.Q R.V then ⟨_,h⟩ else Classical.arbitrary _
lemma Ret.pack_val [Nonempty (Tot R)] {x: MatD d} {v: Raw d}
    (h: (x,v) ∈ PlaneSpace R.Q R.V): (R.pack x v).val = (x,v):=by
  classical
  simp [pack,h]
lemma OnPlane.correct_range {p: G d} {A: BasisD d}
    (h: Injective A) (hr: range p.val = range A): correct p.val:=by
  obtain ⟨L,e⟩:=A.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr h)
  let S:=LinearMap.toContinuousLinearMap L
  have he (v): S (A v) = v:=LinearMap.congr_fun e v
  have hf (x) (hx: x ∈ range A): p.val x = x:=by
    rw [← hr] at hx
    obtain ⟨z,rfl⟩:=hx
    exact congrArg (fun f: MatD d ↦ f z) (show p.val * p.val = p.val from p.property)
  refine ⟨A,S ∘L p.val,?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro x
    obtain ⟨v,hv⟩:=show p.val x ∈ range A by rw [← hr]; exact mem_range_self _
    change A (S (p.val x)) = p.val x
    rw [← hv,he]
  · apply ContinuousLinearMap.ext
    intro x
    change S (p.val (A x)) = x
    rw [hf _ (mem_range_self _),he]
def goodG (d: ℕ):={p: G d | correct p.val}
lemma goodG_nonempty {n: ℕ} (h: Nonempty (ClosedM n)): (goodG (n+1)).Nonempty:=by
  obtain ⟨N⟩:=h
  obtain ⟨g,hg⟩:=N.data
  obtain ⟨j,_,hj⟩:=N.jet hg
  let x:=Classical.arbitrary N.X
  exact ⟨g x,OnPlane.correct_range (hj x).1 (hj x).2⟩
lemma tot_nonempty (R: Ret d) (h: (goodG d).Nonempty): Nonempty (Tot R):=by
  obtain ⟨p,hp⟩:=h
  exact ⟨⟨_,mk_zero R _ (R.fix p hp).1⟩⟩
abbrev ExtD (B: Type) (d: ℕ):=B × ℝ × D d
abbrev Ground (B: Type) (R: Ret d):=Tot R × ExtD B d
abbrev SpaceD (B: Type) (d: ℕ):=(MatD d × Vert d) × ExtD B d
abbrev Param (B: Type) (d: ℕ):=(MatD d × ℝ × ℝ) × ExtD B d
variable (B: Type) [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
def groundAtlas (R: Ret d): AtlasF (Ground B R) (SpaceD B d):=
  R.atlas.prod (AtlasF.flat _)
lemma zeroMap (R: Ret d) [Nonempty (Tot R)] (h: (goodG d).Nonempty):
    ∃ r: C(G d,Ground B R),∀ p: G d,correct p.val → r p = (R.pack p.val 0,0):=by
  let f (p: ↥(goodG d)): Tot R:=⟨_,mk_zero _ _ (R.fix p.val p.property).1⟩
  have hc: Continuous f:=((continuous_subtype_val.comp
    continuous_subtype_val).prodMk continuous_const).subtype_mk _
  obtain ⟨r,hr⟩:=extend_clopen (correct_clopen d) h f hc
  refine ⟨⟨fun p ↦ (r p,0),r.continuous.prodMk continuous_const⟩,fun p hp ↦ ?_⟩
  refine Prod.ext ?_ rfl
  change r p = _
  rw [hr ⟨p,hp⟩]
  exact Subtype.ext (R.pack_val (mk_zero R _ (R.fix p hp).1)).symm
lemma model_space (d: ℕ):
    ∃ (k: ℕ) (S: E (k+1) ≃L[ℝ] Param B d),
      Nonempty (SpaceD B d ≃L[ℝ] (E (k+1) × E d)):=by
  let k:=Module.finrank ℝ (MatD d)+1 + Module.finrank ℝ (ExtD B d)
  have he: Module.finrank ℝ (E (k+1)) = Module.finrank ℝ (Param B d):=by
    simp [E,Param,Module.finrank_prod,k]
    <;> omega
  refine ⟨k,ContinuousLinearEquiv.ofFinrankEq he,⟨ContinuousLinearEquiv.ofFinrankEq ?_⟩⟩
  rw [Module.finrank_prod,Module.finrank_prod (M:=E (k+1)),he]
  simp [Param,SpaceD,Vert,JetSpace,Module.finrank_prod]
  <;> omega
variable {B} {X: Type} [TopologicalSpace X]
lemma same_range_hom (g g': C(X,G d)) (hr: ∀ x,range (g x).val = range (g' x).val):
    g.Homotopic g':=by
  have h {a b: G d} (e: range a.val = range b.val): a.val * b.val = b.val:=by
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨v,hv⟩:=show b.val x ∈ range a.val by rw [e]; exact mem_range_self _
    change a.val (b.val x) = b.val x
    rw [← hv]
    exact congrArg (fun f: MatD d ↦ f v) (show a.val * a.val = a.val from a.property)
  let f (p: I × X): MatD d:=(1-p.1.val) • (g p.2).val + p.1.val • (g' p.2).val
  have hf (p: I × X): f p * f p = f p:=by
    simp only [f,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,
      h (hr p.2),h (hr p.2).symm,h (a:=g p.2) rfl,h (a:=g' p.2) rfl]
    module
  exact ⟨⟨⟨fun p ↦ ⟨f p,hf p⟩,(show Continuous f by unfold f; fun_prop).subtype_mk _⟩,
    fun x ↦ Subtype.ext (show f (0,x) = _ by simp [f]),
    fun x ↦ Subtype.ext (show f (1,x) = _ by simp [f])⟩⟩
lemma center_hom [Nonempty (Tot R)] (r: C(G d,Ground B R))
    (h: ∀ p: G d,correct p.val → r p = (R.pack p.val 0,0))
    (g g': C(X,G d)) (hr: ∀ x,range (g x).val = range (g' x).val)
    (hp: ∀ x,correct (g' x).val) (q: C(X,Ground B R))
    (hq: ∀ x,(q x).1 = R.pack (g' x).val 0):
    q.Homotopic (r.comp g):=by
  refine ContinuousMap.Homotopic.trans (g:=r.comp g') ?_ ((ContinuousMap.Homotopic.refl r).comp
    (same_range_hom g g' hr).symm)
  refine ⟨⟨⟨fun p ↦ ((q p.2).1,(1-p.1.val) • (q p.2).2),by fun_prop⟩,?_,?_⟩⟩
  · intro x
    simp
  · intro x
    simp [h _ (hp x),hq]
end MGa
end
noncomputable section
namespace MGa
open OMA.S_mo_362233 Function Set Filter
open scoped Manifold ContDiff Topology
open scoped unitInterval
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/27191c86d652364c8d273d38d8106421dd49cfc7/proofs/mo-330880.lean#L63-L69 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/27191c86d652364c8d273d38d8106421dd49cfc7/statements/mo-330880.lean
section
variable (U V: Type) [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
abbrev Hilb (W: Type) [NormedAddCommGroup W] [NormedSpace ℝ W]:=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ W))
def hil (W: Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]:
    W ≃L[ℝ] Hilb W:=ContinuousLinearEquiv.ofFinrankEq (by simp [Hilb])
variable {U V}
def liftHil (A: U →L[ℝ] V): Hilb U →L[ℝ] Hilb V:=
  (hil V).toContinuousLinearMap ∘L A ∘L (hil U).symm.toContinuousLinearMap
def dag (A: U →L[ℝ] V): V →L[ℝ] U:=
  (hil U).symm.toContinuousLinearMap ∘L (ContinuousLinearMap.adjoint (liftHil A)) ∘L
    (hil V).toContinuousLinearMap
lemma dag_smooth: ContDiff ℝ ∞ (dag (U:=U) (V:=V)):=by
  have h: ContDiff ℝ ∞ (liftHil (U:=U) (V:=V)):=
    contDiff_const.clm_comp (contDiff_id.clm_comp contDiff_const)
  let a: (Hilb U →L[ℝ] Hilb V) →L[ℝ] Hilb V →L[ℝ] Hilb U:=
    { toFun:=ContinuousLinearMap.adjoint
      map_add':=map_add _
      map_smul':=by intros; simp }
  exact contDiff_const.clm_comp ((a.contDiff.comp h).clm_comp contDiff_const)
lemma dag_comp (A: U →L[ℝ] V) (L: U →L[ℝ] U):
    dag (A ∘L L) = dag L ∘L dag A:=by
  have e: liftHil (A ∘L L) = liftHil A ∘L liftHil L:=by
    ext x
    simp [liftHil]
  unfold dag
  rw [e,ContinuousLinearMap.adjoint_comp]
  ext x
  simp
lemma dag_det (L: U →L[ℝ] U): (dag L).det = L.det:=by
  have e: (liftHil L).det = L.det:=
    LinearMap.det_conj L.toLinearMap (hil U).toLinearEquiv
  refine (LinearMap.det_conj (ContinuousLinearMap.adjoint (liftHil L)).toLinearMap
    (hil U).symm.toLinearEquiv).trans (Eq.trans ?_ e)
  let b:=EuclideanSpace.basisFun (Fin (Module.finrank ℝ U)) ℝ
  change LinearMap.det (ContinuousLinearMap.adjoint (liftHil L)).toLinearMap =
    LinearMap.det (liftHil L).toLinearMap
  rw [← ContinuousLinearMap.adjoint_toLinearMap,← LinearMap.det_toMatrix b.toBasis,
    LinearMap.toMatrix_adjoint,Matrix.det_conjTranspose,star_trivial,LinearMap.det_toMatrix]
def gram (A: U →L[ℝ] V):=dag A ∘L A
lemma gram_inv' {A: U →L[ℝ] V} (ha: Injective A): (gram A).IsInvertible:=by
  let P:=liftHil A
  have hp: Injective P:=(hil V).injective.comp (ha.comp (hil U).symm.injective)
  let B:=(ContinuousLinearMap.adjoint P).comp P
  have h: Injective B.toLinearMap:=P.adjoint_comp_self_injective_iff.mpr hp
  have hi: B.IsInvertible:=⟨ContinuousLinearEquiv.ofBijective B (LinearMap.ker_eq_bot.mpr h)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp h)),rfl⟩
  have e: gram A = (hil U).symm.toContinuousLinearMap ∘L B ∘L
      (hil U).toContinuousLinearMap:=by
    ext x
    simp [gram,dag,B,P,liftHil]
  rw [e,ContinuousLinearMap.isInvertible_equiv_comp,ContinuousLinearMap.isInvertible_comp_equiv]
  exact hi
lemma gram_ne {A: U →L[ℝ] V} (ha: Injective A): (gram A).det ≠ 0:=by
  have h:=congrArg ContinuousLinearMap.det (gram_inv' ha).inverse_comp_self
  rw [det_comp'] at h
  exact right_ne_zero_of_mul (h.trans det_one' ▸ one_ne_zero)
lemma gram_smooth: ContDiff ℝ ∞ (gram (U:=U) (V:=V)):=dag_smooth.clm_comp contDiff_id
def adjBack (A: U →L[ℝ] V):=(gram A).inverse ∘L dag A
lemma adjBack_smooth {A: U →L[ℝ] V} (ha: Injective A): ContDiffAt ℝ ∞ adjBack A:=
  ((gram_inv' ha).contDiffAt_map_inverse.comp _ gram_smooth.contDiffAt).clm_comp
    dag_smooth.contDiffAt
lemma adjBack_left {A: U →L[ℝ] V} (ha: Injective A):
    adjBack A ∘L A = 1:=by
  rw [adjBack,ContinuousLinearMap.comp_assoc]
  exact (gram_inv' ha).inverse_comp_self
lemma gram_back {A: U →L[ℝ] V} (ha: Injective A):
    gram A ∘L adjBack A = dag A:=by
  rw [adjBack,← ContinuousLinearMap.comp_assoc,(gram_inv' ha).self_comp_inverse,
    ContinuousLinearMap.id_comp]
def projJet (A: U →L[ℝ] V):=A ∘L adjBack A
lemma projJet_smooth {A: U →L[ℝ] V} (ha: Injective A): ContDiffAt ℝ ∞ projJet A:=
  contDiffAt_id.clm_comp (adjBack_smooth ha)
lemma projJet_change {A: U →L[ℝ] V} (ha: Injective A) (L: U →L[ℝ] U) (hl: L.det ≠ 0):
    projJet (A ∘L L) = projJet A:=by
  have hi: Injective L:=(L.toContinuousLinearEquivOfDetNeZero hl).injective
  have hj: Injective (dag L):=((dag L).toContinuousLinearEquivOfDetNeZero
    (by rw [dag_det]; exact hl)).injective
  have e:=gram_back (A:=A ∘L L) (ha.comp hi)
  rw [gram,dag_comp,ContinuousLinearMap.comp_assoc,ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.comp_assoc] at e
  apply ContinuousLinearMap.ext
  intro v
  apply congrArg A
  apply (gram_inv' ha).injective
  apply hj
  have e':=congrArg (fun f: V →L[ℝ] U ↦ f v) (gram_back ha)
  change dag L (gram A (L (adjBack (A ∘L L) v))) = dag L ((gram A ∘L adjBack A) v)
  rw [e']
  exact congrArg (fun f: V →L[ℝ] U ↦ f v) e
end
variable {d: ℕ} {A: BasisD d}
def area (A: BasisD d):=Real.sqrt |(gram A).det|
lemma area_pos (ha: Injective A): 0 < area A:=
  Real.sqrt_pos.mpr (abs_pos.mpr (gram_ne ha))
lemma area_smooth (ha: Injective A): ContDiffAt ℝ ∞ area A:=
  (ContDiffAt.abs (smooth_det.comp gram_smooth).contDiffAt (gram_ne ha)).sqrt
    (abs_ne_zero.mpr (gram_ne ha))
lemma area_comp (A: BasisD d) (L: JetSpace d →L[ℝ] JetSpace d) (hl: 0 < L.det):
    area (A ∘L L) = L.det * area A:=by
  have e: (gram (A ∘L L)).det = L.det^2 * (gram A).det:=by
    unfold gram
    rw [dag_comp,ContinuousLinearMap.comp_assoc,← ContinuousLinearMap.comp_assoc (dag A),
      det_comp',det_comp',dag_det]
    ring
  rw [area,area,e,abs_mul,abs_of_nonneg (sq_nonneg _),Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hl.le]
def sendJet (Q: MatD d) (A: BasisD d) (v: D d) (t: ℝ): Raw d:=
  (Q v,fun T ↦ t * (T ∘L Q ∘L A).det / area A)
lemma sendJet_zero (Q: MatD d) (A: BasisD d): sendJet Q A 0 0 = 0:=by
  ext <;> simp [sendJet]
lemma sendJet_mem (R: Ret d) {p: MatD d} (hp: p ∈ R.V)
    (A: BasisD d) (v: D d) (t: ℝ):
    (p,sendJet (R.Q p) A v t) ∈ PlaneSpace R.Q R.V:=by
  obtain ⟨B,T,h⟩:=R.rk p hp
  refine ⟨hp,B,T,(T v,t * (T ∘L A).det / area A),h,?_⟩
  refine Prod.ext (congrArg (fun f: MatD d ↦ f v) h.1.symm) ?_
  funext S
  unfold sendJet wrap
  simp only [← h.1,ContinuousLinearMap.comp_assoc B,← ContinuousLinearMap.comp_assoc S B,
    det_comp']
  ring
lemma sendJet_read {Q: MatD d} {B: BasisD d} {T: DualD d}
    (h: OnPlane Q B T) (A: BasisD d) (v: D d) (t: ℝ):
    unwrap T (sendJet Q A v t) = (T v,t * (T ∘L A).det / area A):=by
  simp only [unwrap,sendJet,← ContinuousLinearMap.comp_assoc,h.Tp]
  exact Prod.ext (congrArg (fun f: DualD d ↦ f v) h.Tp) rfl
lemma projJet_plane (ha: Injective A): OnPlane (projJet A) A (adjBack A):=
  ⟨rfl,adjBack_left ha⟩
lemma projJet_range (ha: Injective A): range (projJet A) = range A:=by
  refine Subset.antisymm (range_comp_subset_range (adjBack A) A) ?_
  rintro _ ⟨v,rfl⟩
  exact ⟨A v,congrArg (fun f: BasisD d ↦ f v) (projJet_plane ha).pA⟩
end MGa
end
noncomputable section
namespace MGa
open OMA.S_mo_362233 Function Set Filter
open scoped Manifold ContDiff Topology
variable {n: ℕ} {N: ClosedM n} {g: C(N.X,G (n+1))}
def sourceF (N: ClosedM n):=AtlasF.ofPos N.pos
def plusF (N: ClosedM n):=(AtlasF.flat ℝ).prod (sourceF N)
def jrep (j: ℝ × N.X → D (n+1)) (x: N.X): JetSpace (n+1) → D (n+1):=
  j ∘ (plusF N |>.e (0,x)).symm
def Amap (j: ℝ × N.X → D (n+1)) (x: N.X):=
  fderiv ℝ (jrep (N:=N) j x) (0,(sourceF N).e x x)
structure Field (g: C(N.X,G (n+1))) where
  j: ℝ × N.X → D (n+1)
  sj: ∀ p,(plusF N).Smooth j p
  inj: ∀ x,Injective (Amap (N:=N) j x)
  ran: ∀ x,range (g x).val = range (Amap (N:=N) j x)
lemma field_exists (hg: Realized g): Nonempty (Field (N:=N) g):=by
  let: ChartedSpace (ℝ × E (n+1)) (ℝ × N.X):=prodChartedSpace ℝ ℝ (E (n+1)) N.X
  obtain ⟨j,hj,h⟩:=N.jet hg
  have he (x: N.X): mfderiv 𝓘(ℝ,JetSpace (n+1)) 𝓘(ℝ,D (n+1)) j (0,x) =
      Amap (N:=N) j x:=by
    rw [((hj (0,x)).mdifferentiableAt (by simp)).mfderiv]
    simp only [modelWithCornersSelf_coe,range_id,fderivWithin_univ]
    rfl
  refine ⟨⟨j,fun p ↦ ?_,fun x ↦ ?_,fun x ↦ ?_⟩⟩
  · have hh:=(contMDiffAt_iff.mp (hj p)).2
    simp only [modelWithCornersSelf_coe,range_id,contDiffWithinAt_univ] at hh
    exact hh
  · rw [← he]
    exact (h x).1
  · rw [← he]
    exact (h x).2
namespace Field
variable (J: Field (N:=N) g)
def A (x: N.X): BasisD (n+1):=Amap (N:=N) J.j x
lemma ai (x: N.X): Injective (J.A x):=J.inj x
lemma sjrep (x: N.X):
    ContDiffAt ℝ ∞ (jrep (N:=N) J.j x) (0,(sourceF N).e x x):=J.sj (0,x)
lemma trans {x y: N.X} (hy: y ∈ ((sourceF N).e x).source):
    ∃ L: JetSpace (n+1) →L[ℝ] JetSpace (n+1),
      0 < L.det ∧ J.A y =
        fderiv ℝ (jrep (N:=N) J.j x) (0,(sourceF N).e x y) ∘L L:=by
  let p: ℝ × N.X:=(0,y)
  let P:=plusF N
  let a:=P.e p
  let b:=P.e (0,x)
  have ha: p ∈ a.source:=P.mem p
  have hb: p ∈ b.source:=⟨trivial,hy⟩
  have sh: Up (b ∘ a.symm) (a p):=P.shift _ _ _ ha hb
  have hx: ContDiffAt ℝ ∞ (J.j ∘ b.symm) (b p):=(J.sj p).inChart hb
  have h': DifferentiableAt ℝ (J.j ∘ b.symm) ((b ∘ a.symm) (a p)):=by
    rw [comp_apply,a.left_inv ha]
    exact hx.differentiableAt (by simp)
  refine ⟨_,sh.2,?_⟩
  have h: J.j ∘ a.symm =ᶠ[𝓝 (a p)] (J.j ∘ b.symm) ∘ (b ∘ a.symm):=by
    filter_upwards [(back_tendsto ha).eventually (b.eventually_left_inverse hb)] with z hz
    simp [hz]
  change fderiv ℝ (J.j ∘ a.symm) (a p) = fderiv ℝ (J.j ∘ b.symm) (b p) ∘L _
  rw [h.fderiv_eq,fderiv_comp _ h' sh.diff,comp_apply,a.left_inv ha]
def loc (x: N.X) (v: E (n+1)):=fderiv ℝ (jrep (N:=N) J.j x) (0,v)
lemma loc_smooth (x: N.X): ContDiffAt ℝ ∞ (J.loc x) ((sourceF N).e x x):=
  ((J.sjrep x).fderiv_right (m:=∞) (by simp)).comp _ (contDiffAt_const.prodMk contDiffAt_id)
lemma loc_eq (x: N.X):
    ∀ᶠ v in 𝓝 ((sourceF N).e x x),
      ∃ L: JetSpace (n+1) →L[ℝ] JetSpace (n+1),0 < L.det ∧
        J.A (((sourceF N).e x).symm v) = J.loc x v ∘L L:=by
  let a:=(sourceF N).e x
  filter_upwards [a.open_target.mem_nhds (a.map_source ((sourceF N).mem x))] with v hv
  obtain ⟨L,hL,h⟩:=J.trans (a.map_target hv)
  refine ⟨L,hL,?_⟩
  change J.A (a.symm v) = J.loc x (a (a.symm v)) ∘L L at h
  rwa [a.right_inv hv] at h
def pr (x: N.X):=projJet (J.A x)
lemma pr_smooth (x: N.X): (sourceF N).Smooth J.pr x:=by
  have h: ContDiffAt ℝ ∞ projJet (J.loc x ((sourceF N).e x x)):=
    projJet_smooth (J.ai x)
  apply (h.comp _ (J.loc_smooth x)).congr_of_eventuallyEq
  filter_upwards [J.loc_eq x] with v hv
  obtain ⟨L,hL,hv⟩:=hv
  have hin: Injective (J.loc x v):=by
    have h':=J.ai (((sourceF N).e x).symm v)
    rw [hv] at h'
    have hs: Surjective L:=(L.toContinuousLinearEquivOfDetNeZero hL.ne').surjective
    intro v w
    obtain ⟨v,rfl⟩:=hs v
    obtain ⟨w,rfl⟩:=hs w
    exact fun e ↦ congrArg L (h' e)
  simp only [comp_apply,pr,hv,projJet_change hin L hL.ne']
def prG: C(N.X,G (n+1)):=
  ⟨fun x ↦ ⟨J.pr x,(projJet_plane (J.ai x)).idem⟩,
    (continuous_iff_continuousAt.mpr fun x ↦ (J.pr_smooth x).cont).subtype_mk _⟩
lemma pr_correct (x: N.X): correct (J.pr x):=
  ⟨_,_,projJet_plane (J.ai x)⟩
lemma pr_range (x: N.X): range (g x).val = range (J.prG x).val:=
  (J.ran x).trans (projJet_range (J.ai x)).symm
variable {B: Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  (R: Ret (n+1)) [Nonempty (Tot R)] (e: N.X → B) (t: ℝ)
lemma mem (x: N.X): J.pr x ∈ R.V:=(R.fix (J.prG x) (J.pr_correct x)).1
lemma plane (x: N.X): OnPlane (R.Q (J.pr x)) (J.A x) (adjBack (J.A x)):=by
  have h: R.Q (J.pr x) = J.pr x:=(R.fix (J.prG x) (J.pr_correct x)).2
  rw [h]
  exact projJet_plane (J.ai x)
def posn (y: Param B (n+1) × N.X):=y.1.1.1 + J.pr y.2
def tube (y: Param B (n+1) × N.X): Ground B R:=
  (R.pack (J.posn y) (sendJet (R.Q (J.posn y)) (J.A y.2) y.1.2.2.2 y.1.1.2.2),
   y.1.2.1 + e y.2,y.1.2.2.1 + t,y.1.2.2.2 + J.j (y.1.1.2.1,y.2))
lemma tube_zero (x: N.X):
    J.tube R e t (0,x) = (R.pack (J.pr x) 0,e x,t,J.j (0,x)):=by
  simp only [tube,posn,Prod.fst_zero,Prod.snd_zero,zero_add,sendJet_zero]
lemma tube_inj (hi: Injective e):
    Injective (fun x ↦ J.tube R e t (0,x)):=by
  intro x y h
  simp only [tube_zero] at h
  exact hi (congrArg (fun z: Ground B R ↦ z.2.1) h)
lemma tube_hom [FiniteDimensional ℝ B] (r: C(G (n+1),Ground B R))
    (h: ∀ p: G (n+1),correct p.val → r p = (R.pack p.val 0,0))
    (hc: Continuous (fun x ↦ J.tube R e t (0,x))):
    (⟨_,hc⟩: C(N.X,Ground B R)).Homotopic (r.comp g):=
  center_hom r h g J.prG J.pr_range J.pr_correct _ fun x ↦
    congrArg Prod.fst (J.tube_zero R e t x)
lemma tube_coord {p: MatD (n+1)} (C: BaseChart R p)
    (y: Param B (n+1) × N.X) (hy: J.posn y ∈ C.U):
    C.f (J.tube R e t y).1 =
      (J.posn y,C.T (J.posn y) y.1.2.2.2,
        y.1.1.2.2 * (C.T (J.posn y) ∘L J.A y.2).det / area (J.A y.2)):=by
  simp only [tube,BaseChart.f,R.pack_val (sendJet_mem R (C.sub hy) _ _ _),
    sendJet_read (C.eq _ hy)]
lemma tube_mem {p: MatD (n+1)} (C: BaseChart R p)
    (y: Param B (n+1) × N.X) (hy: J.posn y ∈ C.U):
    (J.tube R e t y).1 ∈ C.chart.source:=by
  change (J.tube R e t y).1.val.1 ∈ C.U
  simp only [tube,R.pack_val (sendJet_mem R (C.sub hy) _ _ _)]
  exact hy
lemma ratio_loc (x: N.X):
    ∀ᶠ v in 𝓝 ((sourceF N).e x x),∀ T: DualD (n+1),
      (T ∘L J.A (((sourceF N).e x).symm v)).det / area (J.A (((sourceF N).e x).symm v)) =
      (T ∘L J.loc x v).det / area (J.loc x v):=by
  filter_upwards [J.loc_eq x] with v hv T
  obtain ⟨L,hL,hv⟩:=hv
  rw [hv,← ContinuousLinearMap.comp_assoc,det_comp',area_comp _ _ hL,mul_comm L.det,
    mul_div_mul_right _ _ hL.ne']
end Field
end MGa
end
noncomputable section
namespace MGa
open OMA.S_mo_362233 Function Set Filter
open scoped Manifold ContDiff Topology
variable {X Y: Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A B C D': Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
  [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup D'] [NormedSpace ℝ D']
def Firm (f: A → B) (x: A): Prop:=
  (∀ᶠ z in 𝓝 x,ContDiffAt ℝ ∞ f z) ∧ Injective (fderiv ℝ f x)
variable {f: A → B} {x: A}
lemma Firm.congr {g: A → B} (h: Firm f x) (e: g =ᶠ[𝓝 x] f): Firm g x:=
  ⟨(h.1.and (eventually_eventually_nhds.mpr e)).mono fun _ hz ↦
      hz.1.congr_of_eventuallyEq hz.2,(e.fderiv_eq (𝕜:=ℝ)).symm ▸ h.2⟩
lemma Firm.linear (h: Firm f x) (S: C ≃L[ℝ] A) (T: B ≃L[ℝ] D') {z: C} (hz: S z = x):
    Firm (T ∘ f ∘ S) z:=by
  subst x
  constructor
  · filter_upwards [S.continuous.continuousAt.eventually h.1] with y hy
    exact T.contDiff.contDiffAt.comp y (hy.comp y S.contDiff.contDiffAt)
  · have d:=((h.1.self_of_nhds).differentiableAt (by simp)).hasFDerivAt
    rw [(T.hasFDerivAt.comp _ (d.comp z S.hasFDerivAt)).fderiv]
    exact T.injective.comp (h.2.comp S.injective)
variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
lemma rising {f: X → Y} {P: AtlasF X A} {Q: AtlasF Y A} {x: X}
    (hm: ∀ᶠ z in 𝓝 (P.e x x),f ((P.e x).symm z) ∈ (Q.e (f x)).source)
    (hu: ∀ᶠ z in 𝓝 (P.e x x),Up (Q.e (f x) ∘ f ∘ (P.e x).symm) z):
    ∀ᶠ y in 𝓝 x,LocalUp P Q f y:=by
  let a:=P.e x
  let b:=Q.e (f x)
  have ha: x ∈ a.source:=P.mem x
  have h:=a.continuousAt ha
  filter_upwards [a.open_source.mem_nhds ha,h.eventually (eventually_eventually_nhds.mpr hm),
    h.eventually hu] with y hy hv hy'
  have hb: f y ∈ b.source:=by
    simpa only [show (P.e x).symm (a y) = y from a.left_inv hy] using hv.self_of_nhds
  have he: (b ∘ f ∘ a.symm) (a y) = b (f y):=by simp [a.left_inv hy]
  have hc: ContinuousAt (f ∘ a.symm) (a y):=by
    have e: ContinuousAt b.symm ((b ∘ f ∘ a.symm) (a y)):=
      he.symm ▸ b.continuousAt_symm (b.map_source hb)
    exact (e.comp hy'.1.continuousAt).congr
      (hv.mono fun z hz ↦ b.left_inv hz)
  have hf: ContinuousAt f y:=(hc.comp (a.continuousAt hy)).congr
    ((a.eventually_left_inverse hy).mono fun z hz ↦ congrArg f hz)
  have hu':=hy'.trans (Q.mate_e _ hb).1 he
  have h':=(show Up _ _ from (P.mate_e _ hy).2).trans hu'
    (by simp [a,(P.e y).left_inv (P.mem _)])
  refine ⟨hf,h'.congr ?_⟩
  have ht:=back_tendsto (P.mem y)
  filter_upwards [ht.eventually (a.eventually_left_inverse hy),
    (hf.tendsto.comp ht).eventually (b.eventually_left_inverse hb)] with z hz hv'
  change Q.e _ (f ((P.e y).symm z)) =
    Q.e _ (b.symm (b (f (a.symm (a ((P.e y).symm z))))))
  rw [hz]
  exact (congrArg _ hv').symm
variable {P: AtlasF X B} {Q: AtlasF Y (A × B)} {u: A × X → Y}
def spin (R: A ≃L[ℝ] A) (u: A × X → Y) (p: A × X): Y:=u (R p.1,p.2)
def spun (P: AtlasF X B) (Q: AtlasF Y (A × B)) (u: A × X → Y): Set X:=
  {x | ∀ᶠ z in 𝓝 ((0:A),x),LocalUp ((AtlasF.flat A).prod P) Q u z}
lemma spun_open (P: AtlasF X B) (Q: AtlasF Y (A × B)) (u: A × X → Y):
    IsOpen (spun P Q u):=
  isOpen_setOfPred_eventually_nhds.preimage
    (continuous_const.prodMk continuous_id: Continuous (fun x: X ↦ ((0:A),x)))
def repF (P: AtlasF X B) (Q: AtlasF Y (A × B)) (u: A × X → Y) (x: X) (z: A × B):=
  Q.e (u (0,x)) (u (z.1,(P.e x).symm z.2))
def Stiff (P: AtlasF X B) (Q: AtlasF Y (A × B)) (u: A × X → Y) (x: X): Prop:=
  (∀ᶠ z: A × B in 𝓝 (0,P.e x x),u (z.1,(P.e x).symm z.2) ∈ (Q.e (u (0,x))).source) ∧
  Firm (repF P Q u x) (0,P.e x x)
lemma Stiff.pos {x: X} (h: Stiff P Q u x)
    (hd: 0 < (fderiv ℝ (repF P Q u x) (0,P.e x x)).det):
    x ∈ spun P Q u:=by
  have h': Up (repF P Q u x) (0,P.e x x):=⟨h.2.1.self_of_nhds,hd⟩
  exact rising (x:=((0:A),x)) (P:=(AtlasF.flat A).prod P) h.1 (h.2.1.and h'.eventually_det)
def boost (R: A ≃L[ℝ] A): (A × B) ≃L[ℝ] (A × B):=
  R.prodCongr (ContinuousLinearEquiv.refl ℝ B)
lemma rep_spin (P: AtlasF X B) (Q: AtlasF Y (A × B)) (u: A × X → Y)
    (R: A ≃L[ℝ] A) (x: X):
    repF P Q (spin R u) x = repF P Q u x ∘ boost R:=by
  ext1 v
  simp [repF,spin,boost]
lemma Stiff.spin {x: X} (h: Stiff P Q u x) (R: A ≃L[ℝ] A):
    Stiff P Q (spin R u) x:=by
  have e: boost R (0,P.e x x) = (0,P.e x x):=by simp [boost]
  constructor
  · have t: Tendsto (boost R) (𝓝 (0,P.e x x)) (𝓝 (0,P.e x x)):=by
      simpa only [e] using (boost R).continuous.tendsto (0,P.e x x)
    filter_upwards [t.eventually h.1] with z hz
    simp only [MGa.spin,map_zero]
    exact hz
  · rw [rep_spin]
    exact h.2.linear (boost R) (ContinuousLinearEquiv.refl ℝ _) e
lemma det_spin (R: A ≃L[ℝ] A) (hR: R.toLinearEquiv.toLinearMap.det = -1) (x: X)
    (h: Stiff P Q u x):
    (fderiv ℝ (repF P Q (spin R u) x) (0,P.e x x)).det =
      -(fderiv ℝ (repF P Q u x) (0,P.e x x)).det:=by
  let z: A × B:=(0,P.e x x)
  have e: boost R z = z:=by simp [boost,z]
  have hd: DifferentiableAt ℝ (repF P Q u x) (boost R z):=by
    rw [e]
    exact h.2.1.self_of_nhds.differentiableAt (by simp)
  rw [rep_spin,(hd.hasFDerivAt.comp z (boost (B:=B) R).hasFDerivAt).fderiv,det_comp',e]
  change _ * LinearMap.det (R.toLinearEquiv.toLinearMap.prodMap (LinearMap.id: B →ₗ[ℝ] B)) = _
  rw [LinearMap.det_prodMap,LinearMap.det_id,hR,mul_one,mul_neg_one]
lemma spin_up [PreconnectedSpace X] (ha: 0 < Module.finrank ℝ A)
    (h: ∀ x,Stiff P Q u x):
    ∃ R: A ≃L[ℝ] A,∀ x,x ∈ spun P Q (spin R u):=by
  obtain ⟨R,hR⟩:=neg_det ha
  have he: (spun P Q u)ᶜ = spun P Q (spin R u):=by
    ext x
    let L:=fderiv ℝ (repF P Q u x) (0,P.e x x)
    have hL: L.det ≠ 0:=
      (LinearEquiv.ofInjectiveEndo L.toLinearMap (h x).2.2).isUnit_det'.ne_zero
    have hm: x ∈ spun P Q u → 0 < L.det:=fun t ↦ t.self_of_nhds.2.2
    have hn: x ∈ spun P Q (spin R u) → 0 < -L.det:=by
      rw [show -L.det = _ from (det_spin R hR x (h x)).symm]
      exact fun t ↦ t.self_of_nhds.2.2
    constructor
    · intro t
      apply ((h x).spin R).pos
      rw [det_spin R hR x (h x)]
      exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp fun k ↦ t ((h x).pos k)) hL)
    · exact fun t k ↦ (not_lt_of_ge (hm k).le) (neg_pos.mp (hn t))
  have hc: IsClopen (spun P Q u):=⟨isOpen_compl_iff.mp
    (by rw [he]; exact spun_open _ _ _),spun_open _ _ _⟩
  rcases isClopen_iff.mp hc with h'|h'
  · exact ⟨R,fun x ↦ by rw [← he,h',compl_empty]; trivial⟩
  · exact ⟨ContinuousLinearEquiv.refl ℝ _,fun x ↦ show x ∈ spun P Q u by rw [h']; trivial⟩
lemma stiff_model {V: AtlasF Y D'} {u: C × X → Y} {x: X}
    (S: A ≃L[ℝ] C) (T: D' ≃L[ℝ] (A × B)) (L: B ≃L[ℝ] B)
    (hm: ∀ᶠ z: C × B in 𝓝 (0,P.e x x),
      u (z.1,(P.e x).symm z.2) ∈ (V.e (u (0,x))).source)
    (hd: Firm (fun z: C × B ↦ V.e (u (0,x)) (u (z.1,(P.e x).symm z.2))) (0,P.e x x)):
    Stiff (P.model L) (V.model T) (fun p ↦ u (S p.1,p.2)) x:=by
  let H:=S.prodCongr L.symm
  have e: H (0,L (P.e x x)) = (0,P.e x x):=by simp [H]
  constructor
  · have t: Tendsto H (𝓝 (0,L (P.e x x))) (𝓝 (0,P.e x x)):=by
      simpa only [e] using H.continuous.tendsto (0,L (P.e x x))
    filter_upwards [t.eventually hm] with z hz
    rw [map_zero]
    exact hz
  · unfold repF
    simp only [map_zero]
    exact hd.linear H T e
lemma orient_model [PreconnectedSpace X] {V: AtlasF Y D'} {u: C × X → Y}
    (ha: 0 < Module.finrank ℝ A)
    (S: A ≃L[ℝ] C) (T: D' ≃L[ℝ] (A × B)) (L: B ≃L[ℝ] B)
    (hm: ∀ x,∀ᶠ z: C × B in 𝓝 (0,P.e x x),
      u (z.1,(P.e x).symm z.2) ∈ (V.e (u (0,x))).source)
    (hd: ∀ x,Firm (fun z: C × B ↦ V.e (u (0,x)) (u (z.1,(P.e x).symm z.2))) (0,P.e x x)):
    ∃ f: A × X → Y,(∀ x,∀ᶠ z in 𝓝 ((0:A),x),
      LocalUp ((AtlasF.flat A).prod (P.model L)) (V.model T) f z) ∧
      ∃ h: Continuous (fun x ↦ u (0,x)),∀ x,u (0,x) = f (0,x):=by
  obtain ⟨R,hR⟩:=spin_up ha (fun x ↦ stiff_model (V:=V) (u:=u) (P:=P) S T L (hm x) (hd x))
  let f: A × X → Y:=fun p ↦ u (S (R p.1),p.2)
  have e: (fun x ↦ u (0,x)) = (fun x ↦ f (0,x)):=by simp [f]
  refine ⟨f,hR,?_,fun x ↦ congrFun e x⟩
  rw [e]
  exact continuous_iff_continuousAt.mpr fun x ↦
    (show ContinuousAt f (0,x) from (hR x).self_of_nhds.1).comp
      (continuousAt_const.prodMk continuousAt_id)
end MGa
end
noncomputable section
namespace MGa
open OMA.S_mo_362233 Function Set Filter
open scoped Manifold ContDiff Topology
variable {d: ℕ} {B: Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
abbrev PX (B: Type) (d: ℕ):=Param B d × E d
def localTube (p: E d → MatD d) (q: PX B d → DualD d) (c: PX B d → ℝ)
    (e: E d → B) (t: ℝ) (j: JetSpace d → D d) (z: PX B d): SpaceD B d:=
  ((z.1.1.1 + p z.2,q z z.1.2.2.2,z.1.1.2.2 * c z),
    z.1.2.1 + e z.2,z.1.2.2.1 + t,z.1.2.2.2 + j (z.1.1.2.1,z.2))
variable {p: E d → MatD d} {q: PX B d → DualD d} {c: PX B d → ℝ}
    {e: E d → B} {j: JetSpace d → D d} {x: E d}
set_option maxHeartbeats 1600000 in
lemma localTube_inj (t: ℝ) (hp: DifferentiableAt ℝ p x)
    (hq: DifferentiableAt ℝ q (0,x)) (hc: DifferentiableAt ℝ c (0,x))
    (he: DifferentiableAt ℝ e x) (hj: DifferentiableAt ℝ j (0,x))
    (h: (q (0,x) ∘L fderiv ℝ j (0,x)).det ≠ 0) (hc': c (0,x) ≠ 0):
    Injective (fderiv ℝ (localTube p q c e t j) (0,x)):=by
  let y: PX B d:=(0,x)
  have a:=hasFDerivAt_fst (𝕜:=ℝ) (p:=y)
  have b:=hasFDerivAt_snd (𝕜:=ℝ) (p:=y)
  have d1:=a.fst.fst.add (hp.hasFDerivAt.comp y b)
  have d2:=hq.hasFDerivAt.clm_apply a.snd.snd.snd
  have d3:=a.fst.snd.snd.fun_mul hc.hasFDerivAt
  have d4:=a.snd.fst.add (he.hasFDerivAt.comp y b)
  have d5:=a.snd.snd.fst.add_const t
  have d6:=a.snd.snd.snd.add (hj.hasFDerivAt.comp y (a.fst.snd.fst.prodMk b))
  have df:=(d1.prodMk (d2.prodMk d3)).prodMk (d4.prodMk (d5.prodMk d6))
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨⟨⟨r,s,u⟩,b',z,w⟩,v⟩ H
  have hh: fderiv ℝ (localTube p q c e t j) (0,x) = _:=df.fderiv
  rw [hh] at H
  simp only [ContinuousLinearMap.prod_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.flip_apply,Prod.mk_eq_zero,Prod.fst_zero,Prod.snd_zero,
    map_zero,add_zero,zero_smul,zero_add,smul_eq_mul,y] at H
  obtain ⟨⟨hr,hw,hu⟩,hb,hz,hj'⟩:=H
  have hw':=congrArg (q (0,x)) hj'
  rw [map_add,hw,zero_add,map_zero] at hw'
  have hv:=((q (0,x) ∘L fderiv ℝ j (0,x)).toContinuousLinearEquivOfDetNeZero h).injective
  have H: (s,v) = (0: JetSpace d):=hv (hw'.trans (map_zero _).symm)
  obtain ⟨rfl,rfl⟩:=Prod.mk_eq_zero.mp H
  have hu':=(mul_eq_zero.mp hu).resolve_left hc'
  change w + (fderiv ℝ j (0,x)) 0 = 0 at hj'
  simp at hr hb hj'
  change u = 0 at hu'
  change z = 0 at hz
  simp [hr,hb,hj',hu',hz]
lemma localTube_smooth (t: ℝ) {z: PX B d} (hp: ContDiffAt ℝ ∞ p z.2)
    (hq: ContDiffAt ℝ ∞ q z) (hc: ContDiffAt ℝ ∞ c z)
    (he: ContDiffAt ℝ ∞ e z.2) (hj: ContDiffAt ℝ ∞ j (z.1.1.2.1,z.2)):
    ContDiffAt ℝ ∞ (localTube p q c e t j) z:=by
  have a: ContDiffAt ℝ ∞ Prod.fst z:=contDiffAt_fst
  have b: ContDiffAt ℝ ∞ Prod.snd z:=contDiffAt_snd
  exact ((a.fst.fst.add (hp.comp z b)).prodMk
    ((hq.clm_apply a.snd.snd.snd).prodMk (a.fst.snd.snd.mul hc))).prodMk
    ((a.snd.fst.add (he.comp z b)).prodMk ((a.snd.snd.fst.add contDiffAt_const).prodMk
      (a.snd.snd.snd.add (hj.comp z (a.fst.snd.fst.prodMk b)))))
def volRatio (q: PX B d → DualD d) (j: JetSpace d → D d) (z: PX B d): ℝ:=
  (q z ∘L fderiv ℝ j (0,z.2)).det / area (fderiv ℝ j (0,z.2))
lemma volRatio_smooth (hq: ∀ᶠ z in 𝓝 ((0: Param B d),x),ContDiffAt ℝ ∞ q z)
    (hj: ∀ᶠ y in 𝓝 ((0:ℝ),x),ContDiffAt ℝ ∞ j y)
    (hi: Injective (fderiv ℝ j (0,x))):
    ∀ᶠ z in 𝓝 ((0: Param B d),x),ContDiffAt ℝ ∞ (volRatio q j) z:=by
  let b: PX B d → JetSpace d:=fun z ↦ (0,z.2)
  have hb: ContDiff ℝ ∞ b:=contDiff_const.prodMk contDiff_snd
  have hd: ∀ᶠ z in 𝓝 ((0: Param B d),x),ContDiffAt ℝ ∞ (fderiv ℝ j ∘ b) z:=
    (hb.continuous.continuousAt.eventually hj).mono fun z hz ↦
      (hz.fderiv_right (m:=∞) (by simp)).comp z hb.contDiffAt
  have ht:=(smooth_det.comp gram_smooth).continuous.continuousAt.comp
    hd.self_of_nhds.continuousAt
  filter_upwards [hq,hd,ht.eventually_ne (gram_ne hi)] with z hz hd' hn
  have hne: Injective (fderiv ℝ j (b z)):=by
    let A:=fderiv ℝ j (b z)
    apply (injective_iff_map_eq_zero A).mpr
    intro v hv
    apply ((gram A).toContinuousLinearEquivOfDetNeZero hn).injective
    change dag A (A v) = dag A (A 0)
    simp [hv]
  have ha:=(area_smooth hne).comp z hd'
  have ht':=smooth_det.contDiffAt.comp z (hz.clm_comp hd')
  exact ht'.div ha (area_pos hne).ne'
lemma localTube_firm (t: ℝ)
    (hp: ∀ᶠ v in 𝓝 x,ContDiffAt ℝ ∞ p v)
    (hq: ∀ᶠ z in 𝓝 ((0: Param B d),x),ContDiffAt ℝ ∞ q z)
    (he: ∀ᶠ v in 𝓝 x,ContDiffAt ℝ ∞ e v)
    (hj: ∀ᶠ y in 𝓝 ((0:ℝ),x),ContDiffAt ℝ ∞ j y)
    (hi: Injective (fderiv ℝ j (0,x)))
    (h: (q (0,x) ∘L fderiv ℝ j (0,x)).det ≠ 0):
    Firm (localTube p q (volRatio q j) e t j) (0,x):=by
  have hc:=volRatio_smooth hq hj hi
  constructor
  · have a: Continuous (fun z: PX B d ↦ (z.1.1.2.1,z.2)):=by fun_prop
    have b: ContinuousAt Prod.snd ((0: Param B d),x):=continuousAt_snd
    filter_upwards [b.eventually hp,hq,hc,b.eventually he,
      a.continuousAt.eventually hj] with z hz hq' hc' he' hj'
    exact localTube_smooth t hz hq' hc' he' hj'
  · exact localTube_inj t (hp.self_of_nhds.differentiableAt (by simp))
      (hq.self_of_nhds.differentiableAt (by simp)) (hc.self_of_nhds.differentiableAt (by simp))
      (he.self_of_nhds.differentiableAt (by simp)) (hj.self_of_nhds.differentiableAt (by simp))
      h (div_ne_zero h (area_pos hi).ne')
variable [FiniteDimensional ℝ B]
lemma AtlasF.Smooth.near {X W: Type} [TopologicalSpace X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {P: AtlasF X W} {F: X → B} (h: ∀ x,P.Smooth F x) (x: X):
    ∀ᶠ y in 𝓝 (P.e x x),ContDiffAt ℝ ∞ (F ∘ (P.e x).symm) y:=
  ((P.e x).open_target.eventually_mem ((P.e x).map_source (P.mem x))).mono
    fun _ hy ↦ AtlasF.Smooth.target h hy
namespace Field
variable {n: ℕ} {N: ClosedM n} {g: C(N.X,G (n+1))} (J: Field (N:=N) g)
  (R: Ret (n+1)) [Nonempty (Tot R)] {e: N.X → B} (t: ℝ)
def inTube (e: N.X → B) (x: N.X) (z: PX B (n+1)): Ground B R:=
  J.tube R e t (z.1,((sourceF N).e x).symm z.2)
set_option maxHeartbeats 1600000 in
lemma inTube_chart (he: ∀ x,(sourceF N).Smooth e x) (x: N.X):
    let a:=(sourceF N).e x
    let b:=(groundAtlas B R).e (J.tube R e t (0,x))
    (∀ᶠ z in 𝓝 (0,a x),J.inTube R t e x z ∈ b.source) ∧
    Firm (b ∘ J.inTube R t e x) (0,a x):=by
  intro a b
  let y:=(J.tube R e t (0,x)).1
  let C:=baseC R y.val.1 y.property.1
  have hmem: J.pr x ∈ C.U:=by
    have h: y.val.1 = J.pr x:=by
      simp only [y,J.tube_zero,R.pack_val (mk_zero _ _ (J.mem R x))]
    rw [← h]
    exact C.mem
  let p:=J.pr ∘ a.symm
  let r (z: PX B (n+1)):=z.1.1.1 + p z.2
  let q:=C.T ∘ r
  let l: PX B (n+1):=(0,a x)
  have hp:=AtlasF.Smooth.near J.pr_smooth x
  have hb: ContinuousAt Prod.snd l:=continuousAt_snd
  have hr: ∀ᶠ z in 𝓝 l,ContDiffAt ℝ ∞ r z:=by
    filter_upwards [hb.eventually hp] with z hz
    exact contDiffAt_fst.fst.fst.add (hz.comp z contDiffAt_snd)
  have rl: r l = J.pr x:=by
    simp only [r,l,p,comp_apply,a.left_inv ((sourceF N).mem x),Prod.fst_zero,zero_add]
  have hm: ∀ᶠ z in 𝓝 l,r z ∈ C.U:=
    hr.self_of_nhds.continuousAt.eventually (C.ho.eventually_mem (rl.symm ▸ hmem))
  have hq: ∀ᶠ z in 𝓝 l,ContDiffAt ℝ ∞ q z:=
    (hr.and hm).mono fun z hz ↦ (C.st _ hz.2).comp z hz.1
  constructor
  · filter_upwards [hm] with z hz
    exact ⟨J.tube_mem R e t C (z.1,a.symm z.2) hz,trivial⟩
  · have hd: (q l ∘L J.A x).det ≠ 0:=by
      rw [show q l = C.T (J.pr x) from congrArg C.T rl]
      exact (C.eq _ hmem).det_ne (J.plane R x)
    have hj: ∀ᶠ w in 𝓝 ((0:ℝ),a x),ContDiffAt ℝ ∞ (jrep (N:=N) J.j x) w:=
      AtlasF.Smooth.near J.sj (0,x)
    have h:=localTube_firm t hp hq (AtlasF.Smooth.near he x) hj (J.ai x) hd
    apply h.congr
    filter_upwards [hm,hb.eventually (J.ratio_loc x)] with z hz hv
    change (C.f (J.tube R e t (z.1,a.symm z.2)).1,_) = _
    rw [J.tube_coord R e t C (z.1,a.symm z.2) hz,mul_div_assoc,hv _]
    rfl
end Field
lemma full_room (n: ℕ) (h: Nonempty (ClosedM n)): Room B n:=by
  obtain ⟨R⟩:=ret_exists (n+1)
  have:=tot_nonempty R (goodG_nonempty h)
  obtain ⟨r,hr⟩:=zeroMap B R (goodG_nonempty h)
  obtain ⟨k,S,⟨T⟩⟩:=model_space B (n+1)
  refine ⟨k,Ground B R,inferInstance,inferInstance,inferInstance,
    (groundAtlas B R).model T,r,fun y ↦ y.2.2.1,?_⟩
  intro N g hg e he hi L t
  obtain ⟨J⟩:=field_exists hg
  have hs (x: N.X): (sourceF N).Smooth e x:=by
    have h':=(contMDiffAt_iff.mp (he x)).2
    simp only [modelWithCornersSelf_coe,range_id,contDiffWithinAt_univ] at h'
    exact h'
  have ha: 0 < Module.finrank ℝ (E (k+1)):=by simp [E]
  obtain ⟨f,hf,hc,heq⟩:=orient_model (V:=groundAtlas B R) (P:=sourceF N)
    (u:=J.tube R e t) ha S T L (fun x ↦ (J.inTube_chart R t hs x).1)
      (fun x ↦ (J.inTube_chart R t hs x).2)
  refine ⟨f,⟨_,hc⟩,hf,heq,J.tube_inj R e t hi,?_,J.tube_hom R e t r hr hc⟩
  intro x
  exact congrArg (fun y: Ground B R ↦ y.2.2.1) (J.tube_zero R e t x)
theorem thom_main: Thom:=room_thom fun _ _ _ _ n h ↦ full_room n h
end MGa
end
theorem OMA.solution: OMA.R_mo_362233_R1_H2_R1.H2:=MGa.of_thom MGa.thom_main
