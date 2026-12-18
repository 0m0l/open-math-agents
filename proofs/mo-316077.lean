import OMAStatements.S_mo_316077
import Mathlib

open Complex Real
open OMA.S_mo_316077
open scoped ComplexConjugate
noncomputable section
namespace AH
variable {V : Type} [AddCommGroup V] [Module ℂ V] {Λ : AddSubgroup V}
  {H G : V → V → ℂ} {α β : Λ → ℂ}

lemma ar (h : IsHermitianForm H) (x y z : V) :
    H x (y + z) = H x y + H x z := by
  rw [h.2.2 (y+z), h.1, map_add, ← h.2.2, ← h.2.2]

lemma sr (h : IsHermitianForm H) (x y : V) (c : ℂ) :
    H x (c • y) = conj c * H x y := by
  rw [h.2.2 (c • y), h.2.1, map_mul, ← h.2.2]

lemma zl (h : IsHermitianForm H) (x : V) : H 0 x = 0 := by
  simpa using h.2.1 0 x x

lemma diag (h : IsHermitianForm H) (x : V) : (H x x).im = 0 := by
  have e := congrArg Complex.im (h.2.2 x x)
  rw [conj_im] at e
  linarith

def E (H : V → V → ℂ) (x y : V) :=
  Complex.exp ((Real.pi : ℂ) * I * ((H x y).im : ℂ))

lemma sym (h : IsRiemannForm Λ H) {x y : V} (hx : x ∈ Λ) (hy : y ∈ Λ) :
    E H x y = E H y x := by
  obtain ⟨n, hn⟩ := h.2 x hx y hy
  unfold E
  rw [h.1.2.2 x y, conj_im, hn, ofReal_neg, ofReal_intCast]
  rw [← mul_one (Complex.exp (_ * -_)), ← exp_int_mul_two_pi_mul_I n, ← Complex.exp_add]
  congr 1
  ring

lemma en (x y : V) : ‖E H x y‖ = 1 := by
  simp [E, Complex.norm_exp]

lemma ea (h : IsHermitianForm H) (x y z w : V) :
    E H (x+y) (z+w) = E H x z * E H x w * (E H y z * E H y w) := by
  simp only [E, h.1, ar h, add_im, ofReal_add, mul_add, Complex.exp_add]

lemma coc (h : IsRiemannForm Λ H) (a : IsSemicharacter Λ H α)
    (x y : Λ) (v : V) :
    OMA.S_mo_316077.canonicalFactor H α (x+y) v =
    OMA.S_mo_316077.canonicalFactor H α x (v+y.val) * OMA.S_mo_316077.canonicalFactor H α y v := by
  unfold OMA.S_mo_316077.canonicalFactor
  rw [a.2, show Complex.exp _ = E H y.val x.val from sym h x.property y.property]
  simp only [E, AddSubgroup.coe_add, h.1.1, ar h.1]
  rw [mul_mul_mul_comm (α x) (Complex.exp _) (α y), mul_assoc, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 2
  have d : H x.val y.val = H y.val x.val - 2 * I * ((H y.val x.val).im : ℂ) := by
    rw [h.1.2.2 y.val x.val]
    apply Complex.ext <;> simp <;> ring
  rw [d]
  ring

lemma liftChar [Module ℝ V] {m : ℕ} {b : Fin m → V}
    (f : IsFullLattice m b Λ) (h : IsRiemannForm Λ H) :
    ∃ α : Λ → ℂ, IsSemicharacter Λ H α := by
  let B := Module.Basis.mk f.1 f.2.1.ge
  let p (i : Fin m) (x : Λ) := B.repr x.val i • B i
  have pa (i : Fin m) (x y : Λ) : p i (x+y) = p i x + p i y := by
    simp [p, add_smul]
  have pc (i : Fin m) (x : Λ) : ∃ n : ℤ, p i x = n • B i := by
    obtain ⟨x,hx⟩ := x
    simp only [p]
    rw [f.2.2] at hx
    induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨j,rfl⟩ := hy
      rw [show b j = B j by simp [B], Module.Basis.repr_self_apply]
      split
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ u v =>
      obtain ⟨r,hr⟩ := u
      obtain ⟨s,hs⟩ := v
      exact ⟨r+s, by simp [add_smul,hr,hs]⟩
    | neg x _ u =>
      obtain ⟨r,hr⟩ := u
      exact ⟨-r, by simp [hr]⟩
  have pm (i : Fin m) (x : Λ) : p i x ∈ Λ := by
    obtain ⟨n,hn⟩ := pc i x
    rw [hn]
    apply Λ.zsmul_mem
    rw [f.2.2]
    exact AddSubgroup.subset_closure ⟨i, by simp [B]⟩
  have pd (i : Fin m) (x y : Λ) : E H (p i x) (p i y) = 1 := by
    obtain ⟨n,hn⟩ := pc i x
    obtain ⟨k,hk⟩ := pc i y
    rw [hn,hk, ← Int.cast_smul_eq_zsmul ℂ, ← Int.cast_smul_eq_zsmul ℂ]
    simp [E,h.1.2.1,sr h.1,diag h.1]
  let q (s : Finset (Fin m)) (x : Λ) := ∑ i ∈ s, p i x
  have aux (s : Finset (Fin m)) : ∃ a : Λ → ℂ, (∀ x, ‖a x‖ = 1) ∧
      ∀ x y, a (x+y) = a x * a y * E H (q s x) (q s y) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 1, by simp, by simp [q,E,zl h.1]⟩
    | @insert i s hi ih =>
      obtain ⟨a,an,aa⟩ := ih
      refine ⟨fun x => a x * E H (p i x) (q s x), fun x => by rw [norm_mul,an,en,mul_one], ?_⟩
      intro x y
      have qi (z : Λ) : q (insert i s) z = p i z + q s z := Finset.sum_insert hi
      have qa : q s (x+y) = q s x + q s y := by simp [q,pa,Finset.sum_add_distrib]
      dsimp only
      rw [aa,pa,qa,qi,qi,ea h.1,ea h.1,pd,
        sym h (pm i y) (Λ.sum_mem fun j (_ : j ∈ s) => pm j x : q s x ∈ Λ)]
      ring
  obtain ⟨a,an,aa⟩ := aux Finset.univ
  have qu (x : Λ) : q Finset.univ x = x.val := B.sum_repr x.val
  exact ⟨a,an, fun x y => by simpa only [qu,E] using aa x y⟩

lemma unique [Module ℝ V] [IsScalarTower ℝ ℂ V] {m : ℕ} {b : Fin m → V}
    (f : IsFullLattice m b Λ) (L : V →ₗ[ℂ] ℂ)
    (h : IsRiemannForm Λ H) (a : IsSemicharacter Λ H α)
    (g : IsRiemannForm Λ G) (d : IsSemicharacter Λ G β)
    (e : ∀ (x : Λ) (v : V), OMA.S_mo_316077.canonicalFactor H α x v =
      OMA.S_mo_316077.canonicalFactor G β x v * Complex.exp (L x.val)) :
    H = G ∧ α = β := by
  have r (x : Λ) (v : V) := congrArg norm (e x v)
  simp only [OMA.S_mo_316077.canonicalFactor, norm_mul, a.1,d.1,one_mul, Complex.norm_exp,
    ← Real.exp_add, Real.exp_injective.eq_iff, add_re, mul_re, ofReal_re,
    ofReal_im, zero_mul, sub_zero] at r
  have l (x : Λ) (v : V) : (H v x.val).re = (G v x.val).re := by
    have r0 := r x 0
    rw [zl h.1,zl g.1] at r0
    apply mul_left_cancel₀ Real.pi_ne_zero
    simp only [zero_re,mul_zero] at r0
    linarith [r x v]
  have lr (x : Λ) : (L x.val).re = 0 := by
    have t := r x x.val
    rw [l x] at t
    simp only [div_ofNat_im, ofReal_im, zero_div, zero_mul, sub_zero] at t
    linarith
  have extL (F : V → ℂ) (ha : ∀ x y, F (x+y) = F x + F y)
      (hs : ∀ (c : ℂ) x, F (c • x) = c * F x)
      (hz : ∀ x : Λ, (F x.val).re = 0) (v : V) : F v = 0 := by
    have z (w : V) : (F w).re = 0 := by
      have hw : w ∈ Submodule.span ℝ (Set.range b) := by rw [f.2.1]; trivial
      induction hw using Submodule.span_induction with
      | mem x hx => exact hz ⟨x, by rw [f.2.2]; exact AddSubgroup.subset_closure hx⟩
      | zero => simpa using hz 0
      | add x y _ _ u v => simp [ha,u,v]
      | smul c x _ u => rw [← algebraMap_smul ℂ c x, hs]; simp [u]
    apply Complex.ext (z v)
    simpa [hs] using z (I • v)
  have he : H = G := by
    funext x y
    rw [h.1.2.2 y x,g.1.2.2 y x]
    congr 1
    apply sub_eq_zero.mp
    exact extL (fun v => H v x - G v x)
      (by intros; rw [h.1.1,g.1.1]; ring)
      (by intros; rw [h.1.2.1,g.1.2.1]; ring)
      (fun z => by simp [h.1.2.2 x z.val,g.1.2.2 x z.val,l]) y
  subst G
  refine ⟨rfl, ?_⟩
  funext x
  have t := e x 0
  rw [extL L (map_add L) (map_smul L) lr, Complex.exp_zero,mul_one] at t
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) t

abbrev W := Fin 2 → ℂ
def e : W := ![1,0]
def f : W := ![0,1]
def j (r s : ℝ) : W := ((r : ℂ)*I) • e + ((s : ℂ)*I) • f
def basis (t u s : ℝ) : Fin 4 → W := ![e,f,j 1 u,j t s]
def lat (t u s : ℝ) := AddSubgroup.closure (Set.range (basis t u s))

lemma full (t u s : ℝ) (ne : s - t*u ≠ 0) : IsFullLattice 4 (basis t u s) (lat t u s) := by
  have li : LinearIndependent ℝ (basis t u s) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    rw [Fin.sum_univ_four] at ha
    have x := congrFun ha 0
    have y := congrFun ha 1
    simp [basis,j,e,f,Complex.real_smul] at x y
    have x1 := congrArg Complex.re x
    have x2 := congrArg Complex.im x
    have y1 := congrArg Complex.re y
    have y2 := congrArg Complex.im y
    simp at x1 x2 y1 y2
    have v : a 3 = 0 := by
      apply mul_right_cancel₀ ne
      linear_combination y2 - u*x2
    fin_cases i <;> simp_all
  exact ⟨li, li.span_eq_top_of_card_eq_finrank' (by
    simp [W,Module.finrank_pi_fintype,Complex.finrank_real_complex]),rfl⟩

open Polynomial in
lemma poly {t : ℝ} (ht : Transcendental ℤ t) (a b c d : ℤ)
    (h : (a:ℝ) + b*t + c*t^2 + d*t^3 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
    have p : C a + C b * X + C c * X^2 + C d * X^3 = (0 : ℤ[X]) := by
      apply transcendental_iff_injective.mp ht
      simpa using h
    have q (i : ℕ) := congrArg (fun z => z.coeff i) p
    simp only [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,coeff_zero] at q
    exact ⟨by simpa using q 0, by simpa using q 1, by simpa using q 2, by simpa using q 3⟩

variable {K : W → W → ℂ} {t u s : ℝ}

lemma entries (h : IsRiemannForm (lat t u s) K) :
    ∃ a b c d : ℤ,
      (K e e).re + u*(K e f).re = a ∧ (K e f).re + u*(K f f).re = b ∧
      t*(K e e).re + s*(K e f).re = c ∧ t*(K e f).re + s*(K f f).re = d ∧
      t*a + s*b = c + u*d := by
  have M (i : Fin 4) : basis t u s i ∈ lat t u s := AddSubgroup.subset_closure ⟨i,rfl⟩
  have A (r v : ℝ) (x : W) : (K (j r v) x).im = r*(K e x).re + v*(K f x).re := by
    simp [j,h.1.1,h.1.2.1]
  obtain ⟨a,ha⟩ := h.2 (j 1 u) (M 2) e (M 0)
  obtain ⟨b,hb⟩ := h.2 (j 1 u) (M 2) f (M 1)
  obtain ⟨c,hc⟩ := h.2 (j t s) (M 3) e (M 0)
  obtain ⟨d,hd⟩ := h.2 (j t s) (M 3) f (M 1)
  simp only [A,one_mul,h.1.2.2 e f,conj_re] at ha hb hc hd
  refine ⟨a,b,c,d,ha,hb,hc,hd,?_⟩
  rw [← ha,← hb,← hc,← hd]
  ring

lemma vanish (h : IsHermitianForm K) (x : (K e e).re = 0)
    (y : (K e f).re = 0) (z : (K f f).re = 0) (w : (K e f).im = 0) :
    K = fun _ _ => 0 := by
  have dec (v : W) : v = v 0 • e + v 1 • f := by
    funext i
    fin_cases i <;> simp [e,f]
  have a : K e e = 0 := Complex.ext x (diag h e)
  have b : K e f = 0 := Complex.ext y w
  have c : K f f = 0 := Complex.ext z (diag h f)
  funext v r
  rw [dec v,dec r]
  simp [h.1,h.2.1,ar h,sr h,h.2.2 e f,a,b,c]

lemma first (ht : Transcendental ℤ t)
    (h : IsRiemannForm (lat t (t^2) (2*t^3)) K) : K = fun _ _ => 0 := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,r⟩ := entries h
  obtain ⟨_,aa,dd,bb⟩ := poly ht (-c) a (-d) (2*b) (by push_cast; linarith)
  have tn : t ≠ 0 := fun g => (by have := (poly ht 0 1 0 0 (by simp [g])).2.1; omega)
  have bz : b = 0 := by omega
  have dz : d = 0 := by omega
  simp only [aa,bz,dz,Int.cast_zero] at ha hb hd
  have z : (K f f).re = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 tn)
    linear_combination hd - t*hb
  have M (i : Fin 4) : basis t (t^2) (2*t^3) i ∈ lat t (t^2) (2*t^3) :=
    AddSubgroup.subset_closure ⟨i,rfl⟩
  obtain ⟨n,hn⟩ := h.2 e (M 0) f (M 1)
  obtain ⟨k,hk⟩ := h.2 (j 1 (t^2)) (M 2) (j t (2*t^3)) (M 3)
  simp [-Complex.ofReal_pow,j,h.1.1,h.1.2.1,ar h.1,sr h.1,h.1.2.2 e f,diag h.1,hn] at hk
  have nz := (poly ht (-k) 0 0 n (by push_cast; linarith)).2.2.2
  simp [z] at hb
  simp [hb] at ha
  exact vanish h.1 ha hb z (by simp [hn,nz])

lemma second (ht : Transcendental ℤ t)
    (h : IsRiemannForm (lat t t (t^2-1)) K) (p : IsPosSemidef K) :
    K = fun _ _ => 0 := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,r⟩ := entries h
  obtain ⟨_,ad,bz,_⟩ := poly ht (-b-c) (a-d) b 0 (by push_cast; linarith)
  have da : d = a := by omega
  rw [bz,Int.cast_zero] at hb
  rw [da] at hd
  have P := p (e + (t : ℂ) • f)
  simp only [h.1.1,h.1.2.1,ar h.1,sr h.1,h.1.2.2 e f] at P
  simp at P
  have w : (K f f).re = 0 := by
    have q := p f
    have v := congrArg (t * ·) hb
    linarith
  simp [w] at hb hd
  have x : (K e e).re = 0 := by rw [hb] at ha hd; linarith
  apply vanish h.1 x hb w
  have A := p (e + I • f)
  have B := p (e + (-I) • f)
  simp only [h.1.1,h.1.2.1,ar h.1,sr h.1,h.1.2.2 e f] at A B
  simp [x,w] at A B
  linarith

def D (x y : W) := I * (x 0 * conj (y 1) - x 1 * conj (y 0))

lemma DH : IsHermitianForm D := by
  refine ⟨?_,?_,?_⟩ <;> intros <;> simp [D] <;> ring

lemma integral {S : Set V} (h : IsHermitianForm H)
    (g : ∀ x ∈ S, ∀ y ∈ S, ∃ n : ℤ, (H x y).im = n) :
    IsRiemannForm (AddSubgroup.closure S) H := by
  have exti (y : V) (a : ∀ x ∈ S, ∃ n : ℤ, (H x y).im = n)
      (x : V) (hx : x ∈ AddSubgroup.closure S) : ∃ n : ℤ, (H x y).im = n := by
    induction hx using AddSubgroup.closure_induction with
    | mem x hx => exact a x hx
    | zero => exact ⟨0, by simp [zl h]⟩
    | add x z _ _ u v =>
      obtain ⟨n,hn⟩ := u
      obtain ⟨m,hm⟩ := v
      exact ⟨n+m, by simp [h.1,hn,hm]⟩
    | neg x _ u =>
      obtain ⟨n,hn⟩ := u
      exact ⟨-n, by rw [← neg_one_smul ℂ x,h.2.1]; simp [hn]⟩
  refine ⟨h,fun x hx y hy => exti y (fun z hz => ?_) x hx⟩
  obtain ⟨n,hn⟩ := exti z (fun w hw => g w hw z hz) y hy
  exact ⟨-n, by rw [h.2.2 y z]; simp [hn]⟩

lemma DR (t : ℝ) : IsRiemannForm (lat t t (t^2-1)) D := by
  apply integral DH
  rintro _ ⟨i,rfl⟩ _ ⟨k,rfl⟩
  fin_cases i <;> fin_cases k <;>
    simp [basis,D,j,e,f,-Complex.ofReal_pow] <;>
    first | exact ⟨0, by push_cast; ring1⟩ | exact ⟨1, by push_cast; ring1⟩ |
            exact ⟨-1, by push_cast; ring1⟩

end AH
open AH

theorem OMA.solution : type_of% @OMA.S_mo_316077.main := by
  let t := liouvilleNumber 2
  have ht : Transcendental ℤ t := transcendental_liouvilleNumber (m := 2) le_rfl
  refine ⟨?_,?_,?_,?_⟩
  · intro V _ _ Λ
    refine ⟨?_,?_,?_,?_,?_⟩
    · simp [IsRiemannForm,IsHermitianForm,IsSemicharacter]
      intros; exact ⟨0,by simp⟩
    · intro H G α β h a g d
      refine ⟨⟨⟨?_,?_,?_⟩,?_⟩,⟨?_,?_⟩,⟨⟨?_,?_,?_⟩,?_⟩,⟨?_,?_⟩⟩
      · intros; dsimp only; rw [h.1.1,g.1.1]; ring
      · intros; dsimp only; rw [h.1.2.1,g.1.2.1]; ring
      · intro x y; dsimp only; rw [h.1.2.2 x y,g.1.2.2 x y,map_add]
      · intro x hx y hy
        obtain ⟨n,hn⟩ := h.2 x hx y hy
        obtain ⟨m,hm⟩ := g.2 x hx y hy
        exact ⟨n+m, by simp [hn,hm]⟩
      · simp [norm_mul,a.1,d.1]
      · intro x y
        dsimp only
        rw [a.2,d.2,add_im,ofReal_add,mul_add,Complex.exp_add]
        ring
      · intros; dsimp only; rw [h.1.1]; ring
      · intros; dsimp only; rw [h.1.2.1]; ring
      · intro x y; dsimp only; rw [h.1.2.2 x y,map_neg]
      · intro x hx y hy
        obtain ⟨n,hn⟩ := h.2 x hx y hy
        exact ⟨-n, by simp [hn]⟩
      · simp [a.1]
      · intro x y
        simp [a.2,Complex.exp_neg,mul_neg]
        ring
    · intro H α h a
      refine ⟨fun x v => mul_ne_zero ?_ (Complex.exp_ne_zero _), coc h a⟩
      exact norm_ne_zero_iff.mp (by rw [a.1]; norm_num)
    · intro H G α β x v
      unfold OMA.S_mo_316077.canonicalFactor
      rw [mul_mul_mul_comm (α x) (Complex.exp _) (β x), ← Complex.exp_add]
      congr 2
      ring
    · intro _ _ m b f H G α β L
      exact AH.unique f L
  · intro V _ _ _ m b Λ f
    exact ⟨fun _ h => liftChar f h, fun α => by simp [IsSemicharacter]⟩
  · have tn : t ≠ 0 := fun g => (by have := (poly ht 0 1 0 0 (by simp [g])).2.1; omega)
    have F := full t (t^2) (2*t^3) (by convert pow_ne_zero 3 tn using 1; ring)
    refine ⟨_,_,F,fun _ => AH.first ht,fun x => Complex.exp (π * I * (x.val 0).re),⟨?_,?_⟩,?_⟩
    · intro x; simp [Complex.norm_exp]
    · intro x y; simp [mul_add,Complex.exp_add]
    · refine ⟨⟨e,AddSubgroup.subset_closure ⟨0,rfl⟩⟩,?_⟩
      simp [e,Complex.exp_pi_mul_I]
      norm_num
  · have F := full t t (t^2-1) (by ring_nf; norm_num)
    obtain ⟨α,hα⟩ := liftChar F (DR t)
    have ne : D ≠ fun _ _ => 0 := by
      intro h
      have q := congrFun (congrFun h e) f
      simp [D,e,f] at q
    refine ⟨_,_,F,fun _ => second ht,D,α,DR t,hα,ne,?_⟩
    rintro ⟨H,G,h,p,g,q,r⟩
    apply ne
    funext x y
    rw [r,second ht h p,second ht g q,sub_zero]
