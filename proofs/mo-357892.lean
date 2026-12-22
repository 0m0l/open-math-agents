import OMAStatements.S_mo_357892
open Polynomial OMA.S_mo_357892 WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
namespace OMA_Helpers

open Filter UniqueFactorizationMonoid
variable {S : Finset ℂ}
abbrev U (S : Finset ℂ) := {t : ℂ // t ∉ S}
def ev (p : ℂ[X]) (t : U S) := p.eval t.val
def Good (S : Finset ℂ) (p : ℂ[X]) := ∀ t : U S, ev p t ≠ 0
def Reg (f : U S → ℂ) := ∃ p q : ℂ[X], Good S q ∧ ∀ t, f t = ev p t / ev q t

lemma existsU (S : Finset ℂ) : Nonempty (U S) := by
  obtain ⟨x,h⟩ := Infinite.exists_notMem_finset S
  exact ⟨x,h⟩

lemma Good.nz {p} (h : Good S p) : p ≠ 0 := by
  intro e
  exact h (existsU S).some (by simp [e,ev])

lemma Good.mul {p q} (h : Good S p) (g : Good S q) : Good S (p*q) :=
  fun t => by simpa [ev] using mul_ne_zero (h t) (g t)

lemma Good.of_dvd {p q} (h : Good S p) (d : q ∣ p) : Good S q := by
  obtain ⟨a,rfl⟩ := d
  intro t ht
  apply h t
  simp [ev] at ht ⊢
  exact Or.inl ht

lemma Good.mem {p} (h : Good S p) {x} (hx : x ∈ p.roots) : x ∈ S :=
  by_contra fun hn => h ⟨x,hn⟩ (isRoot_of_mem_roots hx)

lemma Reg.poly (p : ℂ[X]) : Reg (ev (S:=S) p) :=
  ⟨p,1,fun t => by simp [ev],fun t => by simp [ev]⟩

variable {f g : U S → ℂ}
lemma Reg.const (a : ℂ) : Reg (S:=S) (fun _ => a) := by
  exact ⟨C a,1,fun t => by simp [ev],fun t => by simp [ev]⟩

lemma Reg.sub (h : Reg f) (k : Reg g) : Reg (fun t => f t - g t) := by
  obtain ⟨p,q,hq,h⟩ := h
  obtain ⟨a,b,hb,k⟩ := k
  refine ⟨p*b-a*q,q*b,hq.mul hb,fun t => ?_⟩
  dsimp only; rw [h,k,div_sub_div _ _ (hq t) (hb t)]
  simp [ev,mul_comm]

lemma Reg.mul (h : Reg f) (k : Reg g) : Reg (fun t => f t * g t) := by
  obtain ⟨p,q,hq,h⟩ := h
  obtain ⟨a,b,hb,k⟩ := k
  exact ⟨p*a,q*b,hq.mul hb,fun t => by dsimp only; rw [h,k,div_mul_div_comm]; simp [ev]⟩

lemma Reg.div (h : Reg f) (k : Reg g) (hg : ∀ t, g t ≠ 0) : Reg (fun t => f t / g t) := by
  obtain ⟨p,q,hq,h⟩ := h
  obtain ⟨a,b,hb,k⟩ := k
  have ha : Good S a := fun t e => hg t (by rw [k,e,zero_div])
  exact ⟨p*b,q*a,hq.mul ha,fun t => by dsimp only; rw [h,k,div_div_eq_mul_div]; simp only [ev,eval_mul]; ring⟩

variable {A B : ℂ[X]}
abbrev W (A B : ℂ[X]) (t : U S) := curve (ev A t) (ev B t)

lemma points (A B : ℂ[X]) (P : ∀ t : U S, (W A B t).Point)
    (hi : ∀ t, addOrderOf (P t) = 0)
    (f g : U S → ℂ) (hf : Reg f) (hg : Reg g)
    (he : ∀ t, ∃ h, P t = Point.some (f t) (g t) h) :
    ∃ x : ℕ → U S → ℂ, (∀ n, Reg (x n)) ∧ (∀ t, Function.Injective fun n => x n t) ∧
      ∀ n t, x n t ^ 3 + ev A t * x n t + ev B t ≠ 0 := by
  have inj (t) : Function.Injective (fun n : ℕ => n • P t) :=
    injective_nsmul_iff_not_isOfFinAddOrder.mpr (addOrderOf_eq_zero_iff.mp (hi t))
  have neg (n m : ℕ) (t) : (2^n : ℕ) • P t ≠ -((2^m : ℕ) • P t) := by
    intro e
    have hh := inj t (show (2^n+2^m : ℕ) • P t = (0:ℕ) • P t by
      rw [add_smul,e,neg_add_cancel]; simp)
    exact (by positivity : 0 < (2^n+2^m : ℕ)).ne' hh
  have yn (n : ℕ) (t : U S) (x y : ℂ) (h : (W A B t).Nonsingular x y)
      (e : (2^n : ℕ) • P t = Point.some x y h) : y ≠ -y := by
    intro ey
    apply neg n n t
    rw [e,Point.neg_some]
    have hy : (W A B t).negY x y = y := by simpa [negY,W,curve] using ey.symm
    exact (Point.some.injEq ..).mpr ⟨rfl,hy.symm⟩
  have H (n : ℕ) : ∃ x y : U S → ℂ, Reg x ∧ Reg y ∧
      ∀ t, ∃ h, (2^n : ℕ) • P t = Point.some (x t) (y t) h := by
    induction n with
    | zero => exact ⟨f,g,hf,hg,by simpa using he⟩
    | succ n ih =>
      obtain ⟨x,y,hx,hy,h⟩ := ih
      have ny (t) : y t - -y t ≠ 0 := by
        obtain ⟨a,e⟩ := h t
        exact sub_ne_zero.mpr (yn n t _ _ a e)
      have rn := (Reg.const (S:=S) 0).sub hy
      simp only [zero_sub] at rn
      have ra := (Reg.const (S:=S) 0).sub (Reg.poly A)
      simp only [zero_sub] at ra
      have rl := (((Reg.const 3).mul (hx.mul hx)).sub ra).div (hy.sub rn) ny
      have rx := ((rl.mul rl).sub hx).sub hx
      refine ⟨_,_,rx,((hx.sub rx).mul rl).sub hy, fun t => ?_⟩
      obtain ⟨a,e⟩ := h t
      have yy : y t ≠ (W A B t).negY (x t) (y t) := by
        simpa [negY,W,curve] using yn n t _ _ a e
      rw [pow_succ',mul_smul,two_smul,e,Point.add_some (fun hh => yy hh.2)]
      suffices ∀ {x₁ y₁ x₂ y₂ : ℂ} (ha : (W A B t).Nonsingular x₁ y₁),
          x₁ = x₂ → y₁ = y₂ → ∃ hb, Point.some x₁ y₁ ha = Point.some x₂ y₂ hb by
        apply this <;> rw [slope_of_Y_ne rfl yy] <;>
          simp [addX,addY,negY,W,curve] <;> ring
      rintro x₁ y₁ _ _ ha rfl rfl
      exact ⟨_,rfl⟩
  choose x y hx hy h using H
  refine ⟨x,hx,?_,?_⟩
  · intro t n m e
    obtain ⟨a,ha⟩ := h n t
    obtain ⟨b,hb⟩ := h m t
    have r := (Point.X_eq_iff (h₁:=a) (h₂:=b)).mp e
    rw [← ha,← hb] at r
    exact (pow_right_strictMono₀ (by decide : (1:ℕ) < 2)).injective
      (inj t (r.resolve_right (neg n m t)))
  · intro n t
    obtain ⟨a,ha⟩ := h n t
    have e := (equation_iff _ _).mp a.1
    simp [W,curve] at e
    rw [← e]
    exact pow_ne_zero _ (fun h0 => yn n t _ _ a ha (by rw [h0,neg_zero]))



lemma degRad {p : ℂ[X]} (hp : Good S p) : (radical p).natDegree ≤ S.card := by
  have hr : Good S (radical p) := hp.of_dvd radical_dvd_self
  rw [(IsAlgClosed.splits _).natDegree_eq_card_roots,
    ← Multiset.toFinset_card_of_nodup (nodup_roots
      (PerfectField.separable_iff_squarefree.mpr squarefree_radical))]
  exact Finset.card_le_card fun x hx => hr.mem (Multiset.mem_toFinset.mp hx)

lemma bounded (hf : Reg f) (hn : ∀ t, f t ≠ 0) (ho : ∀ t, f t ≠ 1) :
    ∃ a b : ℂ[X], Good S a ∧ Good S b ∧ a.natDegree ≤ S.card ∧ b.natDegree ≤ S.card ∧
      ∀ t, f t = ev a t / ev b t := by
  obtain ⟨p,q,hq,h⟩ := hf
  let d := GCDMonoid.gcd p q
  let a := p / d
  let b := q / d
  have pa : d * a = p := EuclideanDomain.mul_div_cancel' (gcd_ne_zero_of_right hq.nz) (GCDMonoid.gcd_dvd_left p q)
  have qb : d * b = q := EuclideanDomain.mul_div_cancel' (gcd_ne_zero_of_right hq.nz) (GCDMonoid.gcd_dvd_right p q)
  have hd : Good S d := hq.of_dvd (GCDMonoid.gcd_dvd_right p q)
  have hb : Good S b := hq.of_dvd ⟨d,by rw [mul_comm,qb]⟩
  have H (t) : f t = ev a t / ev b t := by
    rw [h,← pa,← qb]
    simp only [ev,eval_mul]
    exact mul_div_mul_left _ _ (hd t)
  have ha : Good S a := fun t e => hn t (by rw [H,e,zero_div])
  have hc : Good S (b-a) := by
    intro t ht
    apply ho t
    rw [H,div_eq_one_iff_eq (hb t)]
    exact (sub_eq_zero.mp (by simpa [ev] using ht : ev b t - ev a t = 0)).symm
  have hb' : Good S (-b) := fun t => by simpa [ev] using hb t
  have co : IsCoprime a b := isCoprime_div_gcd_div_gcd hq.nz
  refine ⟨a,b,ha,hb,?_,?_,H⟩ <;>
    have hdeg := degRad ((ha.mul hb').mul hc) <;>
    rcases Polynomial.abc ha.nz hb'.nz hc.nz co.neg_right (by ring) with h1|h1
  · exact (Nat.le_succ _).trans (h1.1.trans hdeg)
  · rw [derivative_eq_zero.mp h1.1]; exact Nat.zero_le _
  · rw [← natDegree_neg b]
    exact (Nat.le_succ _).trans (h1.2.1.trans hdeg)
  · rw [← natDegree_neg b,derivative_eq_zero.mp h1.2.1]; exact Nat.zero_le _

lemma selectRoots (p : ℕ → ℂ[X]) (hp : ∀ i, Good S (p i)) (D : ℕ)
    (hd : ∀ i, (p i).natDegree ≤ D) :
    ∃ k : ℕ ↪ ℕ, ∀ i j, (p (k i)).roots = (p (k j)).roots := by
  let F : ℕ → (↥S → Fin (D+1)) := fun i x =>
    ⟨(p i).roots.count x.val, Nat.lt_succ_of_le ((Multiset.count_le_card _ _).trans
      ((card_roots' _).trans (hd i)))⟩
  obtain ⟨y,h⟩ := Finite.exists_infinite_fiber F
  let k := Infinite.natEmbedding (F ⁻¹' {y})
  refine ⟨k.trans (Function.Embedding.subtype _),fun i j => ?_⟩
  change (p (k i).val).roots = (p (k j).val).roots
  ext x
  by_cases hx : x ∈ S
  · have eq : F (k i).val = F (k j).val :=
      Eq.trans (show F (k i).val = y from (k i).property) (show F (k j).val = y from (k j).property).symm
    exact congrArg Fin.val (congrFun eq ⟨x,hx⟩)
  · rw [Multiset.count_eq_zero.mpr (mt (hp _).mem hx),Multiset.count_eq_zero.mpr (mt (hp _).mem hx)]

lemma same {p q : ℂ[X]} (h : p.roots = q.roots) (s t : U S) :
    ev p t * ev q s = ev p s * ev q t := by
  simp only [ev, (IsAlgClosed.splits p).eval_eq_prod_roots,
    (IsAlgClosed.splits q).eval_eq_prod_roots,h]
  ring


lemma affineFamily (x : ℕ → U S → ℂ) (hx : ∀ n, Reg (x n))
    (inj : ∀ t, Function.Injective fun n => x n t)
    (hn : ∀ n t, x n t ^ 3 + ev A t * x n t + ev B t ≠ 0) :
    ∃ a b : U S → ℂ, Reg a ∧ Reg b ∧ (∀ t, b t ≠ 0) ∧
      ∃ c : ℕ → ℂ, Function.Injective c ∧
        ∀ n t, (a t + c n * b t)^3 + ev A t * (a t + c n * b t) + ev B t ≠ 0 := by
  let r (n : ℕ) (t : U S) := (x (n+2) t - x 0 t) / (x 1 t - x 0 t)
  have dn (t) : x 1 t - x 0 t ≠ 0 := sub_ne_zero.mpr ((inj t).ne (by decide : 1 ≠ (0:ℕ)))
  have hr (n) : Reg (r n) := ((hx _).sub (hx 0)).div ((hx 1).sub (hx 0)) dn
  have rn (n t) : r n t ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr ((inj t).ne (by omega : n+2 ≠ 0))) (dn t)
  have ro (n t) : r n t ≠ 1 := by
    intro e
    have := (inj t) (sub_left_inj.mp ((div_eq_one_iff_eq (dn t)).mp e))
    omega
  choose p q hp hq dp dq he using fun n => bounded (hr n) (rn n) (ro n)
  obtain ⟨k,hk⟩ := selectRoots p hp S.card dp
  obtain ⟨l,hl⟩ := selectRoots (fun i => q (k i)) (fun i => hq _) S.card (fun i => dq _)
  let j (n : ℕ) := k (l n)
  let s := (existsU S).some
  let c (n : ℕ) := r (j n) s / r (j 0) s
  have rel (n t) : r (j n) t = c n * r (j 0) t := by
    unfold c
    rw [ div_mul_eq_mul_div, eq_div_iff (rn _ _)]
    simp only [he, div_mul_div_comm]
    unfold j
    rw [same (hk (l n) (l 0)) s t,same (hl n 0) s t]
  have eq (n t) : x (j n + 2) t = x 0 t + c n * (x (j 0 + 2) t - x 0 t) := by
    have e := rel n t
    unfold r at e
    rw [← mul_div_assoc,div_left_inj' (dn t)] at e
    exact by linear_combination e
  refine ⟨x 0,_,hx 0,(hx (j 0 + 2)).sub (hx 0),fun t =>
    sub_ne_zero.mpr ((inj t).ne (by omega : j 0 + 2 ≠ 0)),c,?_,?_⟩
  · intro n m h
    have e : x (j n + 2) s = x (j m + 2) s := by rw [eq,eq m,h]
    exact l.injective (k.injective (Nat.add_right_cancel (inj s e)))
  · intro n t
    rw [← eq]
    exact hn _ _


def cub (a b d z : ℂ) : ℂ := (a+z)^3+b*(a+z)+d

lemma compareCub (a b d e f g r s : ℂ) (hr : r ≠ 0)
    (c : ℕ → ℂ) (hc : Function.Injective c)
    (h : ∀ i, r * cub a b d (c i) = s * cub e f g (c i)) :
    b = f ∧ d = g := by
  let P (x y z w : ℂ) : Cubic ℂ :=
    ⟨w, w*(3*x), w*(3*x^2+y), w*(x^3+y*x+z)⟩
  have H : P a b d r = P e f g s := by
    apply (Cubic.toPoly_injective _ _).mp
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective hc).mono ?_
    rintro _ ⟨i,rfl⟩
    change eval (c i) _ = eval (c i) _
    simp only [P,Cubic.toPoly,eval_add,eval_mul,eval_pow,eval_C,eval_X]
    have hi := h i
    unfold cub at hi
    linear_combination hi
  simp only [P,Cubic.mk.injEq] at H
  obtain ⟨rfl,h1,h2,h3⟩ := H
  have ha : a = e := mul_left_cancel₀ (by norm_num : (3:ℂ) ≠ 0) (mul_left_cancel₀ hr h1)
  subst e
  have hb : b = f := add_left_cancel (mul_left_cancel₀ hr h2)
  subst f
  exact ⟨rfl,add_left_cancel (mul_left_cancel₀ hr h3)⟩

lemma rigidity (a b : U S → ℂ) (ha : Reg a) (hb : Reg b) (nb : ∀ t, b t ≠ 0)
    (c : ℕ → ℂ) (hc : Function.Injective c)
    (hn : ∀ n t, (a t + c n * b t)^3 + ev A t * (a t + c n * b t) + ev B t ≠ 0)
    (t s : U S) :
    ev A t / b t ^ 2 = ev A s / b s ^ 2 ∧ ev B t / b t ^ 3 = ev B s / b s ^ 3 := by
  obtain ⟨p,q,hq,hp⟩ := ha
  obtain ⟨r,w,hw,hr⟩ := hb
  let D := q*w
  let Y (n : ℕ) := p*w + C (c n)*(r*q)
  let F (n : ℕ) := Y n ^ 3 + (A*D^2)*Y n + B*D^3
  have hd : Good S D := hq.mul hw
  have hy (n) (u : U S) : ev (Y n) u = ev D u * (a u + c n * b u) := by
    rw [hp,hr]
    have h1 := hq u
    have h2 := hw u
    simp only [ev,Y,D,eval_add,eval_mul,eval_C] at *
    field_simp
  have hf (n) (u : U S) : ev (F n) u = ev D u ^ 3 *
      ((a u + c n * b u)^3 + ev A u * (a u + c n * b u) + ev B u) := by
    have h := hy n u
    simp only [ev,F,eval_add,eval_mul,eval_pow] at h ⊢
    rw [h]
    ring
  have good (n) : Good S (F n) := fun u => by
    rw [hf]
    exact mul_ne_zero (pow_ne_zero _ (hd u)) (hn n u)
  have dy (n) : (Y n).natDegree ≤ max (p*w).natDegree (r*q).natDegree :=
    natDegree_add_le_of_le le_rfl (natDegree_C_mul_le _ _)
  have df := fun n => natDegree_add_le_of_le (natDegree_add_le_of_le
    (natDegree_pow_le_of_le 3 (dy n))
    (natDegree_mul_le_of_le (le_refl (A*D^2).natDegree) (dy n)))
    (le_refl (B*D^3).natDegree)
  obtain ⟨k,hk⟩ := selectRoots F good _ df
  have eq (n) (u : U S) : ev (F n) u = (ev D u * b u)^3 *
      cub (a u / b u) (ev A u / b u^2) (ev B u / b u^3) (c n) := by
    rw [hf]
    unfold cub
    have := nb u
    field_simp
  apply compareCub (a t / b t) _ _ (a s / b s) _ _
    (ev (F (k 0)) s * (ev D t * b t)^3) (ev (F (k 0)) t * (ev D s * b s)^3)
    (mul_ne_zero (good _ _) (pow_ne_zero _ (mul_ne_zero (hd t) (nb t))))
    (c ∘ k) (hc.comp k.injective)
  intro n
  simp only [Function.comp_apply,mul_assoc,← eq]
  exact (same (hk 0 n) t s)


def disc {R : Type} [CommRing R] (a b : R) : R := -16 * (4*a^3 + 27*b^2)
def topJ {R : Type} [CommRing R] (a : R) : R := (-48*a)^3

lemma delta {K : Type} [Field K] (a b : K) : (curve a b).Δ = disc a b := by
  simp [curve,Δ,b₂,b₄,b₆,b₈,disc]
  ring

lemma jform {K : Type} [Field K] (a b : K) [(curve a b).IsElliptic] :
    (curve a b).j * disc a b = topJ a := by
  have E := (curve a b).coe_Δ'
  rw [← delta,WeierstrassCurve.j,← E,mul_right_comm,← Units.val_mul,inv_mul_cancel,
    Units.val_one,one_mul]
  simp [curve,c₄,b₂,b₄,topJ]
  ring

lemma nd {K : Type} [Field K] (a b : K) [(curve a b).IsElliptic] : disc a b ≠ 0 := by
  rw [← delta,← (curve a b).coe_Δ']
  exact Units.ne_zero _

lemma eqU {p q : ℂ[X]} (he : ∀ t : U S, ev p t = ev q t) : p = q := by
  apply Polynomial.eq_of_infinite_eval_eq
  exact S.finite_toSet.infinite_compl.mono (fun x hx => he ⟨x,hx⟩)

lemma jconstant [(curve (generic A) (generic B)).IsElliptic]
    (hd : Good S (disc A B))
    (b : U S → ℂ) (nb : ∀ t, b t ≠ 0)
    (he : ∀ t s, ev A t / b t ^ 2 = ev A s / b s ^ 2 ∧
      ev B t / b t ^ 3 = ev B s / b s ^ 3) :
    ∃ c : ℂ, (curve (generic A) (generic B)).j = algebraMap ℂ (RatFunc ℂ) c := by
  let s := (existsU S).some
  let c := topJ (ev A s) / disc (ev A s) (ev B s)
  have ds : disc (ev A s) (ev B s) ≠ 0 := by simpa [ev,disc] using hd s
  have H : topJ A = C c * disc A B := by
    apply eqU (S:=S)
    intro t
    obtain ⟨ea,eb⟩ := he t s
    have ea' : ev A t = ev A s * (b t / b s)^2 := by
      rw [div_pow,← mul_div_assoc,eq_div_iff (pow_ne_zero _ (nb s))]
      exact (div_eq_div_iff (pow_ne_zero _ (nb t)) (pow_ne_zero _ (nb s))).mp ea
    have eb' : ev B t = ev B s * (b t / b s)^3 := by
      rw [div_pow,← mul_div_assoc,eq_div_iff (pow_ne_zero _ (nb s))]
      exact (div_eq_div_iff (pow_ne_zero _ (nb t)) (pow_ne_zero _ (nb s))).mp eb
    have h : topJ (ev A t) = c * disc (ev A t) (ev B t) := by
      unfold c
      rw [div_mul_eq_mul_div,eq_div_iff ds,ea',eb']
      unfold topJ disc
      ring
    simpa [ev,topJ,disc] using h
  refine ⟨c,mul_right_cancel₀ (nd (generic A) (generic B)) ?_⟩
  rw [jform]
  have h := congrArg (algebraMap ℂ[X] (RatFunc ℂ)) H
  simpa [generic,topJ,disc,map_ofNat,RatFunc.algebraMap_C,RatFunc.algebraMap_eq_C] using h


variable {u v w : ℂ[X]}

lemma eqSection (hw : w ≠ 0)
    (h : (curve (generic A) (generic B)).Nonsingular
      (generic u / generic w ^ 2) (generic v / generic w ^ 3)) :
    v^2 = u^3 + A*u*w^4 + B*w^6 := by
  have hw' : generic w ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mpr hw
  have e := (equation_iff _ _).mp h.1
  simp [curve] at e
  field_simp at e
  apply RatFunc.algebraMap_injective ℂ
  simp only [map_add,map_pow,map_mul]
  unfold generic at e
  linear_combination e

lemma spec (hw : Good S w) (hd : Good S (disc A B))
    (he : v^2 = u^3 + A*u*w^4 + B*w^6) (t : U S) :
    (W A B t).Nonsingular (ev u t / ev w t ^ 2) (ev v t / ev w t ^ 3) := by
  have hD : (W A B t).Δ ≠ 0 := by
    rw [W,delta]
    simpa [ev,disc] using hd t
  apply ((W A B t).equation_iff_nonsingular_of_Δ_ne_zero hD).mp
  rw [equation_iff]
  have e := congrArg (eval t.val) he
  have hn := hw t
  simp [ev,W,curve] at e hn ⊢
  field_simp
  linear_combination e

lemma dnonzero [(curve (generic A) (generic B)).IsElliptic] : disc A B ≠ 0 := by
  intro h
  apply nd (generic A) (generic B)
  have he := congrArg (algebraMap ℂ[X] (RatFunc ℂ)) h
  simpa [generic,disc,map_ofNat] using he


end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_357892.main := by
  intro d m A B u v w S _ _ _ _ _ _ _ hw _
  dsimp only
  intro inst hj h _
  let T := S.preimage some (fun _ _ _ _ he => Option.some.inj he) ∪
    w.roots.toFinset ∪ (disc A B).roots.toFinset
  have hS (t : U T) : some t.val ∉ S := fun hs => t.property
    (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_preimage.mpr hs)))))
  have gw : Good T w := fun t e => t.property (Finset.mem_union.mpr
    (Or.inl (Finset.mem_union.mpr (Or.inr (Multiset.mem_toFinset.mpr ((mem_roots hw).mpr e))))))
  have gd : Good T (disc A B) := fun t e => t.property (Finset.mem_union.mpr
    (Or.inr (Multiset.mem_toFinset.mpr ((mem_roots dnonzero).mpr e))))
  have ht := spec gw gd (eqSection hw h)
  let P (t : U T) := Point.some _ _ (ht t)
  by_contra hn
  have hi (t : U T) : addOrderOf (P t) = 0 := by
    by_contra hnt
    refine hn ⟨some t.val,hS t,?_,Or.inr ⟨ht t,hnt⟩⟩
    change (W A B t).Δ ≠ 0
    rw [W,delta]
    simpa [ev,disc] using gd t
  have rp (n : ℕ) : Reg (fun t : U T => ev w t ^ n) := by
    simpa [ev] using (show Reg (fun t : U T => ev (w^n) t) from Reg.poly _)
  obtain ⟨x,hx,hinj,hne⟩ := points A B P hi _ _
    ((Reg.poly u).div (rp 2) (fun t => pow_ne_zero _ (gw t)))
    ((Reg.poly v).div (rp 3) (fun t => pow_ne_zero _ (gw t)))
    (fun t => ⟨ht t,rfl⟩)
  obtain ⟨a,b,ha,hb,nb,c,hc,hval⟩ := affineFamily x hx hinj hne
  obtain ⟨j,hj'⟩ := jconstant gd b nb (rigidity a b ha hb nb c hc hval)
  exact hj j hj'
