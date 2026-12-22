import OMAStatements.S_mo_121887
import Mathlib

/-!
# The spectrum criterion in every ZF model of the prime ideal theorem
Source: https://mathoverflow.net/questions/121887
Credit: @Cameron-Lyons

The relative consistency input is Halpern and Lévy, "The Boolean prime
ideal theorem does not imply the axiom of choice", Proc. Sympos. Pure
Math. 13, part 1 (1971), 83–134. The proof below is a model-by-model
transfer, using PIT in its equivalent disjoint-ideal form. In particular
we never choose a maximal ideal by Zorn's lemma. Classical logic in the
metatheory gives no choice function *inside* the model.
-/

namespace OMA.S_mo_121887

noncomputable section

/-! ## First-order codes for the sets used in the argument -/

section

variable {M R : Type} {e : M → M → Prop} {p : M → M → M} {j : R → M}

lemma code_singleton (hz : ZF e p) (x : R) (hj : Function.Injective j) :
    internal e j (fun y => y = x) := by
  refine ⟨p (j x) (j x),fun y => ?_⟩
  rw [hz.2.2.2.1]
  exact ⟨fun h => h.elim (fun h' => hj h') (fun h' => hj h'),
    fun h => Or.inl (congrArg j h)⟩

lemma pair_term {A : Type} {s t : A → M} (hs : Term p s) (ht : Term p t) :
    Term p (fun a => opair p (s a) (t a)) :=
  .pair (.pair hs hs) (.pair hs ht)

lemma product_formula (p : M → M → M) (e : M → M → Prop) (c a b g : M) :
    Formula e p (fun u : M × Unit =>
      ∃ x y, e x c ∧ e y c ∧ ¬e x a ∧ ¬e y b ∧
        e (opair p (opair p x y) u.1) g) :=
  .ex (f := fun v : M × M × Unit =>
    ∃ y, e v.1 c ∧ e y c ∧ ¬e v.1 a ∧ ¬e y b ∧
      e (opair p (opair p v.1 y) v.2.1) g)
   (.ex (f := fun w : M × M × M × Unit =>
      e w.2.1 c ∧ e w.1 c ∧ ¬e w.2.1 a ∧ ¬e w.1 b ∧
        e (opair p (opair p w.2.1 w.1) w.2.2.1) g)
    (.and (.mem (.pop .top) (.const c))
    (.and (.mem .top (.const c))
    (.and (.neg (.mem (.pop .top) (.const a)))
    (.and (.neg (.mem .top (.const b)))
      (.mem (pair_term (pair_term (.pop .top) .top) (.pop (.pop .top))) (.const g)))))))

end

/-! ## Products of complements are internal multiplicative sets -/

section

variable {M R : Type} {e : M → M → Prop} {p : M → M → M} {j : R → M} [CommRing R]

def multSet (P Q : R → Prop) (x : R) : Prop :=
  ∃ a b, ¬P a ∧ ¬Q b ∧ a * b = x

lemma mult_internal (hz : ZF e p) (hc : ringCode e p j) {P Q : R → Prop}
    (hp : internal e j P) (hq : internal e j Q) :
    internal e j (multSet P Q) := by
  obtain ⟨_,⟨c,hc⟩,_,g,hg⟩ := hc
  obtain ⟨a,ha⟩ := hp
  obtain ⟨b,hb⟩ := hq
  obtain ⟨s,hs⟩ := hz.1 _ (product_formula p e c a b g) c
  refine ⟨s,fun x => ?_⟩
  rw [hs]
  constructor
  · rintro ⟨_,z,w,hz,hw,hza,hwb,hprod⟩
    obtain ⟨u,rfl⟩ := (hc z).mp hz
    obtain ⟨v,rfl⟩ := (hc w).mp hw
    exact ⟨u,v,fun h => hza ((ha _).mpr h),fun h => hwb ((hb _).mpr h),
      (hg _ _ _).mp hprod⟩
  · rintro ⟨u,v,hp,hq,hprod⟩
    have h (y : R) : e (j y) c := (hc _).mpr ⟨y,rfl⟩
    exact ⟨h x,j u,j v,h u,h v,fun h' => hp ((ha _).mp h'),
      fun h' => hq ((hb _).mp h'), (hg _ _ _).mpr hprod⟩

lemma mult_closed {P Q : R → Prop} (hp : point e j P) (hq : point e j Q)
    (x y : R) (hx : multSet P Q x) (hy : multSet P Q y) : multSet P Q (x*y) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hx
  obtain ⟨c,d,hc,hd,rfl⟩ := hy
  exact ⟨a*c,b*d,fun h => (hp.2.2.2 a c h).elim ha hc,
    fun h => (hq.2.2.2 b d h).elim hb hd,mul_mul_mul_comm a c b d⟩

end

/-! ## Separating basic opens and excluding proper extensions -/

section

variable {M R : Type} {e : M → M → Prop} {p : M → M → M} {j : R → M} [CommRing R] [Nontrivial R]

omit [Nontrivial R] in
lemma zero_ideal : idealSet (fun y : R => y = 0) := by
  exact ⟨rfl, fun _ _ h h' => by rw [h,h',add_zero],
    fun _ _ h => by rw [h,mul_zero]⟩

lemma to_hausdorff (hz : ZF e p) (pit : PIT e p) (hc : ringCode e p j)
    (hd : zeroDim e j) : hausdorff e j := by
  intro P Q hp hq hne
  have hzero : multSet P Q 0 := by
    by_contra h
    have one : multSet P Q 1 := ⟨1,1,hp.2.2.1,hq.2.2.1,one_mul _⟩
    have disj : ∀ x : R, x = 0 → ¬multSet P Q x := by
      rintro _ rfl
      exact h
    obtain ⟨T,ht,_,hs⟩ := pit R j hc _ _ (code_singleton hz 0 hc.1)
      zero_ideal (mult_internal hz hc hp.1 hq.1) one (mult_closed hp hq) disj
    have tp : ∀ x, T x → P x := by
      intro x hx
      by_contra hh
      exact hs x hx ⟨x,1,hh,hq.2.2.1,mul_one x⟩
    have tq : ∀ x, T x → Q x := by
      intro x hx
      by_contra hh
      exact hs x hx ⟨1,x,hp.2.2.1,hh,one_mul x⟩
    have pt := hd T ht P hp.1 hp.2.1 hp.2.2.1 tp
    have qt := hd T ht Q hq.1 hq.2.1 hq.2.2.1 tq
    exact hne (fun x => ⟨fun hx => tq x (pt x hx),fun hx => tp x (qt x hx)⟩)
  obtain ⟨a,b,ha,hb,hab⟩ := hzero
  exact ⟨a,b,ha,hb,fun T ht => ht.2.2.2 a b (hab.symm ▸ ht.2.1.1)⟩

lemma to_zeroDim (hz : ZF e p) (pit : PIT e p) (hc : ringCode e p j)
    (hh : hausdorff e j) : zeroDim e j := by
  intro P hp I hi hI hproper hpi x hx
  obtain ⟨Q,hq,hiq,_⟩ := pit R j hc I _ hi hI (code_singleton hz 1 hc.1)
    rfl (by rintro _ _ rfl rfl; exact one_mul _) (by rintro _ h rfl; exact hproper h)
  by_contra hn
  have hne : ¬∀ y, P y ↔ Q y := fun h => hn ((h x).mpr (hiq x hx))
  obtain ⟨a,b,ha,hb,hd⟩ := hh P Q hp hq hne
  exact (hd P hp).elim ha (fun h => hb (hiq _ (hpi _ h)))

end

end

end OMA.S_mo_121887

open OMA.S_mo_121887

theorem OMA.solution : type_of% @OMA.S_mo_121887.main := by
  have transfer : ∀ (U : Type) (E : U → U → Prop) (pair : U → U → U),
      ZF E pair → PIT E pair → spectrumCriterion E pair := by
    intro U E pair hz pit A _ _ j hc
    exact ⟨to_hausdorff hz pit hc,to_zeroDim hz pit hc⟩
  refine ⟨transfer,?_⟩
  rintro ⟨U,E,pair,hz,pit,hfail⟩
  exact ⟨U,E,pair,hz,transfer U E pair hz pit,hfail⟩
