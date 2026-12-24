import OMAStatements.S_mo_125329
import Mathlib
-- Credit: @pankajarm

namespace OMA.X125329

open OMA.S_mo_125329

section Spec

variable {p : ℕ} {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (hφ : IsFIsomorphism p φ)

include hφ in
lemma memP_of_eq (P : Ideal R) (hP : P.IsPrime) {a b : R} (hab : φ a = φ b) (hb : b ∈ P) :
    a ∈ P := by
  obtain ⟨m, hm⟩ := hφ.1 (a - b) (by rw [map_sub, hab, sub_self])
  have h1 : a - b ∈ P := hP.mem_of_pow_mem _ (by rw [hm]; exact P.zero_mem)
  have := P.add_mem h1 hb
  simpa using this

/-- The prime ideal lying over `P`. -/
def overIdeal [hpF : Fact p.Prime] [CharP S p] (P : Ideal R) (hP : P.IsPrime) : Ideal S where
  carrier := {y | ∃ n : ℕ, ∃ x ∈ P, φ x = y ^ (p ^ n)}
  zero_mem' := ⟨0, 0, P.zero_mem, by simp⟩
  add_mem' := by
    rintro y1 y2 ⟨n1, x1, hx1, h1⟩ ⟨n2, x2, hx2, h2⟩
    refine ⟨n1 + n2, x1 ^ (p ^ n2) + x2 ^ (p ^ n1),
      P.add_mem (P.pow_mem_of_mem hx1 _ (pow_pos hpF.out.pos _))
        (P.pow_mem_of_mem hx2 _ (pow_pos hpF.out.pos _)), ?_⟩
    rw [add_pow_char_pow, map_add, map_pow, map_pow, h1, h2, ← pow_mul, ← pow_mul, pow_add p]
    ring
  smul_mem' := by
    rintro c y ⟨n, x, hx, h⟩
    obtain ⟨m, a, ha⟩ := hφ.2 c
    refine ⟨n + m, a ^ (p ^ n) * x ^ (p ^ m), P.mul_mem_left _
      (P.pow_mem_of_mem hx _ (pow_pos hpF.out.pos _)), ?_⟩
    simp only [smul_eq_mul]
    rw [map_mul, map_pow, map_pow, ha, h, mul_pow, ← pow_mul, ← pow_mul, pow_add p]
    ring

include hφ in
lemma overIdeal_isPrime [hpF : Fact p.Prime] [CharP R p] [CharP S p] (P : Ideal R) (hP : P.IsPrime) : (overIdeal φ hφ P hP).IsPrime := by
  constructor
  · intro htop
    have h1 : (1 : S) ∈ overIdeal φ hφ P hP := by rw [htop]; trivial
    obtain ⟨n, x, hx, h⟩ := h1
    have : (1 : R) ∈ P := memP_of_eq φ hφ P hP (b := x) (by rw [h, one_pow, map_one]) hx
    exact hP.ne_top ((Ideal.eq_top_iff_one P).2 this)
  · rintro y1 y2 ⟨n, x, hx, h⟩
    obtain ⟨m1, a1, ha1⟩ := hφ.2 y1
    obtain ⟨m2, a2, ha2⟩ := hφ.2 y2
    have key : a1 ^ (p ^ (m2 + n)) * a2 ^ (p ^ (m1 + n)) ∈ P := by
      refine memP_of_eq φ hφ P hP (b := x ^ (p ^ (m1 + m2)))
        ?_ (P.pow_mem_of_mem hx _ (pow_pos hpF.out.pos _))
      rw [map_mul, map_pow, map_pow, map_pow, ha1, ha2, h, ← pow_mul, ← pow_mul, ← pow_mul,
        mul_pow]
      simp only [pow_add p]; ring
    rcases hP.mem_or_mem key with h1 | h1
    · left; exact ⟨m1, a1, hP.mem_of_pow_mem _ h1, ha1⟩
    · right; exact ⟨m2, a2, hP.mem_of_pow_mem _ h1, ha2⟩

include hφ in
lemma comap_overIdeal [hpF : Fact p.Prime] [CharP S p] (P : Ideal R) (hP : P.IsPrime) :
    Ideal.comap φ (overIdeal φ hφ P hP) = P := by
  ext x
  constructor
  · rintro ⟨n, x', hx', h⟩
    have : x ^ (p ^ n) ∈ P := memP_of_eq φ hφ P hP (b := x') (by rw [map_pow, h]) hx'
    exact hP.mem_of_pow_mem _ this
  · intro hx
    exact ⟨0, x, hx, by simp⟩

include hφ in
lemma spec_part [hpF : Fact p.Prime] [CharP R p] [CharP S p] (P : Ideal R) (hP : P.IsPrime) :
    ∃! Q : Ideal S, Q.IsPrime ∧ Ideal.comap φ Q = P := by
  refine ⟨overIdeal φ hφ P hP, ⟨overIdeal_isPrime φ hφ P hP, comap_overIdeal φ hφ P hP⟩, ?_⟩
  rintro Q' ⟨hQ', hc⟩
  ext y
  constructor
  · intro hy
    obtain ⟨m, a, ha⟩ := hφ.2 y
    have : a ∈ Ideal.comap φ Q' := by
      rw [Ideal.mem_comap, ha]; exact Q'.pow_mem_of_mem hy _ (pow_pos hpF.out.pos _)
    rw [hc] at this
    exact ⟨m, a, this, ha⟩
  · rintro ⟨n, x, hx, h⟩
    rw [← hc, Ideal.mem_comap, h] at hx
    exact hQ'.mem_of_pow_mem _ hx

include hφ in
lemma order_part [hpF : Fact p.Prime] (Q₁ Q₂ : Ideal S) (h1 : Q₁.IsPrime) (h2 : Q₂.IsPrime) :
    Ideal.comap φ Q₁ ≤ Ideal.comap φ Q₂ ↔ Q₁ ≤ Q₂ := by
  constructor
  · intro h y hy
    obtain ⟨m, a, ha⟩ := hφ.2 y
    have : a ∈ Ideal.comap φ Q₁ := by
      rw [Ideal.mem_comap, ha]; exact Q₁.pow_mem_of_mem hy _ (pow_pos hpF.out.pos _)
    have h' := h this
    rw [Ideal.mem_comap, ha] at h'
    exact h2.mem_of_pow_mem _ h'
  · intro h; exact Ideal.comap_mono h

end Spec

lemma part1 : ∀ (p : ℕ) (_ : p.Prime) (R S : Type) [CommRing R] [CommRing S]
      [CharP R p] [CharP S p] (φ : R →+* S),
      IsFIsomorphism p φ →
      (∀ P : Ideal R, P.IsPrime →
        ∃! Q : Ideal S, Q.IsPrime ∧ Ideal.comap φ Q = P) ∧
      (∀ Q₁ Q₂ : Ideal S, Q₁.IsPrime → Q₂.IsPrime →
        (Ideal.comap φ Q₁ ≤ Ideal.comap φ Q₂ ↔ Q₁ ≤ Q₂)) := by
  intro p hp R S _ _ _ _ φ hφ
  haveI : Fact p.Prime := ⟨hp⟩
  exact ⟨fun P hP => spec_part φ hφ P hP, fun Q₁ Q₂ h1 h2 => order_part φ hφ Q₁ Q₂ h1 h2⟩

lemma part2 : ∀ (p : ℕ) (R S T : Type) [CommRing R] [CommRing S] [CommRing T]
      (φ : R →+* S) (ψ : S →+* T),
      IsFIsomorphism p φ → IsFIsomorphism p ψ → IsFIsomorphism p (ψ.comp φ) := by
  intro p R S T _ _ _ φ ψ hφ hψ
  constructor
  · intro x hx
    obtain ⟨n, hn⟩ := hψ.1 (φ x) hx
    rw [← map_pow] at hn
    obtain ⟨m, hm⟩ := hφ.1 _ hn
    exact ⟨n + m, by rw [pow_add, pow_mul, hm]⟩
  · intro z
    obtain ⟨n, y, hy⟩ := hψ.2 z
    obtain ⟨m, x, hx⟩ := hφ.2 y
    refine ⟨n + m, x, ?_⟩
    rw [RingHom.comp_apply, hx, map_pow, hy, pow_add, pow_mul]

lemma part3 : ∀ (p : ℕ) (_ : p.Prime) (n : ℕ) (R S : Fin n → Type)
      [∀ i, CommRing (R i)] [∀ i, CommRing (S i)]
      (φ : ∀ i, R i →+* S i),
      (∀ i, IsFIsomorphism p (φ i)) →
      IsFIsomorphism p (RingHom.pi (fun i => (φ i).comp (Pi.evalRingHom R i))) := by
  intro p hp n R S _ _ φ hφ
  constructor
  · intro x hx
    have hc : ∀ i, φ i (x i) = 0 := fun i => congrFun hx i
    choose N hN using fun i => (hφ i).1 (x i) (hc i)
    refine ⟨Finset.univ.sup N, ?_⟩
    funext i
    have hle : N i ≤ Finset.univ.sup N := Finset.le_sup (Finset.mem_univ i)
    show x i ^ (p ^ Finset.univ.sup N) = 0
    rw [← Nat.add_sub_cancel' hle, pow_add, pow_mul, hN i, zero_pow]
    exact pow_ne_zero _ hp.ne_zero
  · intro y
    choose N x hx using fun i => (hφ i).2 (y i)
    refine ⟨Finset.univ.sup N, fun i => x i ^ (p ^ (Finset.univ.sup N - N i)), ?_⟩
    funext i
    have hle : N i ≤ Finset.univ.sup N := Finset.le_sup (Finset.mem_univ i)
    show φ i (x i ^ (p ^ (Finset.univ.sup N - N i))) = y i ^ (p ^ Finset.univ.sup N)
    rw [map_pow, hx i, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hle]


lemma part4a (p : ℕ) (G : Type) [Group G] (Q : QuillenSystem p G)
    (htop : IsElemAbelian p (⊤ : Subgroup G)) :
    letI := Q.commRingH; letI := Q.commRingObj
    Function.Bijective (Q.res ⟨⊤, htop⟩) →
    Function.Bijective (quillenRes Q) := by
  letI := Q.commRingH; letI := Q.commRingObj
  intro hb
  constructor
  · intro x y hxy
    apply hb.1
    have := congrFun (congrArg Subtype.val hxy) ⟨⊤, htop⟩
    exact this
  · intro f
    obtain ⟨x, hx⟩ := hb.2 ((f : ∀ E : {E : Subgroup G // IsElemAbelian p E}, Q.obj E) ⟨⊤, htop⟩)
    refine ⟨x, ?_⟩
    apply Subtype.ext
    funext E
    show Q.res E x = (f : ∀ E : {E : Subgroup G // IsElemAbelian p E}, Q.obj E) E
    rw [← Q.res_incl (E₂ := ⟨⊤, htop⟩) (le_top : E.1 ≤ ⊤) x, hx]
    exact f.2.1 E ⟨⊤, htop⟩ le_top

lemma all_bot (p : ℕ) (G : Type) [Group G] (htf : ∀ g : G, g ^ p = 1 → g = 1)
    (hbot : IsElemAbelian p (⊥ : Subgroup G)) (E : {E : Subgroup G // IsElemAbelian p E}) :
    E = ⟨⊥, hbot⟩ := by
  apply Subtype.ext
  show E.1 = ⊥
  rw [eq_bot_iff]
  intro x hx
  rw [Subgroup.mem_bot]
  exact htf x (E.2.2 x hx)

lemma part4b (p : ℕ) (G : Type) [Group G] (Q : QuillenSystem p G)
    (htf : ∀ g : G, g ^ p = 1 → g = 1) (hbot : IsElemAbelian p (⊥ : Subgroup G)) :
    letI := Q.commRingH; letI := Q.commRingObj
    IsFIsomorphism p (quillenRes Q) ↔ IsFIsomorphism p (Q.res ⟨⊥, hbot⟩) := by
  letI := Q.commRingH; letI := Q.commRingObj
  have hE := all_bot p G htf hbot
  constructor
  · intro h
    constructor
    · intro x hx
      apply h.1 x
      apply Subtype.ext
      funext E
      have e := hE E
      subst e
      exact hx
    · intro y
      let f : ∀ E : {E : Subgroup G // IsElemAbelian p E}, Q.obj E :=
        fun E => cast (congrArg Q.obj (hE E).symm) y
      have hf : f ∈ QuillenLimit Q := by
        constructor
        · intro E₁ E₂ hle
          have e1 := hE E₁
          have e2 := hE E₂
          subst e1 e2
          simp only [f, cast_eq]
          exact Q.incl_id _ y
        · intro g E E' hh
          have e1 := hE E
          have e2 := hE E'
          subst e1 e2
          simp only [f, cast_eq]
          refine Q.conj_eq_id g _ hh ?_ y
          intro x hx
          rw [Subgroup.mem_bot] at hx
          subst hx
          simp
      obtain ⟨n, x, hx⟩ := h.2 ⟨f, hf⟩
      refine ⟨n, x, ?_⟩
      have := congrFun (congrArg Subtype.val hx) ⟨⊥, hbot⟩
      simp only [SubmonoidClass.coe_pow, Pi.pow_apply] at this
      exact this
  · intro h
    constructor
    · intro x hx
      apply h.1 x
      have := congrFun (congrArg Subtype.val hx) ⟨⊥, hbot⟩
      exact this
    · intro f
      obtain ⟨n, x, hx⟩ := h.2 ((f : ∀ E : {E : Subgroup G // IsElemAbelian p E}, Q.obj E)
        ⟨⊥, hbot⟩)
      refine ⟨n, x, ?_⟩
      apply Subtype.ext
      funext E
      have e := hE E
      subst e
      rw [SubmonoidClass.coe_pow, Pi.pow_apply]
      exact hx

lemma part4 : ∀ (p : ℕ) (G : Type) [Group G] (Q : QuillenSystem p G),
      (∀ htop : IsElemAbelian p (⊤ : Subgroup G),
        letI := Q.commRingH; letI := Q.commRingObj
        Function.Bijective (Q.res ⟨⊤, htop⟩) →
        Function.Bijective (quillenRes Q)) ∧
      ((∀ g : G, g ^ p = 1 → g = 1) →
        ∀ hbot : IsElemAbelian p (⊥ : Subgroup G),
          letI := Q.commRingH; letI := Q.commRingObj
          IsFIsomorphism p (quillenRes Q) ↔ IsFIsomorphism p (Q.res ⟨⊥, hbot⟩)) :=
  fun p G _ Q => ⟨fun htop => part4a p G Q htop, fun htf hbot => part4b p G Q htf hbot⟩

lemma X_pow_not_dvd (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ¬ ((Polynomial.X : Polynomial (ZMod p)) ^ (p ^ (m + 1)) ∣ Polynomial.X ^ (p ^ m)) := by
  rw [pow_dvd_pow_iff Polynomial.X_ne_zero Polynomial.not_isUnit_X]
  have := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by omega : m < m + 1)
  omega

lemma part5 : ∀ (p : ℕ) (hp : p.Prime),
      (∀ n : ℕ, IsFIsomorphism p (evalZeroQuot p n hp)) ∧
      ¬ IsFIsomorphism p
        (RingHom.pi (fun n => (evalZeroQuot p n hp).comp
          (Pi.evalRingHom (truncPolyQuot p) n))) := by
  intro p hp
  haveI : Fact p.Prime := ⟨hp⟩
  have hev : ∀ n (q : Polynomial (ZMod p)),
      evalZeroQuot p n hp (Ideal.Quotient.mk _ q) = q.eval 0 := by
    intro n q
    simp [evalZeroQuot, Polynomial.eval]
  constructor
  · intro n
    constructor
    · intro x hx
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [hev] at hx
      have hX : Polynomial.X ∣ q := by
        rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]; exact hx
      obtain ⟨r, rfl⟩ := hX
      refine ⟨n + 1, ?_⟩
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, mul_pow]
      exact dvd_mul_right _ _
    · intro y
      refine ⟨0, Ideal.Quotient.mk _ (Polynomial.C y), ?_⟩
      rw [hev]; simp
  · rintro ⟨h1, _⟩
    obtain ⟨m, hm⟩ := h1 (fun n => Ideal.Quotient.mk _ Polynomial.X) (by
      funext n
      simp only [RingHom.pi_apply, RingHom.comp_apply, Pi.evalRingHom_apply, Pi.zero_apply]
      rw [hev]; simp)
    have := congrFun hm m
    simp only [Pi.pow_apply, Pi.zero_apply] at this
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at this
    exact X_pow_not_dvd p m this

lemma expand_pow_eq (p : ℕ) [Fact p.Prime] (k : ℕ) (y : Polynomial (ZMod p)) :
    Polynomial.expand (ZMod p) (p ^ k) y = y ^ (p ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Polynomial.expand_mul, ZMod.expand_card, map_pow, ih, ← pow_mul]

lemma powSub_eq (p n : ℕ) (y : Polynomial (ZMod p)) :
    powSubHom p n y = Polynomial.expand (ZMod p) (p ^ (n + 1)) y := by
  rw [Polynomial.coe_expand]; rfl

lemma part6 : ∀ (p : ℕ), p.Prime →
      (∀ n : ℕ, IsFIsomorphism p (powSubHom p n)) ∧
      ¬ IsFIsomorphism p
        (RingHom.pi (fun n =>
          (powSubHom p n).comp (Pi.evalRingHom (fun _ => Polynomial (ZMod p)) n))) := by
  intro p hp
  haveI : Fact p.Prime := ⟨hp⟩
  constructor
  · intro n
    constructor
    · intro x hx
      refine ⟨0, ?_⟩
      rw [powSub_eq] at hx
      have := Polynomial.expand_injective (pow_pos hp.pos (n + 1)) (hx.trans (map_zero _).symm)
      simp [this]
    · intro y
      exact ⟨n + 1, y, by rw [powSub_eq, expand_pow_eq]⟩
  · rintro ⟨_, h2⟩
    obtain ⟨m, x, hx⟩ := h2 (fun _ => Polynomial.X)
    have := congrFun hx m
    simp only [RingHom.pi_apply, RingHom.comp_apply, Pi.evalRingHom_apply, Pi.pow_apply] at this
    rw [powSub_eq] at this
    have hc := congrArg (fun q => Polynomial.coeff q (p ^ m)) this
    rw [Polynomial.coeff_expand (pow_pos hp.pos _), Polynomial.coeff_X_pow_self] at hc
    rw [if_neg] at hc
    · exact zero_ne_one hc
    · intro hd
      have := Nat.le_of_dvd (pow_pos hp.pos _) hd
      have := Nat.pow_lt_pow_right hp.one_lt (by omega : m < m + 1)
      omega

end OMA.X125329

theorem OMA.solution : type_of% @OMA.S_mo_125329.main :=
  ⟨OMA.X125329.part1, OMA.X125329.part2, OMA.X125329.part3, OMA.X125329.part4,
    OMA.X125329.part5, OMA.X125329.part6⟩
