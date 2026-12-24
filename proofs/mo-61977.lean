import OMAStatements.S_mo_61977
import Mathlib

open OMA.S_mo_61977 Polynomial
namespace Reduction

abbrev ringOf {R : Type} {z o : R} {a : R → R → R} {n : R → R} {m : R → R → R}
    (h : IsCommRing R z o a n m) : CommRing R := by
  letI : Zero R := ⟨z⟩
  letI : One R := ⟨o⟩
  letI : Add R := ⟨a⟩
  letI : Neg R := ⟨n⟩
  letI : Mul R := ⟨m⟩
  exact CommRing.ofMinimalAxioms h.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
    h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2

abbrev groupOf {R M : Type} {o : R} {a m : R → R → R} {z : M}
    {b : M → M → M} {n : M → M} {s : R → M → M}
    (h : IsRModule R o a m M z b n s) : AddCommGroup M := by
  letI : Zero M := ⟨z⟩
  letI : Add M := ⟨b⟩
  letI : Neg M := ⟨n⟩
  exact { AddGroup.ofLeftAxioms h.1 h.2.2.1 h.2.2.2.1 with add_comm := h.2.1 }

noncomputable section
variable {R : Type} [CommRing R]

def readP : List R → R[X]
  | [] => 0
  | a :: p => C a + X * readP p

lemma coeffP (p : List R) (n : ℕ) : (readP p).coeff n = polyCoeff 0 p n := by
  induction p generalizing n with
  | nil => simp [readP, polyCoeff]
  | cons a p ih => cases n <;> simp [readP, polyCoeff, coeff_X_mul, ih]

def decode : Poly R 0 → R[X] :=
  Quot.lift readP (by
    intro p q h
    ext n
    simpa only [coeffP] using (show (readP p).coeff n = (readP q).coeff n by
      rw [coeffP, coeffP, h n]))

lemma inj : Function.Injective (decode (R := R)) := by
  intro p q
  induction p using Quot.inductionOn with
  | _ p =>
    induction q using Quot.inductionOn with
    | _ q =>
      intro e
      apply Quot.sound
      intro n
      rw [← coeffP, ← coeffP]
      exact congrArg (fun f : R[X] => f.coeff n) e

lemma addP (p q : List R) :
    readP (polyAddList (· + ·) p q) = readP p + readP q := by
  induction p generalizing q with
  | nil => simp [polyAddList, readP]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAddList, readP]
    | cons b q => simp only [polyAddList, readP, ih, map_add]; ring

lemma negP (p : List R) : readP (polyNegList Neg.neg p) = -readP p := by
  induction p <;> simp [polyNegList, readP, *] <;> ring

lemma mulP (c : R) (p : List R) :
    readP (polySmulList (· * ·) c p) = C c * readP p := by
  induction p <;> simp [polySmulList, readP, *] <;> ring

lemma shiftP (t : R) (p : List R) :
    readP (polyShiftList 0 (· + ·) (· * ·) t p) = taylor t (readP p) := by
  induction p <;> simp [polyShiftList, addP, mulP, readP, taylor_mul, taylor_X, *] <;> ring

lemma onto : Function.Surjective (decode (R := R)) := by
  intro f
  suffices ∃ p : List R, readP p = f by
    obtain ⟨p,h⟩ := this
    exact ⟨Quot.mk _ p,h⟩
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨p,rfl⟩ := hf
    obtain ⟨q,rfl⟩ := hg
    exact ⟨_, addP p q⟩
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    induction n with
    | zero => exact ⟨[a], by simp [readP]⟩
    | succ n ih =>
      obtain ⟨p,hp⟩ := ih
      exact ⟨0 :: p, by simp [readP, hp, pow_succ]; ring⟩

def op (c w i : R) (x : Sl2 R) (p : R[X]) : R[X] :=
  C x.1 * (C c * taylor (-2) p) + (C x.2.1 * (X * p) +
    C x.2.2 * (C i * ((C w - X^2 - 2*X) * taylor 2 p)))

lemma readAct (c w i : R) (x : Sl2 R) (p : List R) :
    readP (whitActList 0 1 (· + ·) Neg.neg (· * ·) c w i x p) = op c w i x (readP p) := by
  simp [whitActList, whitEList, whitHList, whitFList, addP, mulP, negP, shiftP,
    readP, op, one_add_one_eq_two, map_ofNat]
  ring

set_option maxHeartbeats 3000000 in
lemma bracketOp (c w i : R) (hi : 4 * (C c * C i) = 1) (x y : Sl2 R) (p : R[X]) :
    op c w i (sl2Bracket (· + ·) Neg.neg (· * ·) x y) p =
    op c w i x (op c w i y p) + -op c w i y (op c w i x p) := by
  simp only [op, sl2Bracket, map_add, map_neg, map_mul, taylor_mul, taylor_C,
    taylor_X, taylor_taylor, neg_add_cancel, add_neg_cancel, taylor_zero,
    map_sub, pow_two, map_ofNat]
  simp only [← one_add_one_eq_two, map_add, taylor_one, map_one]
  linear_combination -(C x.1 * C y.2.2 - C x.2.2 * C y.1) * X * p * hi

lemma casOp (c w i : R) (hi : 4 * (C c * C i) = 1) (p : R[X]) :
    sl2Casimir 0 1 (· + ·) (op c w i) p = C w * p := by
  simp [sl2Casimir, op, sl2E, sl2F, sl2H, taylor_mul, taylor_taylor]
  linear_combination (C w - X^2 - 2*X) * p * hi

lemma periodic [IsDomain R] [CharZero R] (p : R[X]) (hp : taylor (-2) p = p) :
    ∃ a : R, p = C a := by
  refine ⟨p.eval 0, eq_of_infinite_eval_eq _ _ ?_⟩
  have ht (n : ℕ) : taylor ((n : R) * (-2)) p = p := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, ← taylor_taylor, hp, ih]
  have hinj : Function.Injective (fun n : ℕ => (n : R) * (-2)) := by
    intro m n e
    exact Nat.cast_injective (R := R) (mul_right_cancel₀ (by norm_num : (-2 : R) ≠ 0) e)
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨n,rfl⟩
  simpa [taylor_apply, eval_comp] using congrArg (eval (0 : R)) (ht n)

lemma mismatch [IsDomain R] {c d : R} (hne : d ≠ c) (p : R[X])
    (hp : C c * taylor (-2) p = C d * p) : p = 0 := by
  have e := congrArg leadingCoeff hp
  rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_taylor, leadingCoeff_C,
    leadingCoeff_C] at e
  by_contra h
  exact hne (mul_right_cancel₀ (leadingCoeff_ne_zero.mpr h) e.symm)

set_option maxHeartbeats 2000000 in
lemma third [IsDomain R] [CharZero R] (c w i : R) (hi : 4 * (c * i) = 1) :
    ∃ (z : Poly R 0) (a : Poly R 0 → Poly R 0 → Poly R 0) (n : Poly R 0 → Poly R 0)
      (s : R → Poly R 0 → Poly R 0) (A : Sl2 R → Poly R 0 → Poly R 0),
      z = Quot.mk (PolyRel 0) [] ∧
      (∀ p q, a (Quot.mk _ p) (Quot.mk _ q) = Quot.mk _ (polyAddList (· + ·) p q)) ∧
      (∀ b p, s b (Quot.mk _ p) = Quot.mk _ (polySmulList (· * ·) b p)) ∧
      (∀ x p, A x (Quot.mk _ p) = Quot.mk _
        (whitActList 0 1 (· + ·) Neg.neg (· * ·) c w i x p)) ∧
      IsLieModule 1 (· + ·) (· * ·) (sl2Add (· + ·)) (sl2Smul (· * ·))
        (sl2Bracket (· + ·) Neg.neg (· * ·)) z a n s A ∧
      (∀ p, sl2Casimir 0 1 a A p = s w p) ∧
      (∀ d : Sl2 R → R, d (sl2E 0 1) = c →
        IsLieChar 0 (· + ·) (· * ·) (sl2Add (· + ·)) (sl2Smul (· * ·))
          (sl2Bracket (· + ·) Neg.neg (· * ·)) (fun x => x.2.1 = 0 ∧ x.2.2 = 0) d →
        ∀ p, IsWhittakerVec s A (fun x => x.2.1 = 0 ∧ x.2.2 = 0) d p ↔
          ∃ b : R, p = Quot.mk _ [b]) ∧
      (∀ d : Sl2 R → R, d (sl2E 0 1) ≠ c →
        IsLieChar 0 (· + ·) (· * ·) (sl2Add (· + ·)) (sl2Smul (· * ·))
          (sl2Bracket (· + ·) Neg.neg (· * ·)) (fun x => x.2.1 = 0 ∧ x.2.2 = 0) d →
        ∀ p, IsWhittakerVec s A (fun x => x.2.1 = 0 ∧ x.2.2 = 0) d p → p = z) := by
  let e : Poly R 0 ≃ R[X] := Equiv.ofBijective decode ⟨inj, onto⟩
  have em (p : List R) : e (Quot.mk _ p) = readP p := rfl
  have h : 4 * (C c * C i) = 1 := by simpa [map_ofNat] using congrArg C hi
  refine ⟨Quot.mk _ [], fun p q => e.symm (e p + e q), fun p => e.symm (-e p),
    fun b p => e.symm (C b * e p), fun x p => e.symm (op c w i x (e p)), rfl, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro p q
    apply e.injective
    simp only [e.apply_symm_apply, em, addP]
  · intro b p
    apply e.injective
    simp only [e.apply_symm_apply, em, mulP]
  · intro x p
    apply e.injective
    simp only [e.apply_symm_apply, em, readAct]
  · unfold IsLieModule IsRModule
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    all_goals intros; apply e.injective; simp only [e.apply_symm_apply, em, readP]
    rotate_left 12
    · exact bracketOp c w i h _ _ _
    all_goals try simp only [op, sl2Add, sl2Smul, map_mul, map_one, map_add, taylor_mul, taylor_C]
    all_goals ring
  · intro p
    apply e.injective
    simpa only [sl2Casimir, e.apply_symm_apply] using casOp c w i h (e p)
  · intro d hd hd' p
    constructor
    · intro hp
      have he := congrArg e (hp (sl2E 0 1) ⟨rfl,rfl⟩)
      simp [hd, op, show (sl2E (0:R) 1).1 = 1 from rfl,
        show (sl2E (0:R) 1).2 = (0,0) from rfl] at he
      have hc : C c ≠ 0 := by intro hz; simp [hz] at h
      obtain ⟨b,hb⟩ := periodic (e p) (he.resolve_right (fun hz => hc (by simp [hz])))
      exact ⟨b, e.injective (by simp [em, readP, hb])⟩
    · rintro ⟨b,rfl⟩ x ⟨hx,hy⟩
      have hx' : sl2Smul (· * ·) x.1 (sl2E 0 1) = x := by
        rcases x with ⟨u,v,t⟩; simp at hx hy; simp [sl2Smul, sl2E, hx, hy]; rfl
      have hd'' := hd'.2.1 x.1 (sl2E 0 1) ⟨rfl,rfl⟩
      rw [hx', hd] at hd''
      apply e.injective
      simp [op, hx, hy, hd'', em, readP, mul_assoc]
  · intro d hd _ p hp
    have he := congrArg e (hp (sl2E 0 1) ⟨rfl,rfl⟩)
    simp [op, show (sl2E (0:R) 1).1 = 1 from rfl,
      show (sl2E (0:R) 1).2 = (0,0) from rfl] at he
    exact e.injective (mismatch hd (e p) he)

set_option maxHeartbeats 2000000 in
lemma central {M : Type} [AddCommGroup M] (s : R → M → M) (A : Sl2 R → M → M)
    (h : IsLieModule 1 (· + ·) (· * ·) (sl2Add (· + ·)) (sl2Smul (· * ·))
      (sl2Bracket (· + ·) Neg.neg (· * ·)) 0 (· + ·) Neg.neg s A) :
    (∀ v, sl2Casimir 0 1 (· + ·) A v = sl2CasimirAlt 0 1 (· + ·) Neg.neg A v) ∧
    IsLieModuleHom (· + ·) s A (· + ·) s A (sl2Casimir 0 1 (· + ·) A) ∧
    (∀ (m : Sl2 R → Prop) (d : Sl2 R → R) v, IsWhittakerVec s A m d v →
      IsWhittakerVec s A m d (sl2Casimir 0 1 (· + ·) A v)) := by
  let E := sl2E (0:R) 1
  let H := sl2H (0:R) 1
  let F := sl2F (0:R) 1
  let B := sl2Bracket (· + ·) Neg.neg (· * ·) (R := R)
  have he : B H E = sl2Add (· + ·) E E := by simp [B,H,E,sl2Bracket,sl2Add,sl2H,sl2E]; rfl
  have fh : B F H = sl2Add (· + ·) F F := by simp [B,H,F,sl2Bracket,sl2Add,sl2H,sl2F]; rfl
  have ef : B E F = H := by simp [B,E,H,F,sl2Bracket,sl2E,sl2H,sl2F]; rfl
  unfold B at he fh ef
  obtain ⟨hm,ha,hs,hu,hv,hb⟩ := h
  have sa := hm.2.2.2.2.1
  dsimp only at ha hu sa
  have r₁ (v : M) : A E (A H v) = A H (A E v) - (A E v + A E v) := by
    have t := hb H E v
    rw [he, ha] at t
    dsimp only at t
    rw [t]; abel
  have r₂ (v : M) : A H (A F v) = A F (A H v) - (A F v + A F v) := by
    have t := hb F H v
    rw [fh, ha] at t
    dsimp only at t
    rw [t]; abel
  have r₃ (v : M) : A E (A F v) = A F (A E v) + A H v := by
    have t := hb E F v
    rw [ef] at t
    dsimp only at t
    rw [t]; abel
  have hn (x : Sl2 R) (v : M) : A x (-v) = -A x v :=
    map_neg (show M →+ M from AddMonoidHom.mk' (A x) (hu x)) v
  let T := sl2Casimir 0 1 (· + ·) A
  have ta (u v : M) : T (u + v) = T u + T v := by
    simp only [T, sl2Casimir, hu]; abel
  have ts (b : R) (u : M) : T (s b u) = s b (T u) := by
    simp only [T, sl2Casimir, hv, sa]
  dsimp only [E,H,F] at r₁ r₂ r₃
  have te (v : M) : T (A (sl2E 0 1) v) = A (sl2E 0 1) (T v) := by
    simp only [T, sl2Casimir, hu, hn, r₁, r₂, r₃, sub_eq_add_neg]
    abel
  have th (v : M) : T (A (sl2H 0 1) v) = A (sl2H 0 1) (T v) := by
    simp only [T, sl2Casimir, hu, hn, r₁, r₂, r₃, sub_eq_add_neg]
  have tf (v : M) : T (A (sl2F 0 1) v) = A (sl2F 0 1) (T v) := by
    simp only [T, sl2Casimir, hu, hn, r₁, r₂, r₃, sub_eq_add_neg]
    abel
  have comm (x : Sl2 R) (v : M) : T (A x v) = A x (T v) := by
    have dec (u : M) : A x u = s x.1 (A E u) + (s x.2.1 (A H u) + s x.2.2 (A F u)) := by
      rw [← hs, ← hs, ← hs, ← ha, ← ha]
      simp [E,H,F,sl2Smul,sl2Add,sl2E,sl2H,sl2F] <;> rfl
    rw [dec, dec (T v)]
    simp only [E,H,F,ta,ts,te,th,tf]
  refine ⟨?_, ⟨⟨ta,ts⟩,comm⟩, ?_⟩
  · intro v
    simp only [sl2Casimir, sl2CasimirAlt, r₃]
    abel
  · intro m d v hw x hx
    change A x (T v) = s (d x) (T v)
    rw [← comm, hw x hx, ts]

set_option maxHeartbeats 1500000 in
lemma lie (R : Type) [CommRing R] :
    IsLieAlgebra R 1 (· + ·) (· * ·) (Sl2 R) (sl2Zero 0)
      (sl2Add (· + ·)) (sl2Neg Neg.neg) (sl2Smul (· * ·))
      (sl2Bracket (· + ·) Neg.neg (· * ·)) ∧
    sl2Bracket (· + ·) Neg.neg (· * ·) (sl2H (0:R) 1) (sl2E 0 1) =
      sl2Add (· + ·) (sl2E 0 1) (sl2E 0 1) ∧
    sl2Bracket (· + ·) Neg.neg (· * ·) (sl2H (0:R) 1) (sl2F 0 1) =
      sl2Neg Neg.neg (sl2Add (· + ·) (sl2F 0 1) (sl2F 0 1)) ∧
    sl2Bracket (· + ·) Neg.neg (· * ·) (sl2E (0:R) 1) (sl2F 0 1) = sl2H 0 1 := by
  unfold IsLieAlgebra IsRModule
  repeat' apply And.intro
  all_goals
    intros
    apply Prod.ext
    · simp only [sl2Zero, sl2Add, sl2Neg, sl2Smul, sl2Bracket, sl2E, sl2H, sl2F] <;> ring
    · apply Prod.ext <;>
        simp only [sl2Zero, sl2Add, sl2Neg, sl2Smul, sl2Bracket, sl2E, sl2H, sl2F] <;> ring

lemma characteristic (h : ∀ n : ℕ, 0 < n → natMul (0:R) (· + ·) n 1 ≠ 0) :
    CharZero R := by
  apply charZero_of_inj_zero
  intro n hn
  by_contra ht
  apply h n (Nat.pos_of_ne_zero ht)
  suffices natMul (0:R) (· + ·) n 1 = n from this.trans hn
  clear ht hn
  induction n <;> simp [natMul, *]
end
end Reduction

open Reduction

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_61977.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R g M z o a n b ag sg br Z D N s A m c hr hl
    letI := ringOf hr
    letI := groupOf hl.1
    obtain ⟨hm, _, _, ha, hs, _⟩ := hl
    obtain ⟨_, _, _, _, sa, ad, mu, un⟩ := hm
    have it (v : M) (hv : IsWhittakerVec s A m c v) (x : g) (hx : m x) (k : ℕ) :
        iterOp (A x) k v = s (rpow o b (c x) k) v := by
      induction k with
      | zero => exact (un v).symm
      | succ k ih => rw [iterOp, ih, hs, hv x hx, rpow, mu]
    refine ⟨?_, ?_, ?_, ?_, ?_, it, ?_⟩
    · intro x _
      exact (map_zero (AddMonoidHom.mk' (A x) (ha x))).trans
        (map_zero (AddMonoidHom.mk' (s (c x)) (sa (c x)))).symm
    · intro u v hu hv x hx
      rw [ha, hu x hx, hv x hx, sa]
    · intro t u hu x hx
      rw [hs, hu x hx, ← mu, ← mu, hr.2.2.2.2.2.1 t]
    · intro W d t B f hf v hv x hx
      rw [← hf.2, hv x hx, hf.1.2]
    · intro f hf v hv x hx
      rw [← hf.2, hv x hx, hf.1.2]
    · intro hd ht
      constructor
      · intro v x k hx hc hv he
        rw [it v hv x hx] at he
        apply (ht _ _ he).resolve_left
        clear he
        induction k with
        | zero => exact hd.2.1
        | succ k ih => exact fun hh => (hd.2.2 (rpow o b (c x) k) (c x) hh).elim ih hc
      · intro d x v hx hne h1 h2
        let f : R →+ M := AddMonoidHom.mk' (fun t => s t v) (fun u w => ad u w v)
        have eq : f (c x) = f (d x) := (h1 x hx).symm.trans (h2 x hx)
        have he : f (c x - d x) = 0 := by rw [map_sub, eq, sub_self]
        exact (ht (c x - d x) v he).resolve_left (sub_ne_zero.mpr hne)
  · intro R z o a n b hr
    letI := ringOf hr
    obtain ⟨l,e,f,h⟩ := Reduction.lie R
    refine ⟨l,e,f,h,?_⟩
    intro M Z D N s A hm
    letI := groupOf hm.1
    exact central s A hm
  · intro R z o a n b c w i hd hc hi
    letI := ringOf hd.1
    letI : Nontrivial R := ⟨o,z,hd.2.1⟩
    letI : NoZeroDivisors R := ⟨fun {x y} => hd.2.2 x y⟩
    letI : IsDomain R := NoZeroDivisors.to_isDomain R
    letI : CharZero R := characteristic hc
    apply third c w i
    change ((1:R) + 1 + (1 + 1)) * (c * i) = 1 at hi
    norm_num at hi
    exact hi
