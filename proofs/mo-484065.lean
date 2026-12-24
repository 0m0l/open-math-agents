import OMAStatements.S_mo_484065
import Mathlib

-- Problem: mo-484065
-- Upstream: https://mathoverflow.net/questions/484065
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_484065
open OMA.S_mo_484065
abbrev CR := OMA.S_mo_484065.CommRing
variable (R : CR) {n : ℕ} (K : SimplicialComplex n)

local instance inst (S : CR) : _root_.CommRing S.Carrier :=
  letI : Add S.Carrier := ⟨S.add⟩
  letI : Mul S.Carrier := ⟨S.mul⟩
  letI : Neg S.Carrier := ⟨S.neg⟩
  letI : Zero S.Carrier := ⟨S.zero⟩
  letI : One S.Carrier := ⟨S.one⟩
  CommRing.ofMinimalAxioms S.add_assoc S.zero_add
    (fun a => (S.add_comm _ _).trans (S.add_neg a)) S.mul_assoc S.mul_comm S.one_mul S.left_distrib

lemma az : R.zero = 0 := rfl
lemma ao : R.one = 1 := rfl
lemma aa (x y : R.Carrier) : R.add x y = x + y := rfl
lemma am (x y : R.Carrier) : R.mul x y = x * y := rfl
lemma asu (x y : R.Carrier) : rsub R x y = x - y := rfl
lemma nc (k : ℕ) : natCast R k = (k : R.Carrier) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [natCast, ih, aa, ao, Nat.cast_succ]
lemma ic (k : ℤ) : intCast R k = (k : R.Carrier) := by
  cases k with
  | ofNat k => simpa only [intCast, Int.ofNat_eq_natCast, Int.cast_natCast] using nc R k
  | negSucc k => rw [intCast, nc, Int.cast_negSucc]; rfl
lemma sf (f : Fin n → R.Carrier) : sumFin R n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin, az]
  | succ n ih => rw [sumFin, aa, ih, Fin.sum_univ_succ]; rfl
lemma si (f : Fin n → ℤ) : sumFinInt n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFinInt]
  | succ n ih => rw [sumFinInt, ih, Fin.sum_univ_succ]; rfl

lemma mask (p : Prop) [Decidable p] (x y : R.Carrier) :
    (if p then x * (if p then y else 0) else 0) = (if p then x else 0) * y := by
  by_cases h : p <;> simp [h]

lemma rot3 (f : Fin n → Fin n → Fin n → R.Carrier) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
lemma rot4 (f : Fin n → Fin n → Fin n → Fin n → R.Carrier) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ b, ∑ c, ∑ d, ∑ a, f a b c d := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => rot3 R _

lemma dual0 (f : Cochain0 R n) (c : Chain1 n) :
    pair1 R K (cobdry0 R K f) c = pair0 R f (bdry1 K c) := by
  simp only [pair0, pair1, bdry1, cobdry0, sf, si, ic, az, am, asu,
    mask, Int.cast_sub, Int.cast_sum, Int.cast_ite, Int.cast_zero,
    sub_mul, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

lemma drop1 (c : Chain2 n) (f : Cochain1 R n) (a b : Fin n) :
    (if K.hasEdge a b then R.mul (intCast R (bdry2 K c a b)) (f a b) else R.zero) =
    R.mul (intCast R (bdry2 K c a b)) (f a b) := by
  split
  · rfl
  next h =>
    have h1 (i) : K.hasFace i a b ≠ true := fun e => h (K.face_edges _ _ _ e).2.1
    have h2 (i) : K.hasFace a i b ≠ true := fun e => h (K.face_edges _ _ _ e).2.2
    have h3 (i) : K.hasFace a b i ≠ true := fun e => h (K.face_edges _ _ _ e).1
    simp [bdry2, si, h1, h2, h3, az, am, ic]

lemma dual1 (f : Cochain1 R n) (c : Chain2 n) :
    pair2 R K (cobdry1 R K f) c = pair1 R K f (bdry2 K c) := by
  simp only [pair1, drop1]
  simp only [pair2, bdry2, cobdry1, sf, si, ic, az, am, aa, asu,
    mask, Int.cast_sub, Int.cast_sum, Int.cast_ite, Int.cast_zero, Int.cast_add,
    sub_mul, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib, add_mul, mul_add, Finset.sum_add_distrib]
  congr 1
  congr 1
  · exact rot3 R _
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma drop2 (c : Chain3 n) (f : Cochain2 R n) (a b d : Fin n) :
    (if K.hasFace a b d then R.mul (intCast R (bdry3 K c a b d)) (f a b d) else R.zero) =
    R.mul (intCast R (bdry3 K c a b d)) (f a b d) := by
  split
  · rfl
  next h =>
    have h1 (i) : K.hasTet i a b d ≠ true := fun e => h (K.tet_faces _ _ _ _ e).1
    have h2 (i) : K.hasTet a i b d ≠ true := fun e => h (K.tet_faces _ _ _ _ e).2.1
    have h3 (i) : K.hasTet a b i d ≠ true := fun e => h (K.tet_faces _ _ _ _ e).2.2.1
    have h4 (i) : K.hasTet a b d i ≠ true := fun e => h (K.tet_faces _ _ _ _ e).2.2.2
    simp [bdry3, si, h1, h2, h3, h4, az, am, ic]

lemma dual2 (f : Cochain2 R n) (c : Chain3 n) :
    pair3 R K (cobdry2 R K f) c = pair2 R K f (bdry3 K c) := by
  simp only [pair2, drop2]
  simp only [pair3, bdry3, cobdry2, sf, si, ic, az, am, aa, asu,
    mask, Int.cast_sub, Int.cast_sum, Int.cast_ite, Int.cast_zero, Int.cast_add,
    sub_mul, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib, add_mul, mul_add, Finset.sum_add_distrib]
  rw [← sub_sub, add_sub_right_comm]
  congr 1
  congr 1
  · congr 1
    · exact rot4 R _
    · exact Finset.sum_congr rfl fun _ _ => rot3 R _
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma integralSum (f : Fin n → R.Carrier) (h : ∀ i, ∃ m : ℤ, f i = intCast R m) :
    ∃ m : ℤ, sumFin R n f = intCast R m := by
  choose g hg using h
  exact ⟨∑ i, g i, by simp only [sf, hg, ic, Int.cast_sum]⟩

lemma liftPeriod (α : Cochain1 R n) (θ : Cochain0 R n)
    (h : HasCircularLift R K α θ) (z : Chain1 n) (hz : IsCycle1 K z) :
    ∃ m : ℤ, pair1 R K α z = intCast R m := by
  have e : pair1 R K (cobdry0 R K θ) z = 0 := by
    rw [dual0]
    unfold IsCycle1 at hz
    simp [pair0, hz, sf, am, ic]
  rw [← sub_zero (pair1 R K α z), ← e]
  simp only [pair1, sf, ← Finset.sum_sub_distrib]
  simp only [← sf]
  apply integralSum
  intro a
  apply integralSum
  intro b
  by_cases hab : K.hasEdge a b = true
  · obtain ⟨m, hm⟩ := h a b hab
    refine ⟨z a b * m, ?_⟩
    simp only [hab, if_true, cobdry0, am, ← mul_sub, ← asu, hm, ic, Int.cast_mul]
  · exact ⟨0, by simp [hab, ic]⟩

lemma period (β : Cochain2 R n) (β₀ : Chain2 n) (η : Cochain1 R n)
    (h : ∀ a b c, K.hasFace a b c = true →
      β a b c = R.add (intCast R (β₀ a b c)) (cobdry1 R K η a b c))
    (z : Chain2 n) (hz : IsCycle2 K z) :
    ∃ m : ℤ, pair2 R K β z = intCast R m := by
  have e : pair2 R K (cobdry1 R K η) z = 0 := by
    rw [dual1]
    unfold IsCycle2 at hz
    simp [pair1, hz, sf, am, ic, az]
  rw [← sub_zero (pair2 R K β z), ← e]
  simp only [pair2, sf, ← Finset.sum_sub_distrib]
  simp only [← sf]
  apply integralSum
  intro a
  apply integralSum
  intro b
  apply integralSum
  intro c
  by_cases hab : K.hasFace a b c = true
  · exact ⟨z a b c * β₀ a b c, by
      simp only [hab, if_true, h a b c hab, am, aa, ic, Int.cast_mul]; ring⟩
  · exact ⟨0, by simp [hab, ic]⟩

lemma cycle : IsCycle2 sphereS2 fundCycleS2 := by
  intro a b
  fin_cases a <;> fin_cases b <;> rfl

lemma faces (a b c : Fin 4) (h : sphereS2.hasFace a b c = true) :
    (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 0 ∧ b = 1 ∧ c = 3) ∨
    (a = 0 ∧ b = 2 ∧ c = 3) ∨ (a = 1 ∧ b = 2 ∧ c = 3) := by
  simp [sphereS2] at h
  omega

lemma generator (z : Chain2 4) (hz : IsCycle2 sphereS2 z) :
    ∃ d : ℤ, ∀ a b c, sphereS2.hasFace a b c = true →
      z a b c = d * fundCycleS2 a b c := by
  have x := hz 2 3
  have y := hz 1 3
  have w := hz 1 2
  simp [bdry2, si, Fin.sum_univ_four, sphereS2] at x y w
  refine ⟨z 1 2 3, fun a b c h => ?_⟩
  rcases faces a b c h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    simp [fundCycleS2] <;> omega

lemma spherePair (f : Cochain2 R 4) (z : Chain2 4) :
    pair2 R sphereS2 f z =
    (z 0 1 2 : R.Carrier) * f 0 1 2 + (z 0 1 3 : R.Carrier) * f 0 1 3 +
    (z 0 2 3 : R.Carrier) * f 0 2 3 + (z 1 2 3 : R.Carrier) * f 1 2 3 := by
  simp [pair2, sf, Fin.sum_univ_four, sphereS2, am, ic, az, add_assoc]

lemma fundPair (f : Cochain2 R 4) :
    pair2 R sphereS2 f fundCycleS2 =
    -f 0 1 2 + f 0 1 3 - f 0 2 3 + f 1 2 3 := by
  rw [spherePair]
  simp [fundCycleS2, sub_eq_add_neg]

lemma mapped (Φ : Chain2 n → Chain2 4)
    (hp : ∀ z, IsCycle2 K z → IsCycle2 sphereS2 (Φ z))
    (ω : Cochain2 R 4) (hw : pair2 R sphereS2 ω fundCycleS2 = R.one)
    (z : Chain2 n) (hz : IsCycle2 K z) :
    ∃ d : ℤ, pair2 R sphereS2 ω (Φ z) = intCast R d := by
  obtain ⟨d, h⟩ := generator _ (hp z hz)
  refine ⟨d, ?_⟩
  rw [ic, ← mul_one (d : R.Carrier), ← ao, ← hw, spherePair, spherePair,
    h 0 1 2 rfl, h 0 1 3 rfl, h 0 2 3 rfl, h 1 2 3 rfl]
  simp only [Int.cast_mul]
  ring

lemma criterion (β : Cochain2 R 4) :
    (∃ (β₀ : Chain2 4) (η : Cochain1 R 4),
      ∀ a b c, sphereS2.hasFace a b c = true →
        β a b c = R.add (intCast R (β₀ a b c)) (cobdry1 R sphereS2 η a b c)) ↔
    (∃ m : ℤ, pair2 R sphereS2 β fundCycleS2 = intCast R m) := by
  constructor
  · rintro ⟨b,e,h⟩
    exact period R sphereS2 β b e h _ cycle
  rintro ⟨m, hm⟩
  rw [fundPair] at hm
  refine ⟨fun a _ _ => if a = 1 then m else 0,
    fun a b => if a = 0 then 0 else β 0 a b, fun a b c h => ?_⟩
  erw [cobdry1, if_pos h, aa, aa, asu]
  rcases faces a b c h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    norm_num [show (2 : Fin 4) ≠ 0 by decide, ← hm, show intCast R 0 = 0 by simp [ic]]
  ring

def ratRing : CR where
  Carrier := ℚ
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  mul := (· * ·)
  add_assoc := add_assoc
  zero_add := zero_add
  add_neg := add_neg_cancel
  add_comm := add_comm
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_comm := mul_comm
  left_distrib := mul_add

lemma ratNat (k : ℕ) : natCast ratRing k = (k : ℚ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [natCast, ih, Nat.cast_succ]
    rfl

lemma ratInt (k : ℤ) : intCast ratRing k = (k : ℚ) := by
  cases k with
  | ofNat k => rw [intCast, Int.ofNat_eq_natCast, Int.cast_natCast, ratNat]
  | negSucc k => rw [intCast, ratNat, Int.cast_negSucc]; rfl

lemma witness : ∃ (S : CR) (half : S.Carrier),
    S.add half half = S.one ∧ ∀ m : ℤ, S.add (intCast S m) (intCast S m) ≠ S.one := by
  refine ⟨ratRing, (1/2 : ℚ), ?_, ?_⟩
  · change (1/2 : ℚ) + 1/2 = 1
    norm_num
  intro m
  rw [ratInt]
  change (m : ℚ) + m ≠ 1
  exact_mod_cast (show m + m ≠ 1 by omega)

lemma dd0 (f : Cochain0 R n) (a b c : Fin n) :
    cobdry1 R K (cobdry0 R K f) a b c = R.zero := by
  rw [cobdry1]
  split
  next h =>
    obtain ⟨x,y,z⟩ := K.face_edges _ _ _ h
    simp only [cobdry0, x, y, z, if_true, aa, asu, az]
    ring
  · rfl

lemma dd1 (f : Cochain1 R n) (a b c d : Fin n) :
    cobdry2 R K (cobdry1 R K f) a b c d = R.zero := by
  rw [cobdry2]
  split
  next h =>
    obtain ⟨x,y,z,w⟩ := K.tet_faces _ _ _ _ h
    simp only [cobdry1, x, y, z, w, if_true, aa, asu, az]
    ring
  · rfl

lemma smooth (g : Chain1 n) (f : Cochain0 R n) (α : Cochain1 R n)
    (h : ∀ a b, K.hasEdge a b = true →
      α a b = R.add (intCast R (g a b)) (cobdry0 R K f a b)) :
    HasCircularLift R K α f := by
  intro a b hab
  exact ⟨g a b, by rw [h a b hab, cobdry0, if_pos hab, asu, aa, add_sub_cancel_right]⟩

lemma constantPair (x : R.Carrier) :
    pair2 R sphereS2 (fun a _ _ => if a = 1 then x else R.zero) fundCycleS2 = x := by
  erw [fundPair]
  norm_num [az]

end OMA.Aux_mo_484065
open OMA.Aux_mo_484065 OMA.S_mo_484065

theorem OMA.solution : type_of% @OMA.S_mo_484065.main := by
  refine ⟨fun R _ K => ⟨dd0 R K, dd1 R K, dual0 R K, dual1 R K, dual2 R K⟩,
    fun R _ K => ⟨smooth R K, liftPeriod R K⟩,
    ⟨cycle, generator, fun R _ K => mapped R K, fun R _ K => period R K⟩,
    criterion, ?_, witness⟩
  intro R half hh hn
  let β : Cochain2 R 4 := fun a _ _ => if a = 1 then half else R.zero
  have hb : pair2 R sphereS2 β fundCycleS2 = half := constantPair R half
  have ne (m : ℤ) : intCast R m ≠ half := by
    intro e
    exact hn m (by rw [e, hh])
  refine ⟨β, fun _ _ _ _ => rfl, hb, ?_, ?_⟩
  · intro h
    obtain ⟨m, hm⟩ := (criterion R β).mp h
    exact ne m (hm.symm.trans hb)
  intro Φ hp ω hw
  obtain ⟨d, hd⟩ := mapped R sphereS2 Φ hp ω hw _ cycle
  rw [hd, hb]
  exact ne d
