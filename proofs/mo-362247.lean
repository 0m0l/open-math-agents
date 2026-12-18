import OMAStatements.S_mo_362247
import Mathlib
-- Credit: @pankajarm

namespace X211w2E
open OMA.S_mo_362247

theorem mul_mk {n k : Nat} {hn : 0 < n} (La Lb : List (Lattice k × Fin n)) (sa sb : Lattice k) :
    (⟨Quot.mk _ La, sa⟩ * ⟨Quot.mk _ Lb, sb⟩ : RestrictedWreath n k hn) =
      ⟨Quot.mk _ (La ++ Lb.map (fun p => (fun i => p.1 i + sa i, p.2))), fun i => sa i + sb i⟩ := rfl

theorem one_mk {n k : Nat} {hn : 0 < n} :
    (1 : RestrictedWreath n k hn) = ⟨Quot.mk _ [], fun _ => 0⟩ := rfl

theorem umul {n k : Nat} {hn : 0 < n} (a b : UnrestrictedWreath n k hn) :
    a * b = ⟨fun x => addMod hn (a.lamp x) (b.lamp (fun i => x i - a.shift i)),
          fun i => a.shift i + b.shift i⟩ := rfl

theorem uone {n k : Nat} {hn : 0 < n} :
    (1 : UnrestrictedWreath n k hn) = ⟨fun _ => ⟨0, hn⟩, fun _ => 0⟩ := rfl

def E {n : Nat} (a : Fin n) : ZMod n := (a.val : ZMod n)

theorem E_addMod {n : Nat} (hn : 0 < n) (a b : Fin n) : E (addMod hn a b) = E a + E b := by
  simp [E, addMod, ZMod.natCast_mod]

theorem E_zero {n : Nat} (hn : 0 < n) : E (⟨0, hn⟩ : Fin n) = 0 := by simp [E]

theorem E_inj {n : Nat} (a b : Fin n) (h : E a = E b) : a = b := by
  have hn : NeZero n := ⟨by have := a.isLt; omega⟩
  apply Fin.ext
  have := congrArg ZMod.val h
  simp only [E, ZMod.val_natCast] at this
  rwa [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at this

def evalZ {n k : Nat} (hn : 0 < n) (L : List (Lattice k × Fin n)) (x : Lattice k) : ZMod n :=
  E (evalList hn L x)

theorem evalZ_nil {n k : Nat} (hn : 0 < n) (x : Lattice k) : evalZ hn [] x = 0 := by
  simp [evalZ, evalList, E]

theorem evalZ_cons {n k : Nat} (hn : 0 < n) (y : Lattice k) (a : Fin n)
    (L : List (Lattice k × Fin n)) (x : Lattice k) :
    evalZ hn ((y, a) :: L) x = (if y = x then E a else 0) + evalZ hn L x := by
  simp only [evalZ, evalList]
  by_cases h : y = x
  · rw [if_pos (fun i => by rw [h]), if_pos h, E_addMod]
  · rw [if_neg (fun h' => h (funext h')), if_neg h, zero_add]

theorem evalZ_append {n k : Nat} (hn : 0 < n) (L₁ L₂ : List (Lattice k × Fin n)) (x : Lattice k) :
    evalZ hn (L₁ ++ L₂) x = evalZ hn L₁ x + evalZ hn L₂ x := by
  induction L₁ with
  | nil => simp [evalZ_nil]
  | cons p rest ih =>
    obtain ⟨y, a⟩ := p
    rw [List.cons_append, evalZ_cons, evalZ_cons, ih, add_assoc]

theorem evalZ_map {n k : Nat} (hn : 0 < n) (t : Lattice k) (L : List (Lattice k × Fin n)) (x : Lattice k) :
    evalZ hn (L.map fun p => (fun i => p.1 i + t i, p.2)) x = evalZ hn L (fun i => x i - t i) := by
  induction L with
  | nil => simp [evalZ_nil]
  | cons p rest ih =>
    obtain ⟨y, a⟩ := p
    rw [List.map_cons, evalZ_cons, evalZ_cons, ih]
    congr 1
    have : ((fun i => y i + t i) = x) ↔ (y = fun i => x i - t i) := by
      constructor
      · intro h; funext i; have := congrFun h i; omega
      · intro h; funext i; have := congrFun h i; omega
    by_cases h : y = fun i => x i - t i
    · rw [if_pos (this.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (this.mp h')), if_neg h]

def evalQ {n k : Nat} {hn : 0 < n} (q : DirectSumZn n k hn) (x : Lattice k) : ZMod n :=
  Quot.lift (fun L => evalZ hn L x) (fun _ _ h => by simp only [evalZ]; rw [h x]) q

theorem evalQ_mk {n k : Nat} {hn : 0 < n} (L : List (Lattice k × Fin n)) (x : Lattice k) :
    evalQ (Quot.mk (lampEquiv n k hn) L) x = evalZ hn L x := rfl

theorem rw_ext {n k : Nat} {hn : 0 < n} (a b : RestrictedWreath n k hn)
    (h1 : ∀ x, evalQ a.lamp x = evalQ b.lamp x) (h2 : a.shift = b.shift) : a = b := by
  obtain ⟨la, sa⟩ := a
  obtain ⟨lb, sb⟩ := b
  induction la using Quot.ind with | _ La =>
  induction lb using Quot.ind with | _ Lb =>
  simp only at h2
  subst h2
  congr 1
  apply Quot.sound
  intro x
  exact E_inj _ _ (h1 x)

theorem mul_eval {n k : Nat} {hn : 0 < n} (a b : RestrictedWreath n k hn) (x : Lattice k) :
    evalQ (a * b).lamp x = evalQ a.lamp x + evalQ b.lamp (fun i => x i - a.shift i) := by
  obtain ⟨la, sa⟩ := a
  obtain ⟨lb, sb⟩ := b
  induction la using Quot.ind with | _ La =>
  induction lb using Quot.ind with | _ Lb =>
  rw [mul_mk]
  simp only [evalQ_mk, evalZ_append, evalZ_map]

theorem mul_shift {n k : Nat} {hn : 0 < n} (a b : RestrictedWreath n k hn) :
    (a * b).shift = fun i => a.shift i + b.shift i := by
  obtain ⟨la, sa⟩ := a
  obtain ⟨lb, sb⟩ := b
  induction la using Quot.ind with | _ La =>
  induction lb using Quot.ind with | _ Lb =>
  rfl

theorem one_eval {n k : Nat} {hn : 0 < n} (x : Lattice k) :
    evalQ (1 : RestrictedWreath n k hn).lamp x = 0 := by
  rw [one_mk, evalQ_mk, evalZ_nil]

theorem one_shift {n k : Nat} {hn : 0 < n} :
    (1 : RestrictedWreath n k hn).shift = fun _ => 0 := rfl

theorem inv_shift {n k : Nat} {hn : 0 < n} (a : RestrictedWreath n k hn) :
    (a⁻¹).shift = fun i => -a.shift i := by
  have := congrArg RestrictedWreath.shift (inv_mul_cancel a)
  rw [mul_shift, one_shift] at this
  funext i
  have := congrFun this i
  omega

theorem inv_eval {n k : Nat} {hn : 0 < n} (a : RestrictedWreath n k hn) (x : Lattice k) :
    evalQ (a⁻¹).lamp x = -evalQ a.lamp (fun i => x i + a.shift i) := by
  have := congrArg (fun g => evalQ (RestrictedWreath.lamp g) x) (inv_mul_cancel a)
  simp only [mul_eval, one_eval, inv_shift] at this
  have e : (fun i => x i - -a.shift i) = (fun i => x i + a.shift i) := by
    funext i; omega
  rw [e] at this
  exact eq_neg_of_add_eq_zero_left this

def lampAt {n k : Nat} (hn : 0 < n) (y : Lattice k) (c : Fin n) : RestrictedWreath n k hn :=
  ⟨Quot.mk _ [(y, c)], fun _ => 0⟩

def sh {n k : Nat} (hn : 0 < n) (t : Lattice k) : RestrictedWreath n k hn :=
  ⟨Quot.mk _ [], t⟩

theorem lampAt_eval {n k : Nat} (hn : 0 < n) (y : Lattice k) (c : Fin n) (x : Lattice k) :
    evalQ (lampAt hn y c).lamp x = if y = x then E c else 0 := by
  simp [lampAt, evalQ_mk, evalZ_cons, evalZ_nil]

theorem sh_eval {n k : Nat} (hn : 0 < n) (t : Lattice k) (x : Lattice k) :
    evalQ (sh hn t).lamp x = 0 := by
  simp [sh, evalQ_mk, evalZ_nil]

theorem lowBound {n k : Nat} (hn : 0 < n) (i0 : Fin k) (L : List (Lattice k × Fin n)) :
    ∃ B : Int, ∀ x : Lattice k, x i0 < B → evalZ hn L x = 0 := by
  induction L with
  | nil => exact ⟨0, fun x _ => evalZ_nil hn x⟩
  | cons p rest ih =>
    obtain ⟨B, hB⟩ := ih
    obtain ⟨y, a⟩ := p
    refine ⟨min B (y i0), fun x hx => ?_⟩
    rw [evalZ_cons, hB x (lt_of_lt_of_le hx (min_le_left _ _))]
    have : y ≠ x := by
      intro h; rw [h] at hx; exact absurd hx (not_lt.mpr (min_le_right _ _))
    simp [this]

def e0 {k : Nat} : Lattice k := fun i => if i.1 = 0 then 1 else 0

theorem center_triv {n k : Nat} (hn : 2 ≤ n) (hk : 1 ≤ k) (hn0 : 0 < n)
    (z : RestrictedWreath n k hn0) (hz : ∀ g : RestrictedWreath n k hn0, z * g = g * z) : z = 1 := by
  haveI : Fact (1 < n) := ⟨by omega⟩
  let i0 : Fin k := ⟨0, by omega⟩
  have stepA : ∀ x, evalQ z.lamp x = evalQ z.lamp (fun i => x i - e0 i) := by
    intro x
    have := congrArg (fun g => evalQ (RestrictedWreath.lamp g) x) (hz (sh hn0 e0))
    simp only [mul_eval, sh_eval, add_zero, zero_add] at this
    rw [this]; rfl
  have stepC : ∀ (m : Nat) x, evalQ z.lamp x = evalQ z.lamp (fun i => x i - m * e0 i) := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [ih x, stepA]
      congr 1; funext i; push_cast; ring
  have hlamp : ∀ x, evalQ z.lamp x = 0 := by
    obtain ⟨lz, sz⟩ := z
    induction lz using Quot.ind with | _ Lz =>
    obtain ⟨B, hB⟩ := lowBound hn0 i0 Lz
    intro x
    rw [stepC (x i0 - B + 1).toNat x]
    apply hB
    simp only [e0, i0]
    simp only [if_true, mul_one]
    have := Int.self_le_toNat (x ⟨0, by omega⟩ - B + 1)
    omega
  have hshift : z.shift = fun _ => 0 := by
    let one : Fin n := ⟨1, by omega⟩
    have := congrArg (fun g => evalQ (RestrictedWreath.lamp g) z.shift) (hz (lampAt hn0 (fun _ => 0) one))
    simp only [mul_eval, lampAt_eval, hlamp, zero_add, add_zero] at this
    have e1 : (fun i => z.shift i - z.shift i) = fun _ => 0 := by funext i; omega
    rw [e1, if_pos rfl] at this
    by_contra hne
    rw [if_neg (fun h => hne h.symm)] at this
    have hE : E one = 1 := by simp [E, one]
    rw [hE] at this
    exact one_ne_zero this
  apply rw_ext
  · intro x; rw [hlamp, one_eval]
  · rw [hshift]; rfl

theorem comm_step {n k : Nat} {hn0 : 0 < n} (g : RestrictedWreath n k hn0) (hs : g.shift = fun _ => 0)
    (t : Lattice k) (x : Lattice k) :
    evalQ (g * sh hn0 t * g⁻¹ * (sh hn0 t)⁻¹).lamp x =
      evalQ g.lamp x - evalQ g.lamp (fun i => x i - t i) ∧
    (g * sh hn0 t * g⁻¹ * (sh hn0 t)⁻¹).shift = fun _ => 0 := by
  constructor
  · simp only [mul_eval, inv_eval, sh_eval, mul_shift, hs, neg_zero, add_zero]
    have hst : (sh hn0 t).shift = t := rfl
    rw [hst, sub_eq_add_neg]
    congr 2
    congr 1
    funext i; ring
  · simp only [mul_shift, inv_shift, hs]
    funext i
    show 0 + t i + -0 + -t i = 0
    ring

def gseq {n k : Nat} (hn0 : 0 < n) (one : Fin n) : Nat → RestrictedWreath n k hn0
  | 0 => lampAt hn0 (fun _ => 0) one
  | c + 1 => gseq hn0 one c * sh hn0 e0 * (gseq hn0 one c)⁻¹ * (sh hn0 e0)⁻¹

theorem gseq_lc {n k : Nat} (hn0 : 0 < n) (one : Fin n) (c : Nat) :
    LowerCentral c (gseq (k := k) hn0 one c) := by
  induction c with
  | zero => exact LowerCentral.base _
  | succ c ih => exact LowerCentral.comm ih _

theorem gseq_inv {n k : Nat} (hk : 1 ≤ k) (hn0 : 0 < n) (one : Fin n) (c : Nat) :
    (gseq (k := k) hn0 one c).shift = (fun _ => 0) ∧
    evalQ (gseq (k := k) hn0 one c).lamp (fun _ => 0) = E one ∧
    ∀ x : Lattice k, x ⟨0, by omega⟩ < 0 → evalQ (gseq (k := k) hn0 one c).lamp x = 0 := by
  induction c with
  | zero =>
    refine ⟨rfl, by simp [gseq, lampAt_eval], fun x hx => ?_⟩
    simp only [gseq, lampAt_eval]
    rw [if_neg]
    intro h; rw [← h] at hx; simp at hx
  | succ c ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have cs := comm_step (gseq (k := k) hn0 one c) h1 e0
    refine ⟨(cs (fun _ => 0)).2, ?_, fun x hx => ?_⟩
    · simp only [gseq]
      rw [(cs _).1, h2, h3, sub_zero]
      simp [e0]
    · simp only [gseq]
      rw [(cs _).1, h3 x hx, h3, sub_zero]
      simp [e0]; omega

theorem pow_lamp {n k : Nat} {hn0 : 0 < n} (one : Fin n) (m : Nat) :
    ((lampAt (k := k) hn0 (fun _ => 0) one) ^ m).shift = (fun _ => 0) ∧
    ∀ x, evalQ ((lampAt (k := k) hn0 (fun _ => 0) one) ^ m).lamp x =
      if (fun _ => 0) = x then (m : ZMod n) * E one else 0 := by
  induction m with
  | zero => exact ⟨rfl, fun x => by rw [pow_zero, one_eval]; split_ifs <;> simp⟩
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨?_, fun x => ?_⟩
    · rw [pow_succ, mul_shift, h1]; rfl
    · rw [pow_succ, mul_eval, h2, h1, lampAt_eval]
      have : (fun i => x i - (fun _ => (0 : Int)) i) = x := by funext i; simp
      rw [this]
      split_ifs <;> push_cast <;> ring

theorem part2 {n k : Nat} (hn : 2 ≤ n) (hk : 1 ≤ k) (hn0 : 0 < n) :
    ¬ IsNilpotentGroup (RestrictedWreath n k hn0) ∧
        ∃ a : RestrictedWreath n k hn0,
          a ^ n = 1 ∧ ∀ m : Nat, 0 < m → m < n → a ^ m ≠ 1 := by
  haveI : Fact (1 < n) := ⟨by omega⟩
  let one : Fin n := ⟨1, by omega⟩
  have hE : E one = 1 := by simp [E, one]
  constructor
  · rintro ⟨c, hc⟩
    have := hc _ (gseq_lc hn0 one c)
    have h2 := (gseq_inv hk hn0 one c).2.1
    rw [this, one_eval, hE] at h2
    exact zero_ne_one h2
  · refine ⟨lampAt hn0 (fun _ => 0) one, ?_, fun m hm hmn => ?_⟩
    · apply rw_ext
      · intro x
        rw [(pow_lamp one n).2, one_eval, ZMod.natCast_self, zero_mul]
        split_ifs <;> rfl
      · exact (pow_lamp one n).1
    · intro h
      have := (pow_lamp (k := k) (hn0 := hn0) one m).2 (fun _ => 0)
      rw [h, one_eval, if_pos rfl, hE, mul_one] at this
      have := (ZMod.natCast_eq_zero_iff m n).mp this.symm
      have := Nat.le_of_dvd hm this
      omega

theorem part3 {n k : Nat} (hk : 1 ≤ k) (hn0 : 0 < n) :
    ∃ c : Int → RestrictedWreath n k hn0,
        ∀ i j : Int,
          TwistedConj (MonoidHom.id (RestrictedWreath n k hn0)) (c i) (c j) → i = j := by
  refine ⟨fun i => sh hn0 (fun t => if t.1 = 0 then i else 0), fun i j ⟨g, hg⟩ => ?_⟩
  have := congrArg (fun x => RestrictedWreath.shift x ⟨0, by omega⟩) hg
  simp only [MonoidHom.id_apply, mul_shift, inv_shift] at this
  have e : ∀ t : Lattice k, (sh hn0 t).shift = t := fun _ => rfl
  rw [e, e] at this
  simp at this
  omega

def listSum {n k : Nat} (L : List (Lattice k × Fin n)) : ZMod n := (L.map fun p => E p.2).sum

theorem sumEval {n k : Nat} (hn : 0 < n) (L : List (Lattice k × Fin n)) (P : Finset (Lattice k))
    (hP : ∀ p ∈ L, p.1 ∈ P) : ∑ x ∈ P, evalZ hn L x = listSum L := by
  induction L with
  | nil => simp [evalZ_nil, listSum]
  | cons p rest ih =>
    obtain ⟨y, a⟩ := p
    simp only [evalZ_cons, Finset.sum_add_distrib]
    rw [ih (fun q hq => hP q (List.mem_cons_of_mem _ hq)), Finset.sum_ite_eq]
    rw [if_pos (hP _ List.mem_cons_self)]
    simp [listSum]

theorem listSum_inv {n k : Nat} (hn : 0 < n) (L₁ L₂ : List (Lattice k × Fin n))
    (h : lampEquiv n k hn L₁ L₂) : listSum L₁ = listSum L₂ := by
  classical
  let P : Finset (Lattice k) := (L₁.map Prod.fst).toFinset ∪ (L₂.map Prod.fst).toFinset
  rw [← sumEval hn L₁ P (fun p hp => by simp [P]; left; exact ⟨p.2, hp⟩),
    ← sumEval hn L₂ P (fun p hp => by simp [P]; right; exact ⟨p.2, hp⟩)]
  apply Finset.sum_congr rfl
  intro x _
  simp only [evalZ, h x]

def sig {n k : Nat} {hn : 0 < n} (g : RestrictedWreath n k hn) : ZMod n :=
  Quot.lift listSum (fun _ _ h => listSum_inv hn _ _ h) g.lamp

theorem sig_mul {n k : Nat} {hn : 0 < n} (a b : RestrictedWreath n k hn) : sig (a * b) = sig a + sig b := by
  obtain ⟨la, sa⟩ := a
  obtain ⟨lb, sb⟩ := b
  induction la using Quot.ind with | _ La =>
  induction lb using Quot.ind with | _ Lb =>
  rw [mul_mk]
  show listSum _ = listSum La + listSum Lb
  simp [listSum, List.map_append, List.sum_append, Function.comp_def]

theorem sig_one {n k : Nat} {hn : 0 < n} : sig (1 : RestrictedWreath n k hn) = 0 := by
  rw [one_mk]; rfl

theorem sig_inv {n k : Nat} {hn : 0 < n} (a : RestrictedWreath n k hn) : sig a⁻¹ = -sig a := by
  have := sig_mul a⁻¹ a
  rw [inv_mul_cancel, sig_one] at this
  exact eq_neg_of_add_eq_zero_left this.symm

theorem sig_lampAt {n k : Nat} (hn : 0 < n) (y : Lattice k) (c : Fin n) :
    sig (lampAt hn y c) = E c := by
  show listSum [(y, c)] = E c
  simp [listSum]

def toFin {n : Nat} (hn : 0 < n) (z : ZMod n) : Fin n :=
  ⟨@ZMod.val n z, @ZMod.val_lt n ⟨by omega⟩ z⟩

theorem E_toFin {n : Nat} (hn : 0 < n) (z : ZMod n) : E (toFin hn z) = z := by
  haveI : NeZero n := ⟨by omega⟩
  simp [E, toFin]

theorem toFin_E {n : Nat} (hn : 0 < n) (r : Fin n) : toFin hn (E r) = r := by
  haveI : NeZero n := ⟨by omega⟩
  apply Fin.ext
  simp [toFin, E, ZMod.val_natCast, Nat.mod_eq_of_lt r.isLt]

theorem lamp0_zero {n k : Nat} (hn : 0 < n) :
    lampAt (k := k) hn (fun _ => 0) (toFin hn 0) = 1 := by
  apply rw_ext
  · intro x; rw [lampAt_eval, one_eval, E_toFin]; split_ifs <;> rfl
  · rfl

def phiH {n k : Nat} (hn : 0 < n) : RestrictedWreath n k hn →* RestrictedWreath n k hn where
  toFun g := lampAt hn (fun _ => 0) (toFin hn (sig g))
  map_one' := by rw [sig_one, lamp0_zero]
  map_mul' a b := by
    apply rw_ext
    · intro x
      rw [mul_eval, lampAt_eval, lampAt_eval, lampAt_eval, E_toFin, E_toFin, E_toFin, sig_mul]
      have : (fun i => x i - (lampAt (k := k) hn (fun _ => 0) (toFin hn (sig a))).shift i) = x := by
        funext i; show x i - 0 = x i; ring
      rw [this]
      split_ifs <;> ring
    · rw [mul_shift]; funext i; show (0 : Int) = 0 + 0; ring

theorem part4 {n k : Nat} (hn0 : 0 < n) :
    ∃ (φ : RestrictedWreath n k hn0 →* RestrictedWreath n k hn0)
         (cls : RestrictedWreath n k hn0 → Fin n)
         (rep : Fin n → RestrictedWreath n k hn0),
        (∀ x y : RestrictedWreath n k hn0, TwistedConj φ x y ↔ cls x = cls y) ∧
        (∀ r : Fin n, cls (rep r) = r) := by
  have sphi : ∀ g, sig (phiH (k := k) hn0 g) = sig g := by
    intro g; show sig (lampAt _ _ _) = _; rw [sig_lampAt, E_toFin]
  refine ⟨phiH hn0, fun x => toFin hn0 (sig x), fun r => lampAt hn0 (fun _ => 0) r, fun x y => ?_,
    fun r => by simp only [sig_lampAt, toFin_E]⟩
  constructor
  · rintro ⟨g, rfl⟩
    show toFin hn0 (sig x) = toFin hn0 (sig (g * x * (phiH hn0 g)⁻¹))
    rw [sig_mul, sig_mul, sig_inv, sphi]
    congr 1; ring
  · intro h
    have hs : sig x = sig y := by
      have := congrArg E h
      rwa [E_toFin, E_toFin] at this
    refine ⟨y * x⁻¹, ?_⟩
    have h1 : phiH (k := k) hn0 (y * x⁻¹) = 1 := by
      show lampAt _ _ _ = 1
      rw [sig_mul, sig_inv, hs, add_neg_cancel, lamp0_zero]
    rw [h1, inv_one, mul_one, inv_mul_cancel_right]

theorem part5 {n k : Nat} (hn : 2 ≤ n) (hk : 1 ≤ k) (hn0 : 0 < n) :
    (∃ z : UnrestrictedWreath n k hn0,
          z ≠ 1 ∧ ∀ g : UnrestrictedWreath n k hn0, z * g = g * z) ∧
        ¬ ∃ e : RestrictedWreath n k hn0 →* UnrestrictedWreath n k hn0,
            Function.Bijective e := by
  let one : Fin n := ⟨1, by omega⟩
  have hz : ∃ z : UnrestrictedWreath n k hn0, z ≠ 1 ∧ ∀ g : UnrestrictedWreath n k hn0, z * g = g * z := by
    refine ⟨⟨fun _ => one, fun _ => 0⟩, fun h => ?_, fun g => ?_⟩
    · have := congrArg (fun u => UnrestrictedWreath.lamp u (fun _ => 0)) h
      rw [uone] at this
      have := congrArg Fin.val this
      simp [one] at this
    · rw [umul, umul]
      obtain ⟨gl, gs⟩ := g
      simp only [UnrestrictedWreath.mk.injEq]
      constructor
      · funext x
        have : (fun i => x i - (0 : Int)) = x := by funext i; ring
        simp only [this]
        apply Fin.ext
        simp [addMod, Nat.add_comm]
      · funext i; ring
  refine ⟨hz, ?_⟩
  rintro ⟨e, he⟩
  obtain ⟨z, hz1, hzc⟩ := hz
  obtain ⟨w, rfl⟩ := he.2 z
  apply hz1
  have hw : w = 1 := by
    apply center_triv hn hk hn0 w
    intro g
    apply he.1
    rw [map_mul, map_mul, hzc]
  rw [hw, map_one]

end X211w2E

theorem OMA.solution : type_of% @OMA.S_mo_362247.main := by
  intro n k hn hk hn0
  exact ⟨X211w2E.center_triv hn hk hn0, X211w2E.part2 hn hk hn0, X211w2E.part3 hk hn0,
    X211w2E.part4 hn0, X211w2E.part5 hn hk hn0⟩
