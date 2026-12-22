import OMAStatements.S_mo_304437
import Mathlib

-- Problem: mo-304437
-- Upstream: https://mathoverflow.net/questions/304437
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_304437
namespace OMA.Aux_mo_304437
variable {n : Nat}

lemma sr (m : Nat) (f : Nat → Int) :
    sumRange m f = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp [sumRange]
  | succ m ih => rw [sumRange, ih, Finset.sum_range_succ]

noncomputable def cut (n : Nat) (p : PowerSeries Int) : ChowPn n :=
  fun k => PowerSeries.coeff k.val p

lemma liftC (f : ChowPn n) : ∃ p, f = cut n p := by
  refine ⟨PowerSeries.mk (coeffOrZero f), ?_⟩
  funext k
  simp [cut, coeffOrZero, Nat.le_of_lt_succ k.isLt]

lemma cm (p q : PowerSeries Int) :
    chowMul (cut n p) (cut n q) = cut n (p * q) := by
  funext k
  unfold chowMul
  rw [sr, cut, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i p * PowerSeries.coeff j q)]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_range] at hi
  simp [coeffOrZero, cut, show i ≤ n by omega, show k.val - i ≤ n by omega]

lemma comm (f g : ChowPn n) : chowMul f g = chowMul g f := by
  obtain ⟨p, rfl⟩ := liftC f
  obtain ⟨q, rfl⟩ := liftC g
  rw [cm, cm, mul_comm]

lemma assoc (f g h : ChowPn n) :
    chowMul (chowMul f g) h = chowMul f (chowMul g h) := by
  obtain ⟨p, rfl⟩ := liftC f
  obtain ⟨q, rfl⟩ := liftC g
  obtain ⟨r, rfl⟩ := liftC h
  simp only [cm, mul_assoc]

lemma ident (f : ChowPn n) : chowMul f (chowOne n) = f := by
  obtain ⟨p, rfl⟩ := liftC f
  have e : chowOne n = cut n 1 := by funext k; simp [cut, chowOne, PowerSeries.coeff_one]
  rw [e, cm, mul_one]

lemma sb (m : Nat) (f : Nat → Int) :
    sumRange m f = sumBelow m (fun j _ => f j) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sumRange, sumBelow, ih]

lemma inv (c : ChowPn n) (hc : IsUnitChern c) :
    chowMul c (chowInv n c) = chowOne n := by
  rw [comm]
  unfold IsUnitChern at hc
  funext ⟨k,hk⟩
  cases k with
  | zero => simp [chowMul, sumRange, coeffOrZero, chowInv, chowInvCoeff, chowOne]; exact hc
  | succ k =>
    change sumRange (k + 1 + 1) (fun i => coeffOrZero (chowInv n c) i *
      coeffOrZero c (k + 1 - i)) = 0
    rw [sumRange]
    have eq : sumRange (k+1) (fun i => coeffOrZero (chowInv n c) i *
        coeffOrZero c (k+1-i)) =
        sumRange (k+1) (fun i => coeffOrZero c (k+1-i) * chowInvCoeff n c i) := by
      rw [sr, sr]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.mem_range] at hi
      simp [coeffOrZero, show i ≤ n by omega, chowInv, mul_comm]
    rw [eq, sb]
    simp only [Nat.sub_self, coeffOrZero, dif_pos (show k+1 ≤ n by omega),
      dif_pos (Nat.zero_le n), chowInv, hc, mul_one]
    rw [chowInvCoeff]
    exact add_neg_cancel _

lemma cancel (c f : ChowPn n) (hc : IsUnitChern c) :
    chowMul (chowMul c f) (chowInv n c) = f := by
  rw [comm c f, assoc, inv c hc, ident]

lemma lineStep (d : Int) (f : ChowPn n) (k : Nat) (hk : k+1 < n+1) :
    chowMul (chowLine n d) f ⟨k+1,hk⟩ =
      d * f ⟨k,by omega⟩ + f ⟨k+1,hk⟩ := by
  unfold chowMul
  rw [sr]
  change (∑ i ∈ Finset.range (k+1+1), coeffOrZero (chowLine n d) i *
    coeffOrZero f (k+1-i)) = _
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hz : ∀ i, coeffOrZero (chowLine n d) (i+1+1) = 0 := by
    intro i
    unfold coeffOrZero
    split <;> simp [chowLine]
  simp only [hz, zero_mul, Finset.sum_const_zero, zero_add]
  simp [coeffOrZero, chowLine, show 1 ≤ n by omega, show k ≤ n by omega,
    show k+1 ≤ n by omega]

def ans (n : Nat) : ChowPn n := fun i =>
  if i.val = 0 then 1 else if i.val = 1 then 0 else ↑(2 ^ (i.val - 2) : Nat)

lemma formula (n : Nat) :
    chowMul (chowMul (chowLine n (-1)) (chowLine n (-1)))
      (chowInv n (chowLine n (-2))) = ans n := by
  have e : chowMul (chowLine n (-1)) (chowLine n (-1)) =
      chowMul (chowLine n (-2)) (ans n) := by
    funext ⟨k,hk⟩
    cases k with
    | zero => simp [chowMul, sumRange, coeffOrZero, chowLine, ans]
    | succ k =>
      rw [lineStep, lineStep]
      match k with
      | 0 => norm_num [chowLine, ans]
      | 1 => norm_num [chowLine, ans]
      | j+2 =>
        simp [chowLine, ans, pow_succ]
        ring
  rw [e, cancel _ _ (by rfl)]

variable {S : Type} {X : S → S → S → Prop} {L : S → Prop}
lemma resolves (c : S → ChowPn n) (u : ∀ F, IsUnitChern (c F))
    (w : ∀ A B C, X A B C → c B = chowMul (c A) (c C))
    (F : S) (r : List S) (h : HasRes X L F r) : c F = altChern c r := by
  induction h with
  | single hE =>
    have e := inv (chowOne n) (by rfl)
    rw [comm, ident] at e
    rw [altChern, altChern, e, ident]
  | step hE hx hr ih =>
    rw [altChern, ← ih, w _ _ _ hx, cancel _ _ (u _)]

lemma unique (c b : S → ChowPn n) (u : ∀ F, IsUnitChern (c F))
    (v : ∀ F, IsUnitChern (b F))
    (w : ∀ A B C, X A B C → c B = chowMul (c A) (c C))
    (z : ∀ A B C, X A B C → b B = chowMul (b A) (b C))
    (a : ∀ E, L E → c E = b E)
    (F : S) (r : List S) (h : HasRes X L F r) : c F = b F := by
  rw [resolves c u w F r h, resolves b v z F r h]
  induction h with
  | single he => rw [altChern, altChern, altChern, altChern, a _ he]
  | step he _ _ ih => rw [altChern, altChern, a _ he, ih]

lemma lines {line : Int → S} (c : S → ChowPn n)
    (w : ∀ A B C, X A B C → c B = chowMul (c A) (c C))
    (a : ∀ d, c (line d) = chowLine n d)
    (E : S) (ds : List Int) (h : IsLineSum X line E ds) : c E = prodLine n ds := by
  induction h with
  | single d => rw [a, prodLine, prodLine, ident]
  | cons hx _ ih => rw [w _ _ _ hx, a, ih, prodLine]
end OMA.Aux_mo_304437

open OMA.Aux_mo_304437

theorem OMA.solution : type_of% @OMA.S_mo_304437.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨comm, assoc, ident, ?_, ?_⟩
    · intro f g hf hg
      change f 0 = 1 at hf
      change g 0 = 1 at hg
      simp [IsUnitChern, chowMul, sumRange, coeffOrZero, hf, hg]
    · intro c hc
      refine ⟨?_, inv c hc, ?_⟩
      · simp [IsUnitChern, chowInv, chowInvCoeff]
      · intro d hd
        have e := cancel c d hc
        rw [hd, comm, ident] at e
        exact e.symm
  · intro n S X L
    refine ⟨resolves, unique, ?_⟩
    intro c u w F r s hr hs
    exact (resolves c u w F r hr).symm.trans (resolves c u w F s hs)
  · intro n S X line c u w a
    refine ⟨lines c w a, ?_⟩
    intro b v z t F r h
    apply unique c b u v w z _ F r h
    rintro E ⟨ds, he⟩
    exact (lines c w a E ds he).trans (lines b z t E ds he).symm
  · intro n
    dsimp only
    rw [formula]
    intro k
    refine ⟨?_, ?_, ?_⟩
    · intro h
      simp [ans, h]
    · intro h
      simp [ans, h]
    · intro h
      simp [ans, show k.val ≠ 0 by omega, show k.val ≠ 1 by omega]
