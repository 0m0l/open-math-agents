import OMAStatements.S_mo_352188
import Mathlib

namespace OMA.H352188
open OMA.S_mo_352188

variable {R : Type} [CommRing R]

lemma rel_equiv (I : RingIdeal R) : Equivalence (idealRel I) where
  refl x := by unfold idealRel; rw [sub_self]; exact I.zero_mem
  symm {x y} h := by unfold idealRel at *; rw [← neg_sub]; exact I.neg_mem h
  trans {x y z} h1 h2 := by
    unfold idealRel at *
    have := I.add_mem h1 h2
    rwa [sub_add_sub_cancel] at this

lemma qexact (I : RingIdeal R) {a b : R} (h : toQuot I a = toQuot I b) : I.mem (a - b) :=
  (rel_equiv I).eqvGen_iff.mp (Quot.eqvGen_exact h)

lemma mem_tr (I : RingIdeal R) {a b c : R} (h1 : I.mem (a - b)) (h2 : I.mem (b - c)) :
    I.mem (a - c) := (rel_equiv I).trans h1 h2

lemma mem_sy (I : RingIdeal R) {a b : R} (h : I.mem (a - b)) : I.mem (b - a) :=
  (rel_equiv I).symm h

lemma anti_le (F : IdealFiltration R) {j m : ℕ} (h : j ≤ m) (x : R)
    (hx : (F.ideal m).mem x) : (F.ideal j).mem x := by
  induction m, h using Nat.le_induction with
  | base => exact hx
  | succ m hjm ih => exact ih (F.antitone m x hx)

noncomputable def rep {F : IdealFiltration R} (x : InvLimit (filtrInvSystem F)) (n : ℕ) : R :=
  @Quot.out R (idealRel (F.ideal n)) (x.1 n)

lemma rep_spec {F : IdealFiltration R} (x : InvLimit (filtrInvSystem F)) (n : ℕ) :
    toQuot (F.ideal n) (rep x n) = x.1 n := Quot.out_eq _

lemma rep_step {F : IdealFiltration R} (x : InvLimit (filtrInvSystem F)) (n : ℕ) :
    (F.ideal n).mem (rep x (n+1) - rep x n) := by
  apply qexact
  rw [rep_spec]
  have e : filtrTrans F n (x.1 (n+1)) = x.1 n := x.2 n
  rw [← e, ← rep_spec x (n+1)]
  rfl

lemma rep_le {F : IdealFiltration R} (x : InvLimit (filtrInvSystem F)) {j m : ℕ} (h : j ≤ m) :
    (F.ideal j).mem (rep x m - rep x j) := by
  induction m, h using Nat.le_induction with
  | base => rw [sub_self]; exact (F.ideal j).zero_mem
  | succ m hjm ih => exact mem_tr _ (anti_le F hjm _ (rep_step x m)) ih

lemma cmp {F : IdealFiltration R} (x : InvLimit (filtrInvSystem F)) (J : RingIdeal R) (j m : ℕ)
    (hj : ∀ z, (F.ideal j).mem z → J.mem z) (hm : ∀ z, (F.ideal m).mem z → J.mem z) :
    J.mem (rep x j - rep x m) :=
  mem_tr J (mem_sy J (hj _ (rep_le x (le_max_left j m)))) (hm _ (rep_le x (le_max_right j m)))

noncomputable def fmap (M I : IdealFiltration R)
    (h : ∀ n, ∃ k, ∀ x, (M.ideal k).mem x → (I.ideal n).mem x)
    (x : InvLimit (filtrInvSystem M)) : InvLimit (filtrInvSystem I) :=
  ⟨fun n => toQuot (I.ideal n) (rep x (Classical.choose (h n))), fun n => by
    show toQuot (I.ideal n) (rep x (Classical.choose (h (n+1)))) =
      toQuot (I.ideal n) (rep x (Classical.choose (h n)))
    exact Quot.sound (cmp x _ _ _ (fun z hz => I.antitone n z (Classical.choose_spec (h (n+1)) z hz))
      (Classical.choose_spec (h n)))⟩

lemma round (M I : IdealFiltration R)
    (h1 : ∀ n, ∃ k, ∀ x, (M.ideal k).mem x → (I.ideal n).mem x)
    (h2 : ∀ n, ∃ k, ∀ x, (I.ideal k).mem x → (M.ideal n).mem x)
    (x : InvLimit (filtrInvSystem M)) : fmap I M h2 (fmap M I h1 x) = x := by
  apply Subtype.ext
  funext n
  show toQuot (M.ideal n) (rep (fmap M I h1 x) (Classical.choose (h2 n))) = x.1 n
  rw [← rep_spec x n]
  apply Quot.sound
  have hk' := Classical.choose_spec (h2 n)
  have e1 : (I.ideal (Classical.choose (h2 n))).mem (rep (fmap M I h1 x) (Classical.choose (h2 n))
      - rep x (Classical.choose (h1 (Classical.choose (h2 n))))) := by
    apply qexact
    rw [rep_spec]
    rfl
  exact mem_tr _ (hk' _ e1) (cmp x _ _ _
    (fun z hz => hk' z (Classical.choose_spec (h1 (Classical.choose (h2 n))) z hz)) (fun z hz => hz))

noncomputable def thread (S : InvSystem) (h : ∀ n y, ∃ z : S.obj (n + 1), S.trans n z = y)
    (y : S.obj 0) : ∀ m, S.obj m
  | 0 => y
  | m+1 => Classical.choose (h m (thread S h y m))

def shift (S : InvSystem) : InvSystem := ⟨fun k => S.obj (k+1), fun k => S.trans (k+1)⟩

theorem surj_proj : ∀ (n : ℕ) (S : InvSystem), (∀ n y, ∃ z : S.obj (n + 1), S.trans n z = y) →
    ∀ y : S.obj n, ∃ x : InvLimit S, invLimProj n x = y := by
  intro n
  induction n with
  | zero =>
    intro S h y
    exact ⟨⟨thread S h y, fun m => Classical.choose_spec (h m (thread S h y m))⟩, rfl⟩
  | succ n ih =>
    intro S h y
    obtain ⟨x', hx'⟩ := ih (shift S) (fun n y => h (n+1) y) y
    refine ⟨⟨fun k => match k with
      | 0 => S.trans 0 (x'.1 0)
      | k+1 => x'.1 k, fun k => match k with
      | 0 => rfl
      | k+1 => x'.2 k⟩, hx'⟩

end OMA.H352188

open OMA.S_mo_352188 OMA.H352188 in
theorem OMA.solution : type_of% @OMA.S_mo_352188.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro R _ M I ⟨h1, h2⟩
    exact ⟨fmap M I h1, fmap I M h2, round M I h1 h2, round I M h2 h1⟩
  · intro S
    constructor
    · intro hp n y
      obtain ⟨x, hx⟩ := hp n y
      exact ⟨x.1 (n+1), by rw [← hx]; exact x.2 n⟩
    · intro h n y
      exact surj_proj n S h y
  · intro hcon
    obtain ⟨x, hx⟩ := hcon true
    have h2 := x.2 0
    have h3 : (false : Bool) = true := h2.trans hx
    exact Bool.false_ne_true h3
  · intro A _ M S Φ hsurj htr n y
    obtain ⟨yh, hyh⟩ := surj_proj n S htr y
    obtain ⟨x, hx⟩ := hsurj yh
    exact ⟨x.1 n, by rw [← hyh, ← hx]; rfl⟩
  · intro KA A1 A0 KH H1 H0 _ _ _ _ _ _ iA qA iH qH a b c hqA hb hqH hc1 hc2
    constructor
    · intro hqs hex ha hc h
      obtain ⟨y, hy⟩ := hc (qH h)
      obtain ⟨x0, rfl⟩ := hqs y
      have : qH (b x0 - h) = 0 := by rw [hqH, ← hc2 x0, hy, sub_self]
      obtain ⟨k, hk⟩ := hex _ this
      obtain ⟨x1, rfl⟩ := ha k
      refine ⟨x0 - iA x1, ?_⟩
      rw [hb, hc1, hk, sub_sub_cancel]
    · intro hexA hinj hqi hbs hker k
      obtain ⟨x, hx⟩ := hbs (iH k)
      have hc0 : c (qA x) = 0 := by rw [hc2, hx, hqi k]
      obtain ⟨x', hx'0, hx'q⟩ := hker _ hc0
      have : qA (x - x') = 0 := by rw [hqA, hx'q, sub_self]
      obtain ⟨k', hk'⟩ := hexA _ this
      refine ⟨k', hinj _ _ ?_⟩
      rw [← hc1, hk', hb, hx, hx'0, sub_zero]
