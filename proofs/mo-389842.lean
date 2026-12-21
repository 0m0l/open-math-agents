import OMAStatements.S_mo_389842
import Mathlib

-- Problem: mo-389842
-- Upstream: https://mathoverflow.net/questions/389842
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_389842
namespace OMA.Aux_mo_389842

variable {M N : Poset}

def Agree (M N : Poset) (k : ℕ) (u : ℕ → M.D) (v : ℕ → N.D) :=
  ∀ p, ClosedAt k p → (Sat M u p ↔ Sat N v p)

theorem flipA {k u v} (h : Agree M N k u v) : Agree N M k v u :=
  fun p hp => (h p hp).symm

theorem extendA {k u v} (h : Agree M N k u v) (hn : IsCountable N.D) (x : M.D) :
    ∃ y, Agree M N (k+1) (consEnv x u) (consEnv y v) := by
  obtain ⟨e, he⟩ := hn
  by_contra bad
  have sep (n : ℕ) : ∃ p, ClosedAt (k+1) p ∧ Sat M (consEnv x u) p ∧
      ¬ Sat N (consEnv (e n) v) p := by
    have hh : ¬ Agree M N (k+1) (consEnv x u) (consEnv (e n) v) :=
      fun a => bad ⟨_, a⟩
    unfold Agree at hh
    push Not at hh
    obtain ⟨p, hp, hd⟩ := hh
    rcases hd with hd | ⟨hm, b⟩
    · exact ⟨p, hp, hd⟩
    · exact ⟨.imp p .bot, ⟨hp, trivial⟩, hm, fun g => g b⟩
  choose f hf ht hf' using sep
  have hn' : Sat N v (.all (.imp (.bigConj f) .bot)) := by
    intro y hy
    obtain ⟨n, rfl⟩ := he y
    exact hf' n (hy n)
  exact (h (.all (.imp (.bigConj f) .bot)) ⟨hf, trivial⟩).mpr hn' x ht

structure Stage (M N : Poset) where
  k : ℕ
  u : ℕ → M.D
  v : ℕ → N.D
  ok : Agree M N k u v

def pairs (s : Stage M N) (x : M.D) (y : N.D) :=
  ∃ i, i < s.k ∧ s.u i = x ∧ s.v i = y

theorem step (hm : IsCountable M.D) (hn : IsCountable N.D)
    (s : Stage M N) (x : M.D) (y : N.D) :
    ∃ t : Stage M N, (∀ a b, pairs s a b → pairs t a b) ∧
      (∃ b, pairs t x b) ∧ ∃ a, pairs t a y := by
  obtain ⟨b, hb⟩ := extendA s.ok hn x
  obtain ⟨a, ha⟩ := extendA (flipA hb) hm y
  refine ⟨⟨_, _, _, flipA ha⟩, ?_, ⟨b, 1, by dsimp; omega, rfl, rfl⟩,
    ⟨a, 0, Nat.zero_lt_succ _, rfl, rfl⟩⟩
  rintro _ _ ⟨i, hi, rfl, rfl⟩
  exact ⟨i+2, Nat.succ_lt_succ (Nat.succ_lt_succ hi), rfl, rfl⟩

theorem scott (M N : Poset) (hm : IsCountable M.D) (hn : IsCountable N.D)
    (h : PosetElemEquiv M N) : Nonempty (PosetIso M N) := by
  choose nextT inc leftT rightT using step hm hn
  obtain ⟨e, he⟩ := hm
  obtain ⟨f, hf⟩ := hn
  let seq : ℕ → Stage M N := Nat.rec ⟨0, e, f, fun p hp => h p hp e f⟩
    (fun n s => nextT s (e n) (f n))
  have mono {i j : ℕ} (hij : i ≤ j) {a b} (ha : pairs (seq i) a b) :
      pairs (seq j) a b := by
    induction hij with
    | refl => exact ha
    | step _ ih => exact inc _ _ _ a b ih
  let R (a : M.D) (b : N.D) := ∃ i, pairs (seq i) a b
  have compat {a b c d} (hab : R a b) (hcd : R c d) : M.le a c ↔ N.le b d := by
    obtain ⟨i, hi⟩ := hab
    obtain ⟨j, hj⟩ := hcd
    obtain ⟨m, hm, rfl, rfl⟩ := mono (le_max_left i j) hi
    obtain ⟨n, hn, rfl, rfl⟩ := mono (le_max_right i j) hj
    exact (seq (max i j)).ok (.le m n) ⟨hm, hn⟩
  have l (a) : ∃ b, R a b := by
    obtain ⟨i, rfl⟩ := he a
    obtain ⟨b, hb⟩ := leftT (seq i) (e i) (f i)
    exact ⟨b, i+1, hb⟩
  have r (b) : ∃ a, R a b := by
    obtain ⟨i, rfl⟩ := hf b
    obtain ⟨a, ha⟩ := rightT (seq i) (e i) (f i)
    exact ⟨a, i+1, ha⟩
  choose F hF using l
  choose G hG using r
  exact ⟨⟨F, G, fun a => M.le_antisymm _ _
    ((compat (hG _) (hF a)).mpr (N.le_refl _)) ((compat (hF a) (hG _)).mpr (N.le_refl _)),
    fun b => N.le_antisymm _ _ ((compat (hF _) (hG b)).mp (M.le_refl _))
      ((compat (hG b) (hF _)).mp (M.le_refl _)), fun a c => compat (hF a) (hF c)⟩⟩

theorem closedSat (P : Poset) (p : PosetInfFormula) (k : ℕ) (hp : ClosedAt k p)
    (u v : ℕ → P.D) (hu : ∀ i, i < k → u i = v i) : Sat P u p ↔ Sat P v p := by
  induction p generalizing k u v with
  | eq i j | le i j =>
    simp only [ClosedAt] at hp
    simp only [Sat, hu i hp.1, hu j hp.2]
  | bot => rfl
  | imp _ _ ih jh =>
    exact imp_congr (ih k hp.1 u v hu) (jh k hp.2 u v hu)
  | bigConj _ ih => exact forall_congr' fun n => ih n k (hp n) u v hu
  | all _ ih =>
    simp only [Sat]
    refine forall_congr' fun x => ih (k+1) hp _ _ ?_
    rintro (_|i) hi
    · rfl
    · exact hu i (Nat.lt_of_succ_lt_succ hi)

theorem bridge (P : Poset) (a : P.D) (p : PosetInfFormula)
    (u : ℕ → (lowerConePoset P a).D) :
    Sat (lowerConePoset P a) u p ↔ PSat P a (fun i => (u i).val) (relativize p) := by
  induction p generalizing u with
  | eq i j => exact Subtype.ext_iff
  | le | bot => rfl
  | imp _ _ ih jh => exact imp_congr (ih u) (jh u)
  | bigConj _ ih => exact forall_congr' fun n => ih n u
  | all q ih =>
    have aux (x : (lowerConePoset P a).D) :
        Sat (lowerConePoset P a) (consEnv x u) q ↔
        PSat P a (consEnv x.val (fun i => (u i).val)) (relativize q) := by
      rw [ih]
      have he : (fun i => (consEnv x u i).val) = consEnv x.val (fun i => (u i).val) := by
        funext i
        cases i <;> rfl
      rw [he]
    exact ⟨fun h x hx => (aux ⟨x, hx⟩).mp (h _), fun h x => (aux x).mpr (h x.val x.property)⟩

theorem cones (P : Poset) (c : P.D)
    (hc : ∀ a : P.D, IsCountable (lowerConePoset P a).D)
    (hs : IsStrongConeBase P c) (d : P.D) (hd : P.le c d) :
    Nonempty (PosetIso (lowerConePoset P c) (lowerConePoset P d)) := by
  apply scott _ _ (hc c) (hc d)
  intro p hp u v
  let top (a : P.D) : ℕ → (lowerConePoset P a).D := fun _ => ⟨a, P.le_refl a⟩
  rw [closedSat _ p 0 hp u (top c) (by intros; omega),
      closedSat _ p 0 hp v (top d) (by intros; omega), bridge, bridge]
  exact hs d hd _

theorem obstruction (P : Poset) (hc : ∀ a : P.D, IsCountable (lowerConePoset P a).D)
    (h : ∀ c : P.D, ∃ d : P.D, P.le c d ∧
      ¬ Nonempty (PosetIso (lowerConePoset P c) (lowerConePoset P d))) :
    ¬ ∃ c : P.D, IsStrongConeBase P c := by
  rintro ⟨c, hs⟩
  obtain ⟨d, hd, bad⟩ := h c
  exact bad (cones P c hc hs d hd)

def finCone (a : ℕ) : (lowerConePoset natPoset a).D ≃ Fin (a+1) where
  toFun x := ⟨x.val, Nat.lt_succ_of_le x.property⟩
  invFun x := ⟨x.val, Nat.le_of_lt_succ x.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem countNat (a : ℕ) : IsCountable (lowerConePoset natPoset a).D := by
  refine ⟨fun n => ⟨Nat.min n a, Nat.min_le_right n a⟩, fun x => ⟨x.val, ?_⟩⟩
  exact Subtype.ext (Nat.min_eq_left x.property)

end OMA.Aux_mo_389842
open OMA.Aux_mo_389842

theorem OMA.solution : type_of% @OMA.S_mo_389842.main := by
  refine ⟨?_, ?_, fun P a p => bridge P a p (fun _ => ⟨a, P.le_refl a⟩),
    scott, cones, obstruction, ?_, countNat, obstruction natPoset countNat ?_⟩
  · intro P S h
    unfold InMartinFilter at h
    choose f hf using h
    exact ⟨P.cbound f, fun d hd n => hf n d (P.base.le_trans _ _ _ (P.le_cbound f n) hd)⟩
  · intro P A h
    let T (n : ℕ) (x : P.base.D) := PSat P.base x (fun _ => x) (A n)
    have aux (n) : ∃ b, ∀ x y, P.base.le b x → P.base.le b y → (T n x ↔ T n y) := by
      rcases h n with ⟨b, hb⟩ | ⟨b, hb⟩
      · exact ⟨b, fun x y hx hy => iff_of_true (hb x hx) (hb y hy)⟩
      · exact ⟨b, fun x y hx hy => iff_of_false (hb x hx) (hb y hy)⟩
    choose f hf using aux
    exact ⟨P.cbound f, fun d hd n => hf n _ _ (P.le_cbound f n)
      (P.base.le_trans _ _ _ (P.le_cbound f n) hd)⟩
  · exact ⟨fun _ h => False.elim h, fun h => h 0 rfl⟩
  · intro c
    change ℕ at c
    refine ⟨Nat.succ c, Nat.le_succ c, ?_⟩
    rintro ⟨i⟩
    let e : (lowerConePoset natPoset c).D ≃ (lowerConePoset natPoset (Nat.succ c)).D :=
      ⟨i.toFun, i.invFun, i.left_inv, i.right_inv⟩
    have hh := Fintype.card_congr ((finCone c).symm.trans (e.trans (finCone (c+1))))
    simp at hh
