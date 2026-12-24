import OMAStatements.S_mo_117371

open OMA.S_mo_117371

namespace OMA.P_mo_117371

theorem ack_mem_iff (x y : Nat) : ackermannStruct.mem x y ↔ Nat.testBit y x = true := by
  show (y / 2 ^ x) % 2 = 1 ↔ _
  rw [Nat.testBit_eq_decide_div_mod_eq]
  simp

theorem bits_exist (P : Nat → Prop) : ∀ N : Nat, ∃ s : Nat, ∀ x : Nat,
    Nat.testBit s x = true ↔ x < N ∧ P x := by
  intro N
  induction N with
  | zero => exact ⟨0, fun x => by simp⟩
  | succ N ih =>
    obtain ⟨s, hs⟩ := ih
    by_cases hP : P N
    · refine ⟨s ||| 2 ^ N, fun x => ?_⟩
      rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, hs]
      constructor
      · rintro (⟨h1, h2⟩ | h)
        · exact ⟨by omega, h2⟩
        · have : N = x := of_decide_eq_true h
          subst this; exact ⟨by omega, hP⟩
      · rintro ⟨h1, h2⟩
        by_cases hx : x = N
        · right; subst hx; simp
        · left; exact ⟨by omega, h2⟩
    · refine ⟨s, fun x => ?_⟩
      rw [hs]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩
        by_cases hx : x = N
        · subst hx; exact absurd h2 hP
        · exact ⟨by omega, h2⟩

theorem ack_sep (a : Nat) (P : Nat → Prop) : ∃ s : Nat, ∀ x : Nat,
    ackermannStruct.mem x s ↔ ackermannStruct.mem x a ∧ P x := by
  obtain ⟨s, hs⟩ := bits_exist (fun x => ackermannStruct.mem x a ∧ P x) a
  refine ⟨s, fun x => ?_⟩
  rw [ack_mem_iff, hs]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1, h2⟩
    rw [ack_mem_iff] at h1
    have hle : ¬ a < 2 ^ x := fun hlt => by
      rw [Nat.testBit_lt_two_pow hlt] at h1; exact Bool.false_ne_true h1
    have := @Nat.lt_two_pow_self x
    omega

section Logic
variable (T : TheorySystem)

theorem k_mp {A B : T.Sent} (h : T.Provable A) : T.Provable (T.imp B A) :=
  T.mp (T.k_ax A B) h

theorem s_mp {A B C : T.Sent} (h1 : T.Provable (T.imp A (T.imp B C)))
    (h2 : T.Provable (T.imp A B)) : T.Provable (T.imp A C) :=
  T.mp (T.mp (T.s_ax A B C) h1) h2

theorem comp {A B C : T.Sent} (h1 : T.Provable (T.imp A B))
    (h2 : T.Provable (T.imp B C)) : T.Provable (T.imp A C) :=
  s_mp T (k_mp T h2) h1

theorem b_comb (A B C : T.Sent) :
    T.Provable (T.imp (T.imp B C) (T.imp (T.imp A B) (T.imp A C))) :=
  comp T (T.k_ax (T.imp B C) A) (T.s_ax A B C)

theorem contra {A B C : T.Sent} (h : T.Provable (T.imp A B)) :
    T.Provable (T.imp (T.imp B C) (T.imp A C)) :=
  s_mp T (b_comb T A B C) (k_mp T h)

theorem godel2 (P : ProvabilityLogic T) (hc : T.Consistent) : ¬ T.Provable P.Con := by
  intro hcon
  obtain ⟨G, hG1, hG2⟩ := P.diag_neg_box
  -- ⊢ □G → □⊥
  have h2 : T.Provable (T.imp (P.Box G) (P.Box (T.imp (P.Box G) T.bot))) :=
    T.mp (P.hbl2 G (T.imp (P.Box G) T.bot)) (P.hbl1 hG1)
  have h3 : T.Provable (T.imp (P.Box G) (T.imp (P.Box (P.Box G)) (P.Box T.bot))) :=
    comp T h2 (P.hbl2 (P.Box G) T.bot)
  have h4 : T.Provable (T.imp (P.Box G) (P.Box T.bot)) := s_mp T h3 (P.hbl3 G)
  have h5 : T.Provable (T.imp P.Con (T.not (P.Box G))) := contra T h4
  have h6 : T.Provable G := T.mp (comp T h5 hG2) hcon
  exact hc (T.mp (T.mp hG1 h6) (P.hbl1 h6))

end Logic

theorem type_inj (n : Nat) : ∃ f : TypeStage n → TypeStage (n + 1), ∀ x y, f x = f y → x = y := by
  refine ⟨fun x => (fun y : TypeStage n => y = x : TypeStage n → Prop), fun x y h => ?_⟩
  have := congrFun h x
  have h2 : (x = x) = (x = y) := this
  exact h2 ▸ rfl

end OMA.P_mo_117371

open OMA.P_mo_117371 in
theorem OMA.solution : type_of% @OMA.S_mo_117371.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro M m n hmn h φ hφ
    exact h φ (Nat.le_trans hφ hmn)
  · intro M
    exact ⟨fun h n φ _ => h φ, fun h φ => h (levyRank φ) φ (Nat.le_refl _)⟩
  · intro M φ hD hS a env
    obtain ⟨s, hs⟩ := hS a env
    obtain ⟨d, hd⟩ := hD a s
    refine ⟨d, fun x => ?_⟩
    rw [hd, hs]
    show _ ↔ _ ∧ (Sat M (extendEnv x env) φ → False)
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 ⟨h1, h⟩⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 h.2⟩
  · intro M φ ψ hI hφ hψ a env
    obtain ⟨s, hs⟩ := hφ a env
    obtain ⟨t, ht⟩ := hψ a env
    obtain ⟨c, hc⟩ := hI s t
    refine ⟨c, fun x => ?_⟩
    rw [hc, hs, ht]
    show _ ↔ _ ∧ (Sat M (extendEnv x env) φ ∧ Sat M (extendEnv x env) ψ)
    constructor
    · rintro ⟨⟨h1, h2⟩, _, h3⟩; exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h1, h3⟩
  · intro φ ψ b hφ hψ
    unfold IsDelta0 at *
    simp [levyRank, hφ, hψ]
  · intro φ _ a env
    exact ack_sep a _
  · intro a b
    exact ack_sep a (fun x => ¬ ackermannStruct.mem x b)
  · intro a b
    exact ack_sep a (fun x => ackermannStruct.mem x b)
  · exact trivial
  · rintro (k | k) h
    · exact trivial
    · exact h
  · intro n; exact trivial
  · intro h; exact h (Sum.inr 0)
  · rintro (x | x) h
    · exact Nat.lt_irrefl x h
    · exact Nat.lt_irrefl x h
  · rintro (x | x) (y | y) (z | z) h1 h2 <;>
      simp only [NatStar.lt] at h1 h2 ⊢ <;> first | trivial | omega | exact h1.elim | exact h2.elim
  · rintro (x | x) (y | y) h1 h2 <;>
      simp only [NatStar.lt, NatStar.isStandard] at h1 h2 ⊢
  · intro T P hc
    exact godel2 T P hc
  · intro W hU
    have hcons : ∀ n : Nat, (W.level n).Consistent := fun n h => hU ⟨n, h⟩
    have hnot : ∀ n, ¬ W.Prov n (W.hbl n).Con := fun n =>
      godel2 _ (W.hbl n) (hcons n)
    refine ⟨hcons, fun n => ⟨W.step_con n, hnot n⟩,
      fun n => ⟨(W.hbl n).Con, ⟨n + 1, W.step_con n⟩, hnot n⟩,
      fun k => ⟨k + 1, W.step_con k⟩⟩
  · exact type_inj
  · rintro n ⟨f, hf⟩
    obtain ⟨x, hx⟩ := hf (fun y => ¬ f y y)
    have h' : f x x ↔ ¬ f x x := Iff.of_eq (congrFun hx x)
    have hn : ¬ f x x := fun hp => (h'.mp hp) hp
    exact hn (h'.mpr hn)
  · intro n
    induction n with
    | zero => exact ⟨fun x => x, fun _ _ h => h⟩
    | succ n ih =>
      obtain ⟨f, hf⟩ := ih
      obtain ⟨g, hg⟩ := type_inj (n + 1)
      exact ⟨fun x => g (f x), fun x y h => hf x y (hg _ _ h)⟩
  · intro W wfSent baseWF hbase
    refine ⟨fun m n hmn R h => W.mono hmn h, fun n => ⟨fun R h => W.mono (Nat.zero_le n) (hbase R h),
      fun R h => ⟨n, h⟩⟩, fun R h => ⟨0, hbase R h⟩⟩
