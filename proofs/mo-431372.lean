import OMAStatements.S_mo_431372
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_431372
universe u
variable {M : SetStruct.{u}}

theorem h_neg (φ : Formula) (ρ) : Holds M φ.neg ρ ↔ ¬ Holds M φ ρ := Iff.rfl
theorem h_or (φ ψ : Formula) (ρ) : Holds M (φ.or ψ) ρ ↔ (Holds M φ ρ ∨ Holds M ψ ρ) := by
  simp only [Formula.or, Formula.neg, Holds]; tauto
theorem h_and (φ ψ : Formula) (ρ) : Holds M (φ.and ψ) ρ ↔ (Holds M φ ρ ∧ Holds M ψ ρ) := by
  simp only [Formula.and, Formula.neg, Holds]; tauto
theorem h_iff (φ ψ : Formula) (ρ) : Holds M (φ.iff ψ) ρ ↔ (Holds M φ ρ ↔ Holds M ψ ρ) := by
  simp only [Formula.iff, h_and, Holds]; tauto
theorem h_ex (φ : Formula) (ρ) : Holds M φ.ex ρ ↔ ∃ x, Holds M φ (consEnv x ρ) := by
  simp only [Formula.ex, Formula.neg, Holds]
  constructor
  · intro h; by_contra h'; exact h fun x hx => h' ⟨x, hx⟩
  · rintro ⟨x, hx⟩ h; exact h x hx

theorem b_refl (x : M.Dom) : Bisim M x x :=
  ⟨Eq, fun _ _ h => h ▸ ⟨fun u hu => ⟨u, hu, rfl⟩, fun v hv => ⟨v, hv, rfl⟩⟩, rfl⟩
theorem b_symm {x y : M.Dom} : Bisim M x y → Bisim M y x := fun ⟨R, hR, h⟩ =>
  ⟨fun p q => R q p, fun p q hpq => ⟨(hR q p hpq).2, (hR q p hpq).1⟩, h⟩
theorem b_fwd {x y u : M.Dom} : Bisim M x y → M.mem u x → ∃ v, M.mem v y ∧ Bisim M u v :=
  fun ⟨R, hR, h⟩ hu => let ⟨v, hv, h'⟩ := (hR x y h).1 u hu; ⟨v, hv, R, hR, h'⟩
theorem b_mk {x y : M.Dom} (h1 : ∀ u, M.mem u x → ∃ v, M.mem v y ∧ Bisim M u v)
    (h2 : ∀ v, M.mem v y → ∃ u, M.mem u x ∧ Bisim M u v) : Bisim M x y := by
  refine ⟨fun a b => (a = x ∧ b = y) ∨ Bisim M a b, ?_, Or.inl ⟨rfl, rfl⟩⟩
  rintro a b (⟨rfl, rfl⟩ | h)
  · exact ⟨fun u hu => let ⟨v, hv, h⟩ := h1 u hu; ⟨v, hv, Or.inr h⟩,
      fun u hu => let ⟨v, hv, h⟩ := h2 u hu; ⟨v, hv, Or.inr h⟩⟩
  · exact ⟨fun u hu => let ⟨v, hv, h⟩ := b_fwd h hu; ⟨v, hv, Or.inr h⟩,
      fun u hu => let ⟨v, hv, h⟩ := b_fwd (b_symm h) hu; ⟨v, hv, Or.inr (b_symm h)⟩⟩
theorem b_coext {x y : M.Dom} (h : Coext M x y) : Bisim M x y :=
  b_mk (fun u hu => ⟨u, (h u).1 hu, b_refl u⟩) (fun u hu => ⟨u, (h u).2 hu, b_refl u⟩)

theorem lc_iff (x : M.Dom) : LeastClass M x ↔ IsSet M x ∧ ∀ y, M.mem y x → LeastClass M y :=
  ⟨fun h => by cases h with | intro _ a b => exact ⟨a, b⟩, fun h => .intro x h.1 h.2⟩
theorem lc_mem {x y : M.Dom} (h : LeastClass M x) (hy : M.mem y x) : LeastClass M y :=
  ((lc_iff x).1 h).2 y hy
theorem lc_ind (C : M.Dom → Prop) (hC : ∀ x, IsSet M x → (∀ y, M.mem y x → C y) → C x)
    (x) (h : LeastClass M x) : C x := by
  induction h with
  | intro x a b ih => exact hC x a ih

def cl (x : M.Dom) (h : LeastClass M x) : (ScottQuot M).Dom := Quotient.mk (bisimSetoid M) ⟨x, h⟩
theorem cl_ex (a : (ScottQuot M).Dom) : ∃ x h, a = cl (M := M) x h := by
  obtain ⟨⟨x, h⟩, rfl⟩ := Quotient.exists_rep a
  exact ⟨x, h, rfl⟩
theorem cl_mem {x y : M.Dom} (hx hy) :
    (ScottQuot M).mem (cl x hx) (cl y hy) ↔ ∃ u, M.mem u y ∧ Bisim M u x := Iff.rfl
theorem cl_eq {x y : M.Dom} (hx hy) : cl (M := M) x hx = cl y hy ↔ Bisim M x y :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem q_ext (a b : (ScottQuot M).Dom) (h : Coext (ScottQuot M) a b) : a = b := by
  obtain ⟨x, hx, rfl⟩ := cl_ex a
  obtain ⟨y, hy, rfl⟩ := cl_ex b
  refine (cl_eq _ _).2 (b_mk (fun u hu => ?_) (fun u hu => ?_))
  · obtain ⟨v, hv, h'⟩ := (h (cl u (lc_mem hx hu))).1 ⟨u, hu, b_refl u⟩
    exact ⟨v, hv, b_symm h'⟩
  · exact (h (cl u (lc_mem hy hu))).2 ⟨u, hu, b_refl u⟩

theorem q_wf : WellFounded (ScottQuot M).mem := by
  refine ⟨fun a => ?_⟩
  obtain ⟨x, hx, rfl⟩ := cl_ex a
  induction hx with
  | intro x a b ih =>
    refine ⟨_, fun z hz => ?_⟩
    obtain ⟨w, hw, rfl⟩ := cl_ex z
    obtain ⟨u, hu, h⟩ := hz
    rw [← (cl_eq (b u hu) hw).2 h]
    exact ih u hu

theorem q_reg (ρ) : Holds (ScottQuot M) axiomRegularity ρ := by
  simp only [axiomRegularity, h_ex, h_and, h_neg, Holds, consEnv]
  rintro a ⟨x, hx⟩
  obtain ⟨m, hm, h⟩ := q_wf.has_min {z | (ScottQuot M).mem z a} ⟨x, hx⟩
  exact ⟨m, hm, fun z hz hza => h z hza hz⟩

theorem st_empty (h : SatisfiesST M) : ∃ e, IsSet M e ∧ ∀ x, ¬ M.mem x e := by
  obtain ⟨I, hI, -⟩ := h.strongInfinity
  obtain ⟨r, hr, h'⟩ := h.extentReplacement .bot (fun _ => I) I hI (fun _ _ _ h => h.elim)
  exact ⟨r, hr, fun x hx => let ⟨_, _, h⟩ := (h' x).1 hx; h⟩

theorem st_single (h : SatisfiesST M) (x : M.Dom) :
    ∃ r, IsSet M r ∧ ∀ y, M.mem y r ↔ Coext M y x := by
  obtain ⟨e, he, he'⟩ := st_empty h
  obtain ⟨p, hp, hp'⟩ := h.powerSet e he
  have key : ∀ y z, Holds M (.all (.iff (.mem 0 1) (.mem 0 3))) (consEnv y (consEnv z fun _ => x))
      ↔ Coext M y x := by
    intro y z; simp only [h_iff, Holds, consEnv]; rfl
  obtain ⟨r, hr, h'⟩ := h.extentReplacement (.all (.iff (.mem 0 1) (.mem 0 3))) (fun _ => x) p hp
    (fun a b c h1 h2 z => (((key _ _).1 h1) z).trans (((key _ _).1 h2) z).symm)
  refine ⟨r, hr, fun y => (h' y).trans ⟨fun ⟨_, _, h⟩ => (key _ _).1 h, fun h =>
    ⟨e, (hp' e).2 ⟨he, fun _ h => h⟩, (key _ _).2 h⟩⟩⟩

theorem q_pair (h : SatisfiesST M) (a b : (ScottQuot M).Dom) :
    ∃ p, ∀ x, (ScottQuot M).mem x p ↔ x = a ∨ x = b := by
  obtain ⟨x, hx, rfl⟩ := cl_ex a
  obtain ⟨y, hy, rfl⟩ := cl_ex b
  obtain ⟨r, hr, hr'⟩ := st_single h x
  obtain ⟨s, hs, hs'⟩ := st_single h y
  obtain ⟨p, hp, hp'⟩ := h.finiteUnion r s hr hs
  have hc : ∀ {v w}, LeastClass M w → M.mem v p → Coext M v w → LeastClass M v :=
    fun hw hv hvw => .intro _ ⟨p, hv⟩ fun z hz => lc_mem hw ((hvw z).1 hz)
  have hP : LeastClass M p := .intro _ hp fun v hv => by
    rcases (hp' v).1 hv with h | h
    · exact hc hx hv ((hr' v).1 h)
    · exact hc hy hv ((hs' v).1 h)
  refine ⟨cl p hP, fun z => ?_⟩
  obtain ⟨w, hw, rfl⟩ := cl_ex z
  rw [cl_mem, cl_eq, cl_eq]
  constructor
  · rintro ⟨u, hu, huw⟩
    have huL := lc_mem hP hu
    have e1 := (cl_eq huL hw).2 huw
    rcases (hp' u).1 hu with h | h
    · left; rw [← cl_eq hw hx, ← e1, cl_eq]; exact b_coext ((hr' u).1 h)
    · right; rw [← cl_eq hw hy, ← e1, cl_eq]; exact b_coext ((hs' u).1 h)
  · rintro (h | h)
    · exact ⟨x, (hp' x).2 (.inl ((hr' x).2 fun _ => Iff.rfl)), b_symm h⟩
    · exact ⟨y, (hp' y).2 (.inr ((hs' y).2 fun _ => Iff.rfl)), b_symm h⟩

theorem q_union (h : SatisfiesST M) (a : (ScottQuot M).Dom) : ∃ u, ∀ x, (ScottQuot M).mem x u ↔
    ∃ y, (ScottQuot M).mem x y ∧ (ScottQuot M).mem y a := by
  obtain ⟨x, hx, rfl⟩ := cl_ex a
  obtain ⟨u, hu, hu'⟩ := h.infiniteUnion x ((lc_iff x).1 hx).1
  have hU : LeastClass M u := .intro _ hu fun v hv =>
    let ⟨y, h1, h2⟩ := (hu' v).1 hv; lc_mem (lc_mem hx h2) h1
  refine ⟨cl u hU, fun z => ?_⟩
  obtain ⟨w, hw, rfl⟩ := cl_ex z
  constructor
  · rintro ⟨v, hv, hvw⟩
    obtain ⟨y, h1, h2⟩ := (hu' v).1 hv
    exact ⟨cl y (lc_mem hx h2), ⟨v, h1, hvw⟩, ⟨y, h2, b_refl y⟩⟩
  · rintro ⟨Y, h1, h2⟩
    obtain ⟨y, hy, rfl⟩ := cl_ex Y
    obtain ⟨y', hy', hb⟩ := h2
    rw [← (cl_eq (lc_mem hx hy') hy).2 hb] at h1
    obtain ⟨v, hv, hvw⟩ := h1
    exact ⟨v, (hu' v).2 ⟨y', hv, hy'⟩, hvw⟩

/-- finite levels of the cumulative hierarchy -/
inductive VN (M : SetStruct.{u}) : M.Dom → Prop
  | zero (e) : (∀ x, ¬ M.mem x e) → VN M e
  | succ (w y) : VN M w → (∀ x, M.mem x y ↔ Subset M x w) → VN M y

theorem vn_trans {y : M.Dom} (h : VN M y) : ∀ s, M.mem s y → Subset M s y := by
  induction h with
  | zero e he => exact fun s hs => (he s hs).elim
  | succ w y _ hy ih => exact fun s hs u hu => (hy u).2 (ih u ((hy s).1 hs u hu))

theorem vn_lin (Z : SatisfiesZF M) {y : M.Dom} (h : VN M y) : ∀ z, VN M z →
    y = z ∨ (∀ s, Subset M s y → M.mem s z) ∨ (∀ s, Subset M s z → M.mem s y) := by
  induction h with
  | zero e he =>
    intro z hz
    cases hz with
    | zero _ hz => exact .inl (Z.extensionality _ _ fun x => iff_of_false (he x) (hz x))
    | succ w _ _ hz => exact .inr (.inl fun s hs => (hz s).2 fun u hu => (he u (hs u hu)).elim)
  | succ a y _ hy ih =>
    intro z hz
    cases hz with
    | zero _ hz => exact .inr (.inr fun s hs => (hy s).2 fun u hu => (hz u (hs u hu)).elim)
    | succ b _ hb hz =>
      rcases ih b hb with rfl | h | h
      · exact .inl (Z.extensionality _ _ fun x => (hy x).trans (hz x).symm)
      · exact .inr (.inl fun s hs => (hz s).2 fun u hu => h u ((hy u).1 (hs u hu)))
      · exact .inr (.inr fun s hs => (hy s).2 fun u hu => h u ((hz u).1 (hs u hu)))

theorem zf_union (Z : SatisfiesZF M) (a b : M.Dom) :
    ∃ u, ∀ x, M.mem x u ↔ M.mem x a ∨ M.mem x b := by
  obtain ⟨p, hp⟩ := Z.pairing a b
  obtain ⟨u, hu⟩ := Z.union p
  refine ⟨u, fun x => (hu x).trans ⟨?_, ?_⟩⟩
  · rintro ⟨y, h, h'⟩
    rcases (hp y).1 h' with rfl | rfl
    exacts [.inl h, .inr h]
  · rintro (h | h)
    exacts [⟨a, h, (hp a).2 (.inl rfl)⟩, ⟨b, h, (hp b).2 (.inr rfl)⟩]

def Good (M : SetStruct.{u}) (t : M.Dom) : Prop := ∀ z, M.mem z t →
  (∀ x, ¬ M.mem x z) ∨ ∃ w, M.mem w t ∧ ∀ x, M.mem x z ↔ Subset M x w

theorem vn_iff (Z : SatisfiesZF M) (W : WellFounded M.mem) (y : M.Dom) :
    VN M y ↔ ∃ t, M.mem y t ∧ Good M t := by
  constructor
  · intro h
    induction h with
    | zero e he =>
      obtain ⟨p, hp⟩ := Z.pairing e e
      refine ⟨p, (hp e).2 (.inl rfl), fun z hz => .inl ?_⟩
      rcases (hp z).1 hz with rfl | rfl <;> exact he
    | succ w y _ hy ih =>
      obtain ⟨t, hw, ht⟩ := ih
      obtain ⟨p, hp⟩ := Z.pairing y y
      obtain ⟨t', ht'⟩ := zf_union Z t p
      refine ⟨t', (ht' y).2 (.inr ((hp y).2 (.inl rfl))), fun z hz => ?_⟩
      rcases (ht' z).1 hz with h | h
      · exact (ht z h).imp id fun ⟨w, h1, h2⟩ => ⟨w, (ht' w).2 (.inl h1), h2⟩
      · obtain rfl : z = y := by simpa using (hp z).1 h
        exact .inr ⟨w, (ht' w).2 (.inl hw), hy⟩
  · rintro ⟨t, hy, ht⟩
    induction y using W.induction with
    | _ y ih =>
      rcases ht y hy with h | ⟨w, hw, h⟩
      · exact .zero y h
      · exact .succ w y (ih w ((h w).2 fun _ h => h) hw) h

def fD : Formula := .and
  (.ex (.and (.mem 1 0) (.all (.imp (.mem 0 1) (.or (.all (.neg (.mem 0 1)))
    (.ex (.and (.mem 0 2) (.all (.iff (.mem 0 2) (.all (.imp (.mem 0 1) (.mem 0 2))))))))))))
  (.and (.all (.imp (.mem 0 2) (.mem 0 1))) (.neg (.mem 1 0)))

theorem fD_iff (Z : SatisfiesZF M) (W : WellFounded M.mem) (x y : M.Dom) (ρ) :
    Holds M fD (consEnv y (consEnv x ρ)) ↔ VN M y ∧ Subset M x y ∧ ¬ M.mem x y := by
  rw [vn_iff Z W]
  simp only [fD, h_and, h_ex, h_or, h_iff, h_neg, Holds, consEnv]
  rfl

theorem zf_levels (Z : SatisfiesZF M) (W : WellFounded M.mem) : ∃ r, ∀ y, M.mem y r ↔ VN M y := by
  obtain ⟨ω, ⟨e, heω, he⟩, hs⟩ := Z.infinity
  obtain ⟨r, hr⟩ := Z.replacement fD (fun _ => e) ω (by
    intro x y z h1 h2
    rw [fD_iff Z W] at h1 h2
    rcases vn_lin Z h1.1 z h2.1 with h | h | h
    · exact h
    · exact (h2.2.2 (h x h1.2.1)).elim
    · exact (h1.2.2 (h x h2.2.1)).elim)
  refine ⟨r, fun y => (hr y).trans ⟨fun ⟨x, _, h⟩ => ((fD_iff Z W _ _ _).1 h).1, fun h => ?_⟩⟩
  simp only [fD_iff Z W]
  suffices ∃ x, M.mem x ω ∧ Subset M x y ∧ ¬ M.mem x y from
    let ⟨x, h1, h2⟩ := this; ⟨x, h1, h, h2⟩
  induction h with
  | zero y hy => exact ⟨e, heω, fun z hz => (he z hz).elim, hy e⟩
  | succ w y hw hy ih =>
    obtain ⟨x, h1, h2, h3⟩ := ih
    obtain ⟨s, hsω, hs'⟩ := hs x h1
    refine ⟨s, hsω, fun z hz => (hy z).2 ?_, fun h => h3 ((hy s).1 h x ((hs' x).2 (.inr rfl)))⟩
    rcases (hs' z).1 hz with h | rfl
    · exact vn_trans hw z (h2 z h)
    · exact h2

theorem zf_set (Z : SatisfiesZF M) (x : M.Dom) : IsSet M x :=
  let ⟨p, hp⟩ := Z.pairing x x; ⟨p, (hp x).2 (.inl rfl)⟩

theorem zf_st (Z : SatisfiesZF M) (W : WellFounded M.mem) : SatisfiesST M where
  strongInfinity := by
    obtain ⟨r, hr⟩ := zf_levels Z W
    refine ⟨r, zf_set Z r, fun x => ⟨fun h v _ h0 h1 => ?_, fun h => ?_⟩⟩
    · have h := (hr x).1 h
      induction h with
      | zero e he => exact h0 e (zf_set Z e) he
      | succ w y hw hy ih =>
        exact h1 w y (zf_set Z w) (zf_set Z y) (ih ((hr w).2 hw))
          fun x => (hy x).trans ⟨fun h => ⟨zf_set Z x, h⟩, fun h => h.2⟩
    · exact h r (zf_set Z r) (fun w _ hw => (hr w).2 (.zero w hw)) fun w u _ _ hw hu =>
        (hr u).2 (.succ w u ((hr w).1 hw) fun y =>
          (hu y).trans ⟨fun h => h.2, fun h => ⟨zf_set Z y, h⟩⟩)
  finiteUnion a b _ _ := let ⟨u, hu⟩ := zf_union Z a b; ⟨u, zf_set Z u, hu⟩
  infiniteUnion a _ := let ⟨u, hu⟩ := Z.union a; ⟨u, zf_set Z u, hu⟩
  powerSet a _ := let ⟨u, hu⟩ := Z.powerSet a
    ⟨u, zf_set Z u, fun x => (hu x).trans ⟨fun h => ⟨zf_set Z x, h⟩, fun h => h.2⟩⟩
  extentReplacement φ ρ a _ hf :=
    let ⟨u, hu⟩ := Z.replacement φ ρ a fun x y z h1 h2 => Z.extensionality _ _ (hf x y z h1 h2)
    ⟨u, zf_set Z u, hu⟩

theorem zf_lc (Z : SatisfiesZF M) (W : WellFounded M.mem) (x : M.Dom) : LeastClass M x := by
  induction x using W.induction with
  | _ x ih => exact .intro x (zf_set Z x) ih

theorem zf_bisim (Z : SatisfiesZF M) (W : WellFounded M.mem) (x : M.Dom) :
    ∀ y, Bisim M x y → x = y := by
  induction x using W.induction with
  | _ x ih =>
    intro y h
    refine Z.extensionality _ _ fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · obtain ⟨v, hv, h'⟩ := b_fwd h hz
      rwa [ih z hz v h']
    · obtain ⟨v, hv, h'⟩ := b_fwd (b_symm h) hz
      rwa [← ih v hv z (b_symm h')]

def iso (Z : SatisfiesZF M) (W : WellFounded M.mem) : SetStructIso (ScottQuot M) M where
  toFun := Quotient.lift (fun x : SubI M => x.1) fun a b h => zf_bisim Z W a.1 b.1 h
  invFun x := cl x (zf_lc Z W x)
  left_inv a := by obtain ⟨x, hx, rfl⟩ := cl_ex a; rfl
  right_inv _ := rfl
  map_mem a b := by
    obtain ⟨x, hx, rfl⟩ := cl_ex a
    obtain ⟨y, hy, rfl⟩ := cl_ex b
    rw [cl_mem]
    change _ ↔ M.mem x y
    exact ⟨fun ⟨u, hu, h⟩ => zf_bisim Z W u x h ▸ hu, fun h => ⟨x, h, b_refl x⟩⟩

theorem iso_holds {N : SetStruct.{u}} (e : SetStructIso N M) (φ : Formula) :
    ∀ ρ : Nat → N.Dom, Holds N φ ρ ↔ Holds M φ (fun n => e.toFun (ρ n)) := by
  induction φ with
  | eq i j => exact fun ρ => ⟨fun h => congrArg e.toFun h, fun h => by
      have := congrArg e.invFun h
      rwa [e.left_inv, e.left_inv] at this⟩
  | mem i j => exact fun ρ => e.map_mem _ _
  | bot => exact fun ρ => Iff.rfl
  | imp a b iha ihb => exact fun ρ => imp_congr (iha ρ) (ihb ρ)
  | all a ih =>
    intro ρ
    have hc : ∀ x, (fun n => e.toFun (consEnv x ρ n)) = consEnv (e.toFun x) fun n => e.toFun (ρ n) :=
      fun x => by funext n; cases n <;> rfl
    simp only [Holds, ih, hc]
    exact ⟨fun h x => by simpa only [e.right_inv] using h (e.invFun x), fun h x => h _⟩

def VV : SetStruct.{1} := ⟨ZFSet.{0}, fun x y => x ∈ y⟩

theorem vv_zf : SatisfiesZF VV where
  extensionality a b h := ZFSet.ext h
  regularity a := fun ⟨x, hx⟩ => by
    obtain ⟨m, hm, h⟩ := ZFSet.mem_wf.has_min {z : ZFSet.{0} | z ∈ (show ZFSet.{0} from a)} ⟨x, hx⟩
    exact ⟨m, hm, fun z hz hza => h z hza hz⟩
  emptySet := ⟨(∅ : ZFSet.{0}), fun x => ZFSet.notMem_empty x⟩
  pairing a b := ⟨({a, b} : ZFSet.{0}), fun x => ZFSet.mem_pair⟩
  union a := ⟨ZFSet.sUnion a, fun x => ZFSet.mem_sUnion.trans
    ⟨fun ⟨y, h1, h2⟩ => ⟨y, h2, h1⟩, fun ⟨y, h1, h2⟩ => ⟨y, h2, h1⟩⟩⟩
  powerSet a := ⟨ZFSet.powerset a, fun x => ZFSet.mem_powerset.trans
    ⟨fun h z hz => h hz, fun h z hz => h z hz⟩⟩
  infinity := ⟨ZFSet.omega, ⟨(∅ : ZFSet.{0}), ZFSet.omega_zero, fun x => ZFSet.notMem_empty x⟩,
    fun x hx => ⟨(insert x x : ZFSet.{0}), ZFSet.omega_succ hx, fun z =>
      ZFSet.mem_insert_iff.trans or_comm⟩⟩
  replacement φ ρ a hf := by
    classical
    let P : ZFSet.{0} → ZFSet.{0} → Prop := fun x y => Holds VV φ (consEnv y (consEnv x ρ))
    let f : ZFSet.{0} → ZFSet.{0} := fun x => if h : ∃ y, P x y then h.choose else ∅
    have hfP : ∀ x y, P x y → f x = y := fun x y h => by
      have h' : ∃ y, P x y := ⟨y, h⟩
      have : f x = h'.choose := dif_pos h'
      rw [this]; exact hf x _ _ h'.choose_spec h
    letI := Classical.allZFSetDefinable (n := 1) (fun s => f (s 0))
    refine ⟨ZFSet.image f (ZFSet.sep (fun x => ∃ y, P x y) a), fun y => ZFSet.mem_image.trans ?_⟩
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨h1, y, hy⟩ := ZFSet.mem_sep.1 hx
      refine ⟨x, h1, ?_⟩
      rw [hfP x y hy]; exact hy
    · rintro ⟨x, h1, h2⟩
      exact ⟨x, ZFSet.mem_sep.2 ⟨h1, y, h2⟩, hfP x y h2⟩

def T3 : SetStruct.{0} := ⟨Fin 3, fun _ y => y = 2⟩
theorem t3_ne (x : T3.Dom) (h : LeastClass T3 x) : x ≠ (2 : Fin 3) :=
  lc_ind (fun x => x ≠ (2 : Fin 3)) (fun _ _ h e => h (2 : Fin 3) e rfl) x h

end OMA_Helpers

open OMA.S_mo_431372 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_431372.main := by
  refine ⟨fun M => ⟨lc_iff, lc_ind, q_ext, q_wf, q_reg⟩, fun M h => ⟨?_, q_pair h, q_union h⟩,
    fun M Z W => ⟨zf_st Z W, zf_lc Z W, ⟨iso Z W, iso_holds _⟩,
      fun h ρ => (iso_holds (iso Z W) _ ρ).2 (h _), fun h ρ => (iso_holds (iso Z W) _ ρ).2 (h _)⟩,
    ⟨VV, vv_zf, ZFSet.mem_wf, zf_st vv_zf ZFSet.mem_wf, zf_lc vv_zf ZFSet.mem_wf, q_ext, q_wf⟩,
    ⟨T3, ⟨(0 : Fin 3), (1 : Fin 3), ?_, ?_⟩, ⟨(2 : Fin 3), rfl, fun h => t3_ne _ h rfl⟩,
      ⟨(0 : Fin 3), .intro _ ⟨(2 : Fin 3), rfl⟩ ?_⟩, q_ext, q_wf⟩⟩
  · obtain ⟨e, he, he'⟩ := st_empty h
    refine ⟨cl e (.intro _ he fun y hy => (he' y hy).elim), fun x hx => ?_⟩
    obtain ⟨w, hw, rfl⟩ := cl_ex x
    obtain ⟨u, hu, -⟩ := hx
    exact he' u hu
  · exact (by decide : (0 : Fin 3) ≠ 1)
  · exact fun z => iff_of_false (by decide : ¬ (0 : Fin 3) = 2) (by decide : ¬ (1 : Fin 3) = 2)
  · exact fun y hy => absurd hy (by decide : ¬ (0 : Fin 3) = 2)
