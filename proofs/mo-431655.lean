import OMAStatements.S_mo_431655
import Mathlib.Data.Nat.Pairing

open OMA.S_mo_431655

namespace OMA.P_mo_431655

theorem env_ext (H : CumHierarchy) (β : H.Idx) (ρ : Nat → H.Univ) (x : H.Univ)
    (hρ : EnvInStage H β ρ) (hx : H.stage β x) : EnvInStage H β (extendEnv ρ x) := by
  intro n
  cases n with
  | zero => exact hx
  | succ n => exact hρ n

theorem delta0_abs (H : CumHierarchy) (β : H.Idx) :
    ∀ (φ : SetForm), IsDelta0 φ → ∀ ρ, EnvInStage H β ρ →
      (SatStage H β ρ φ ↔ SatFull H ρ φ) := by
  intro φ
  induction φ with
  | eq i j => intro _ ρ _; exact Iff.rfl
  | mem i j => intro _ ρ _; exact Iff.rfl
  | bot => intro _ ρ _; exact Iff.rfl
  | imp φ ψ ihφ ihψ =>
    intro h ρ hρ
    simp only [IsDelta0] at h
    simp only [SatStage, SatFull]
    exact imp_congr (ihφ h.1 ρ hρ) (ihψ h.2 ρ hρ)
  | bAll k φ ih =>
    intro h ρ hρ
    simp only [IsDelta0] at h
    simp only [SatStage, SatFull]
    constructor
    · intro hs x hx
      have hxs := H.trans_stage β x (ρ k) hx (hρ k)
      exact (ih h _ (env_ext H β ρ x hρ hxs)).1 (hs x hxs hx)
    · intro hf x hxs hx
      exact (ih h _ (env_ext H β ρ x hρ hxs)).2 (hf x hx)
  | bEx k φ ih =>
    intro h ρ hρ
    simp only [IsDelta0] at h
    simp only [SatStage, SatFull]
    constructor
    · rintro ⟨x, hxs, hx, hs⟩
      exact ⟨x, hx, (ih h _ (env_ext H β ρ x hρ hxs)).1 hs⟩
    · rintro ⟨x, hx, hf⟩
      have hxs := H.trans_stage β x (ρ k) hx (hρ k)
      exact ⟨x, hxs, hx, (ih h _ (env_ext H β ρ x hρ hxs)).2 hf⟩
  | all φ _ => intro h; simp only [IsDelta0] at h
  | ex φ _ => intro h; simp only [IsDelta0] at h

mutual
theorem sigma0_delta0 : ∀ {n : Nat} {φ : SetForm}, IsSigma n φ → n = 0 → IsDelta0 φ
  | _, _, .of_delta0 h, _ => h
  | _, _, .of_pi _, h => absurd h (Nat.succ_ne_zero _)
  | _, _, .imp h1 h2, h => by
      simp only [IsDelta0]; exact ⟨pi0_delta0 h1 h, sigma0_delta0 h2 h⟩
  | _, _, .ex _, h => absurd h (Nat.succ_ne_zero _)
  | _, _, .bAll h1, h => by simp only [IsDelta0]; exact sigma0_delta0 h1 h
  | _, _, .bEx h1, h => by simp only [IsDelta0]; exact sigma0_delta0 h1 h
theorem pi0_delta0 : ∀ {n : Nat} {φ : SetForm}, IsPi n φ → n = 0 → IsDelta0 φ
  | _, _, .of_delta0 h, _ => h
  | _, _, .of_sigma _, h => absurd h (Nat.succ_ne_zero _)
  | _, _, .imp h1 h2, h => by
      simp only [IsDelta0]; exact ⟨sigma0_delta0 h1 h, pi0_delta0 h2 h⟩
  | _, _, .all _, h => absurd h (Nat.succ_ne_zero _)
  | _, _, .bAll h1, h => by simp only [IsDelta0]; exact pi0_delta0 h1 h
  | _, _, .bEx h1, h => by simp only [IsDelta0]; exact pi0_delta0 h1 h
end

theorem sigma0_elem (H : CumHierarchy) (β : H.Idx) : SigmaElemStage 0 H β :=
  fun φ ρ h hρ => delta0_abs H β φ (sigma0_delta0 h rfl) ρ hρ

theorem neg_abs_pi (H : CumHierarchy) (β : H.Idx) (n : Nat) (hn : SigmaElemStage n H β)
    {φ : SetForm} (h : IsPi n φ) (ρ : Nat → H.Univ) (hρ : EnvInStage H β ρ) :
    SatStage H β ρ φ ↔ SatFull H ρ φ := by
  have := hn (.imp φ .bot) ρ (IsSigma.imp h (IsSigma.of_delta0 trivial)) hρ
  simp only [SatStage, SatFull] at this
  constructor
  · intro h1; exact Classical.byContradiction fun h2 => this.mpr h2 h1
  · intro h1; exact Classical.byContradiction fun h2 => this.mp h2 h1

mutual
theorem up_sigma (H : CumHierarchy) (β : H.Idx) (n : Nat) (hn : SigmaElemStage n H β) :
    ∀ {m : Nat} {φ : SetForm}, IsSigma m φ → m = n + 1 → ∀ ρ, EnvInStage H β ρ →
      SatStage H β ρ φ → SatFull H ρ φ
  | _, _, .of_delta0 h, _, ρ, hρ, hs => (delta0_abs H β _ h ρ hρ).1 hs
  | _, _, @IsSigma.of_pi m φ h, hm, ρ, hρ, hs => by
      have : m = n := Nat.add_right_cancel hm
      subst this
      exact (neg_abs_pi H β m hn h ρ hρ).1 hs
  | _, _, .imp h1 h2, hm, ρ, hρ, hs => by
      simp only [SatStage, SatFull] at hs ⊢
      intro hf
      exact up_sigma H β n hn h2 hm ρ hρ (hs (down_pi H β n hn h1 hm ρ hρ hf))
  | _, _, .ex h1, hm, ρ, hρ, hs => by
      simp only [SatStage, SatFull] at hs ⊢
      obtain ⟨x, hx, hs⟩ := hs
      exact ⟨x, up_sigma H β n hn h1 hm _ (env_ext H β ρ x hρ hx) hs⟩
  | _, _, .bAll h1, hm, ρ, hρ, hs => by
      simp only [SatStage, SatFull] at hs ⊢
      intro x hx
      have hxs := H.trans_stage β x _ hx (hρ _)
      exact up_sigma H β n hn h1 hm _ (env_ext H β ρ x hρ hxs) (hs x hxs hx)
  | _, _, .bEx h1, hm, ρ, hρ, hs => by
      simp only [SatStage, SatFull] at hs ⊢
      obtain ⟨x, hxs, hx, hs⟩ := hs
      exact ⟨x, hx, up_sigma H β n hn h1 hm _ (env_ext H β ρ x hρ hxs) hs⟩
theorem down_pi (H : CumHierarchy) (β : H.Idx) (n : Nat) (hn : SigmaElemStage n H β) :
    ∀ {m : Nat} {φ : SetForm}, IsPi m φ → m = n + 1 → ∀ ρ, EnvInStage H β ρ →
      SatFull H ρ φ → SatStage H β ρ φ
  | _, _, .of_delta0 h, _, ρ, hρ, hf => (delta0_abs H β _ h ρ hρ).2 hf
  | _, _, @IsPi.of_sigma m φ h, hm, ρ, hρ, hf => by
      have : m = n := Nat.add_right_cancel hm
      subst this
      exact (hn φ ρ h hρ).2 hf
  | _, _, .imp h1 h2, hm, ρ, hρ, hf => by
      simp only [SatStage, SatFull] at hf ⊢
      intro hs
      exact down_pi H β n hn h2 hm ρ hρ (hf (up_sigma H β n hn h1 hm ρ hρ hs))
  | _, _, .all h1, hm, ρ, hρ, hf => by
      simp only [SatStage, SatFull] at hf ⊢
      intro x hx
      exact down_pi H β n hn h1 hm _ (env_ext H β ρ x hρ hx) (hf x)
  | _, _, .bAll h1, hm, ρ, hρ, hf => by
      simp only [SatStage, SatFull] at hf ⊢
      intro x hxs hx
      exact down_pi H β n hn h1 hm _ (env_ext H β ρ x hρ hxs) (hf x hx)
  | _, _, .bEx h1, hm, ρ, hρ, hf => by
      simp only [SatStage, SatFull] at hf ⊢
      obtain ⟨x, hx, hf⟩ := hf
      have hxs := H.trans_stage β x _ hx (hρ _)
      exact ⟨x, hxs, hx, down_pi H β n hn h1 hm _ (env_ext H β ρ x hρ hxs) hf⟩
end

theorem part1 : ∀ (H : CumHierarchy) (β : H.Idx) (n : Nat),
      SigmaElemStage 0 H β ∧
      (SigmaElemStage n H β →
        (∀ φ ρ, IsSigma (n + 1) φ → EnvInStage H β ρ → SatStage H β ρ φ → SatFull H ρ φ) ∧
        (∀ φ ρ, IsPi (n + 1) φ → EnvInStage H β ρ → SatFull H ρ φ → SatStage H β ρ φ)) ∧
      (SigmaElemStage 1 H β ↔
        ∀ φ ρ, IsPi 1 φ → EnvInStage H β ρ → SatStage H β ρ φ → SatFull H ρ φ) := by
  intro H β n
  have h0 := sigma0_elem H β
  refine ⟨h0, fun hn => ⟨fun φ ρ h hρ hs => up_sigma H β n hn h rfl ρ hρ hs,
    fun φ ρ h hρ hf => down_pi H β n hn h rfl ρ hρ hf⟩, ?_⟩
  constructor
  · intro h1 φ ρ hφ hρ hs
    exact (neg_abs_pi H β 1 h1 hφ ρ hρ).1 hs
  · intro hup φ ρ hφ hρ
    constructor
    · exact up_sigma H β 0 h0 hφ rfl ρ hρ
    · intro hf
      apply Classical.byContradiction
      intro hns
      have := hup (.imp φ .bot) ρ (IsPi.imp hφ (IsPi.of_delta0 trivial)) hρ
        (by simp only [SatStage]; exact hns)
      simp only [SatFull] at this
      exact this hf

/-! renaming -/

def lift (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => f n + 1

def rename : (Nat → Nat) → SetForm → SetForm
  | f, .eq i j => .eq (f i) (f j)
  | f, .mem i j => .mem (f i) (f j)
  | _, .bot => .bot
  | f, .imp φ ψ => .imp (rename f φ) (rename f ψ)
  | f, .bAll k φ => .bAll (f k) (rename (lift f) φ)
  | f, .bEx k φ => .bEx (f k) (rename (lift f) φ)
  | f, .all φ => .all (rename (lift f) φ)
  | f, .ex φ => .ex (rename (lift f) φ)

theorem ext_comp_lift {α : Type} (σ : Nat → α) (f : Nat → Nat) (x : α) :
    (fun n => extendEnv σ x (lift f n)) = extendEnv (fun n => σ (f n)) x := by
  funext n; cases n <;> rfl

theorem rename_full (H : CumHierarchy) : ∀ (φ : SetForm) (f : Nat → Nat) (σ : Nat → H.Univ),
    SatFull H σ (rename f φ) ↔ SatFull H (fun n => σ (f n)) φ := by
  intro φ
  induction φ with
  | eq i j => intro f σ; exact Iff.rfl
  | mem i j => intro f σ; exact Iff.rfl
  | bot => intro f σ; exact Iff.rfl
  | imp φ ψ ih1 ih2 =>
    intro f σ; simp only [rename, SatFull]; exact imp_congr (ih1 f σ) (ih2 f σ)
  | bAll k φ ih =>
    intro f σ; simp only [rename, SatFull]
    refine forall_congr' fun x => imp_congr Iff.rfl ?_
    rw [ih, ext_comp_lift]
  | bEx k φ ih =>
    intro f σ; simp only [rename, SatFull]
    refine exists_congr fun x => and_congr Iff.rfl ?_
    rw [ih, ext_comp_lift]
  | all φ ih =>
    intro f σ; simp only [rename, SatFull]
    refine forall_congr' fun x => ?_
    rw [ih, ext_comp_lift]
  | ex φ ih =>
    intro f σ; simp only [rename, SatFull]
    refine exists_congr fun x => ?_
    rw [ih, ext_comp_lift]

theorem rename_stage (H : CumHierarchy) (β : H.Idx) : ∀ (φ : SetForm) (f : Nat → Nat)
    (σ : Nat → H.Univ),
    SatStage H β σ (rename f φ) ↔ SatStage H β (fun n => σ (f n)) φ := by
  intro φ
  induction φ with
  | eq i j => intro f σ; exact Iff.rfl
  | mem i j => intro f σ; exact Iff.rfl
  | bot => intro f σ; exact Iff.rfl
  | imp φ ψ ih1 ih2 =>
    intro f σ; simp only [rename, SatStage]; exact imp_congr (ih1 f σ) (ih2 f σ)
  | bAll k φ ih =>
    intro f σ; simp only [rename, SatStage]
    refine forall_congr' fun x => imp_congr Iff.rfl (imp_congr Iff.rfl ?_)
    rw [ih, ext_comp_lift]
  | bEx k φ ih =>
    intro f σ; simp only [rename, SatStage]
    refine exists_congr fun x => and_congr Iff.rfl (and_congr Iff.rfl ?_)
    rw [ih, ext_comp_lift]
  | all φ ih =>
    intro f σ; simp only [rename, SatStage]
    refine forall_congr' fun x => imp_congr Iff.rfl ?_
    rw [ih, ext_comp_lift]
  | ex φ ih =>
    intro f σ; simp only [rename, SatStage]
    refine exists_congr fun x => and_congr Iff.rfl ?_
    rw [ih, ext_comp_lift]

theorem rename_delta0 : ∀ (φ : SetForm) (f : Nat → Nat), IsDelta0 φ → IsDelta0 (rename f φ) := by
  intro φ
  induction φ with
  | eq i j => intro f _; simp only [rename, IsDelta0]
  | mem i j => intro f _; simp only [rename, IsDelta0]
  | bot => intro f _; simp only [rename, IsDelta0]
  | imp φ ψ ih1 ih2 =>
    intro f h; simp only [rename, IsDelta0] at h ⊢; exact ⟨ih1 f h.1, ih2 f h.2⟩
  | bAll k φ ih => intro f h; simp only [rename, IsDelta0] at h ⊢; exact ih _ h
  | bEx k φ ih => intro f h; simp only [rename, IsDelta0] at h ⊢; exact ih _ h
  | all φ _ => intro f h; simp only [IsDelta0] at h
  | ex φ _ => intro f h; simp only [IsDelta0] at h

mutual
theorem rename_sigma : ∀ {m : Nat} {φ : SetForm}, IsSigma m φ → ∀ f, IsSigma m (rename f φ)
  | _, _, .of_delta0 h, f => .of_delta0 (rename_delta0 _ f h)
  | _, _, .of_pi h, f => .of_pi (rename_pi h f)
  | _, _, .imp h1 h2, f => by simp only [rename]; exact .imp (rename_pi h1 f) (rename_sigma h2 f)
  | _, _, .ex h, f => by simp only [rename]; exact .ex (rename_sigma h (lift f))
  | _, _, .bAll h, f => by simp only [rename]; exact .bAll (rename_sigma h (lift f))
  | _, _, .bEx h, f => by simp only [rename]; exact .bEx (rename_sigma h (lift f))
theorem rename_pi : ∀ {m : Nat} {φ : SetForm}, IsPi m φ → ∀ f, IsPi m (rename f φ)
  | _, _, .of_delta0 h, f => .of_delta0 (rename_delta0 _ f h)
  | _, _, .of_sigma h, f => .of_sigma (rename_sigma h f)
  | _, _, .imp h1 h2, f => by simp only [rename]; exact .imp (rename_sigma h1 f) (rename_pi h2 f)
  | _, _, .all h, f => by simp only [rename]; exact .all (rename_pi h (lift f))
  | _, _, .bAll h, f => by simp only [rename]; exact .bAll (rename_pi h (lift f))
  | _, _, .bEx h, f => by simp only [rename]; exact .bEx (rename_pi h (lift f))
end

def sh : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => n + 3

theorem sh_env {α : Type} (ρ : Nat → α) (a x y : α) :
    (fun n => extendEnv (extendEnv (extendEnv ρ a) x) y (sh n)) =
      extendEnv (extendEnv ρ x) y := by
  funext n
  match n with
  | 0 => rfl
  | 1 => rfl
  | n + 2 => rfl

theorem bounded_ext (H : CumHierarchy) (ρ : Nat → H.Univ) (a : H.Univ) (hρ : BoundedEnv H ρ) :
    BoundedEnv H (extendEnv ρ a) := by
  obtain ⟨γ, hγ⟩ := hρ
  obtain ⟨γ', hγ'⟩ := H.covering a
  obtain ⟨δ, hδ⟩ := H.directed γ γ'
  refine ⟨δ, fun n => ?_⟩
  cases n with
  | zero => exact hδ _ (Or.inr hγ')
  | succ n => exact hδ _ (Or.inl (hγ n))

theorem coll_of_refl (n : Nat) (H : CumHierarchy) (hR : SigmaElemPiReflecting n (n + 2) H) :
    SigmaCollection (n + 1) H := by
  intro φ ρ a hφ hρ htot
  have hψ : IsPi (n + 2) (.bAll 0 (.ex (rename sh φ))) :=
    IsPi.of_sigma (IsSigma.bAll (IsSigma.ex (rename_sigma hφ sh)))
  have hsat : SatFull H (extendEnv ρ a) (.bAll 0 (.ex (rename sh φ))) := by
    simp only [SatFull]
    intro x hx
    obtain ⟨y, hy⟩ := htot x hx
    refine ⟨y, ?_⟩
    rw [rename_full, sh_env]; exact hy
  obtain ⟨β, hβ, hel, hs⟩ := hR _ _ hψ (bounded_ext H ρ a hρ) hsat
  refine ⟨β, fun x hx => ?_⟩
  simp only [SatStage] at hs
  have hxs : H.stage β x := H.trans_stage β x a hx (hβ 0)
  obtain ⟨y, hys, hy⟩ := hs x hxs hx
  rw [rename_stage, sh_env] at hy
  refine ⟨y, hys, up_sigma H β n hel hφ rfl _ ?_ hy⟩
  exact env_ext H β _ y (env_ext H β ρ x (fun k => hβ (k + 1)) hxs) hys

theorem adm_of_coll (n : Nat) (H : CumHierarchy) (hC : SigmaCollection n H) :
    SigmaAdmissible n H := by
  intro φ ρ a hφ hρ hfun
  obtain ⟨β, hβ⟩ := hC φ ρ a hφ hρ (fun x hx => (hfun x hx).imp fun y hy => hy.1)
  refine ⟨β, fun x y hx hy => ?_⟩
  obtain ⟨y0, _, huniq⟩ := hfun x hx
  obtain ⟨y1, hy1s, hy1⟩ := hβ x hx
  have e1 := huniq y hy
  have e2 := huniq y1 hy1
  rw [e1, ← e2]; exact hy1s

theorem part2 : ∀ (n : Nat) (H : CumHierarchy),
      SigmaElemPiReflecting n (n + 2) H →
      SigmaCollection (n + 1) H ∧ SigmaAdmissible (n + 1) H :=
  fun n H h => ⟨coll_of_refl n H h, adm_of_coll _ H (coll_of_refl n H h)⟩

theorem part3 : ∀ (H : CumHierarchy),
      PiReflecting 2 H → SigmaCollection 1 H ∧ SigmaAdmissible 1 H := by
  intro H h
  apply part2 0 H
  intro φ ρ hφ hρ hs
  obtain ⟨β, h1, h2⟩ := h φ ρ hφ hρ hs
  exact ⟨β, h1, sigma0_elem H β, h2⟩

/-! isomorphism transfer -/

theorem comp_ext {α : Type} (f : α → α) (σ : Nat → α) (v : α) :
    (fun n => f (extendEnv σ v n)) = extendEnv (fun n => f (σ n)) (f v) := by
  funext n; cases n <;> rfl

theorem iso_sat (H : CumHierarchy) (β : H.Idx) (f : H.Univ → H.Univ)
    (finj : ∀ u v, f u = f v → u = v) (fmem : ∀ u v, H.mem u v ↔ H.mem (f u) (f v))
    (fimg : ∀ u, H.stage β u ↔ ∃ v, f v = u) :
    ∀ (φ : SetForm) (σ : Nat → H.Univ), SatFull H σ φ ↔ SatStage H β (fun n => f (σ n)) φ := by
  intro φ
  induction φ with
  | eq i j => intro σ; exact ⟨congrArg f, finj _ _⟩
  | mem i j => intro σ; exact fmem _ _
  | bot => intro σ; exact Iff.rfl
  | imp φ ψ ih1 ih2 => intro σ; exact imp_congr (ih1 σ) (ih2 σ)
  | bAll k φ ih =>
    intro σ
    simp only [SatFull, SatStage]
    constructor
    · intro h u hu hm
      obtain ⟨v, rfl⟩ := (fimg u).1 hu
      have := (ih (extendEnv σ v)).1 (h v ((fmem v (σ k)).2 hm))
      rwa [comp_ext] at this
    · intro h v hv
      have := h (f v) ((fimg _).2 ⟨v, rfl⟩) ((fmem _ _).1 hv)
      rw [← comp_ext] at this
      exact (ih _).2 this
  | bEx k φ ih =>
    intro σ
    simp only [SatFull, SatStage]
    constructor
    · rintro ⟨v, hv, h⟩
      refine ⟨f v, (fimg _).2 ⟨v, rfl⟩, (fmem _ _).1 hv, ?_⟩
      rw [← comp_ext]; exact (ih _).1 h
    · rintro ⟨u, hu, hm, h⟩
      obtain ⟨v, rfl⟩ := (fimg u).1 hu
      refine ⟨v, (fmem _ _).2 hm, ?_⟩
      rw [← comp_ext] at h; exact (ih _).2 h
  | all φ ih =>
    intro σ
    simp only [SatFull, SatStage]
    constructor
    · intro h u hu
      obtain ⟨v, rfl⟩ := (fimg u).1 hu
      have := (ih (extendEnv σ v)).1 (h v)
      rwa [comp_ext] at this
    · intro h v
      have := h (f v) ((fimg _).2 ⟨v, rfl⟩)
      rw [← comp_ext] at this
      exact (ih _).2 this
  | ex φ ih =>
    intro σ
    simp only [SatFull, SatStage]
    constructor
    · rintro ⟨v, h⟩
      refine ⟨f v, (fimg _).2 ⟨v, rfl⟩, ?_⟩
      rw [← comp_ext]; exact (ih _).1 h
    · rintro ⟨u, hu, h⟩
      obtain ⟨v, rfl⟩ := (fimg u).1 hu
      refine ⟨v, ?_⟩
      rw [← comp_ext] at h; exact (ih _).2 h

/-! the model -/

inductive U where
  | a : U
  | x : Nat → U
  | ys : Nat → U
  | y : Nat → Nat → Nat → U
  | z : Nat → Nat → Nat → U

def M : U → U → Prop
  | .x _, .a => True
  | .x i, .ys j => i = j
  | .x i, .y j _ _ => i = j
  | .y i l m, .z j l' m' => i = j ∧ l = l' ∧ m = m'
  | _, _ => False

def rk : U → Nat
  | .x _ => 0
  | .a => 1
  | .ys _ => 1
  | .y _ _ _ => 1
  | .z _ _ _ => 2

theorem M_rk : ∀ u v, M u v → rk u < rk v := by
  intro u v h
  cases u <;> cases v <;> simp [M, rk] at h ⊢

theorem M_wf : WellFounded M :=
  Subrelation.wf (fun {u v} h => M_rk u v h) (InvImage.wf rk Nat.lt_wfRel.wf)

def S (k : Nat) : U → Prop
  | .a => True
  | .x _ => True
  | .ys i => i < k
  | .y i l _ => i < k ∨ l ≤ k
  | .z i l m => i < k ∨ l < k ∨ (l = k ∧ 1 ≤ m)

theorem S_mono {k k' : Nat} (hk : k ≤ k') : ∀ u, S k u → S k' u := by
  intro u h
  cases u <;> simp only [S] at h ⊢ <;> first | trivial | omega

theorem S_trans : ∀ (k : Nat) (u v : U), M u v → S k v → S k u := by
  intro k u v h hv
  cases u <;> cases v <;> simp only [M, S] at h hv ⊢ <;> first | trivial | omega

def cov : U → Nat
  | .a => 0
  | .x _ => 0
  | .ys i => i + 1
  | .y i _ _ => i + 1
  | .z i _ _ => i + 1

theorem S_cov : ∀ u, S (cov u) u := by
  intro u
  cases u <;> simp only [S, cov] <;> first | trivial | omega

abbrev Hm : CumHierarchy where
  Idx := Nat
  Univ := U
  mem := M
  stage := S
  trans_stage := S_trans
  directed := fun b1 b2 => ⟨max b1 b2, fun u hu =>
    hu.elim (S_mono (Nat.le_max_left _ _) u) (S_mono (Nat.le_max_right _ _) u)⟩
  covering := fun u => ⟨cov u, S_cov u⟩

def e (k : Nat) : U → U
  | .a => .a
  | .x i => .x i
  | .ys i => if i ≤ k then .ys i else .y i (k + 1) 0
  | .y i l m => if i ≤ k ∨ l ≤ k then .y i l m else .y i (k + 1) (Nat.pair (l - (k + 1)) m + 1)
  | .z i l m => if i ≤ k ∨ l ≤ k then .z i l m else .z i (k + 1) (Nat.pair (l - (k + 1)) m + 1)

def d (k : Nat) : U → U
  | .y i l m => if i ≤ k ∨ l ≤ k then .y i l m else
      match m with
      | 0 => .ys i
      | m' + 1 => .y i ((Nat.unpair m').1 + (k + 1)) (Nat.unpair m').2
  | .z i l m => if i ≤ k ∨ l ≤ k then .z i l m else
      match m with
      | 0 => .z i l 0
      | m' + 1 => .z i ((Nat.unpair m').1 + (k + 1)) (Nat.unpair m').2
  | u => u

theorem d_e (k : Nat) : ∀ u, d k (e k u) = u := by
  intro u
  cases u with
  | a => rfl
  | x i => rfl
  | ys i =>
    by_cases h : i ≤ k
    · simp only [e, if_pos h]; rfl
    · simp only [e, if_neg h, d]
      rw [if_neg (by omega)]
  | y i l m =>
    by_cases h : i ≤ k ∨ l ≤ k
    · simp only [e, if_pos h, d]
    · simp only [e, if_neg h, d]
      rw [if_neg (by omega)]
      simp only [Nat.unpair_pair]
      congr 1; omega
  | z i l m =>
    by_cases h : i ≤ k ∨ l ≤ k
    · simp only [e, if_pos h, d]
    · simp only [e, if_neg h, d]
      rw [if_neg (by omega)]
      simp only [Nat.unpair_pair]
      congr 1; omega

theorem e_inj (k : Nat) : ∀ u v, e k u = e k v → u = v := by
  intro u v h
  have := congrArg (d k) h
  rwa [d_e, d_e] at this

theorem e_fix (k : Nat) : ∀ u, S k u → e k u = u := by
  intro u h
  cases u with
  | a => rfl
  | x i => rfl
  | ys i => simp only [S] at h; simp only [e]; rw [if_pos (by omega)]
  | y i l m => simp only [S] at h; simp only [e]; rw [if_pos (by omega)]
  | z i l m => simp only [S] at h; simp only [e]; rw [if_pos (by omega)]

theorem e_img (k : Nat) : ∀ u, S (k + 1) u ↔ ∃ v, e k v = u := by
  intro u
  constructor
  · intro h
    cases u with
    | a => exact ⟨.a, rfl⟩
    | x i => exact ⟨.x i, rfl⟩
    | ys i =>
      simp only [S] at h
      exact ⟨.ys i, by simp only [e]; rw [if_pos (by omega)]⟩
    | y i l m =>
      simp only [S] at h
      by_cases c : i ≤ k ∨ l ≤ k
      · exact ⟨.y i l m, by simp only [e]; rw [if_pos c]⟩
      · have hl : l = k + 1 := by omega
        subst hl
        cases m with
        | zero => exact ⟨.ys i, by simp only [e]; rw [if_neg (by omega)]⟩
        | succ m' =>
          refine ⟨.y i ((Nat.unpair m').1 + (k + 1)) (Nat.unpair m').2, ?_⟩
          simp only [e]; rw [if_neg (by omega)]
          simp only [Nat.add_sub_cancel, Nat.pair_unpair]
    | z i l m =>
      simp only [S] at h
      by_cases c : i ≤ k ∨ l ≤ k
      · exact ⟨.z i l m, by simp only [e]; rw [if_pos c]⟩
      · have hl : l = k + 1 := by omega
        subst hl
        cases m with
        | zero => omega
        | succ m' =>
          refine ⟨.z i ((Nat.unpair m').1 + (k + 1)) (Nat.unpair m').2, ?_⟩
          simp only [e]; rw [if_neg (by omega)]
          simp only [Nat.add_sub_cancel, Nat.pair_unpair]
  · rintro ⟨v, rfl⟩
    cases v with
    | a => trivial
    | x i => trivial
    | ys i =>
      simp only [e]; split_ifs <;> simp only [S, true_and] <;> omega
    | y i l m =>
      simp only [e]; split_ifs <;> simp only [S, true_and] <;> omega
    | z i l m =>
      simp only [e]; split_ifs <;> simp only [S, true_and] <;> omega

theorem e_mem (k : Nat) : ∀ u v, M u v ↔ M (e k u) (e k v) := by
  intro u v
  cases u <;> cases v <;> simp only [e] <;> split_ifs <;>
    simp only [M, Nat.add_right_cancel_iff, Nat.pair_eq_pair, true_and] <;>
    first | omega | exact ⟨False.elim, fun h => by omega⟩ | (constructor <;> intro h <;> omega) 

theorem full_refl : FullReflecting Hm := by
  intro φ ρ hb hs
  obtain ⟨γ, hγ⟩ := hb
  refine ⟨γ + 1, fun n => S_mono (Nat.le_succ γ) _ (hγ n), ?_⟩
  have key := iso_sat Hm (γ + 1) (e γ) (e_inj γ) (e_mem γ) (e_img γ) φ ρ
  have hfix : (fun n => e γ (ρ n)) = ρ := funext fun n => e_fix γ (ρ n) (hγ n)
  rw [hfix] at key
  exact key.1 hs

theorem not_elem (k : Nat) : ¬ SigmaElemStage 1 Hm k := by
  intro h
  have := h (.ex (.mem 1 0)) (fun _ => U.y k k 0) (IsSigma.ex (IsSigma.of_delta0 trivial))
    (fun _ => by show S k (U.y k k 0); simp only [S]; omega)
  simp only [SatStage, SatFull] at this
  obtain ⟨w, hw1, hw2⟩ := this.2 ⟨U.z k k 0, (⟨rfl, rfl, rfl⟩ : k = k ∧ k = k ∧ 0 = 0)⟩
  change S k w at hw1
  change M (U.y k k 0) w at hw2
  cases w <;> simp only [M, S] at hw1 hw2 <;> omega

def phi2 : SetForm :=
  .imp (.imp (.mem 1 0) (.imp (.imp (.eq 0 2) .bot) (.ex (.mem 1 0)))) .bot

theorem phi2_sigma : IsSigma 2 phi2 :=
  IsSigma.of_pi (IsPi.imp
    (IsSigma.imp (IsPi.of_delta0 trivial)
      (IsSigma.imp (IsPi.of_delta0 ⟨trivial, trivial⟩) (IsSigma.ex (IsSigma.of_delta0 trivial))))
    (IsPi.of_delta0 trivial))

theorem not_adm : ¬ SigmaAdmissible 2 Hm := by
  intro h
  obtain ⟨β, hβ⟩ := h phi2 (fun _ => U.a) U.a phi2_sigma ⟨0, fun _ => trivial⟩ (by
    intro x hx
    cases x with
    | x i =>
      refine ⟨U.ys i, ?_, ?_⟩
      · change (M (U.x i) (U.ys i) → (U.ys i = U.a → False) → ∃ w, M (U.ys i) w) → False
        intro hh
        obtain ⟨w, hw⟩ := hh rfl (fun h => U.noConfusion h)
        cases w <;> simp only [M] at hw
      · intro y' hy'
        change (M (U.x i) y' → (y' = U.a → False) → ∃ w, M y' w) → False at hy'
        cases y' with
        | a => exact (hy' fun _ hne => (hne rfl).elim).elim
        | x j => exact (hy' fun hm => (hm : False).elim).elim
        | ys j =>
          by_cases hij : i = j
          · subst hij; rfl
          · exact (hy' fun hm => absurd (hm : i = j) hij).elim
        | y j l m =>
          exact (hy' fun _ _ => ⟨U.z j l m, (⟨rfl, rfl, rfl⟩ : j = j ∧ l = l ∧ m = m)⟩).elim
        | z j l m => exact (hy' fun hm => (hm : False).elim).elim
    | a => exact (hx : False).elim
    | ys i => exact (hx : False).elim
    | y i l m => exact (hx : False).elim
    | z i l m => exact (hx : False).elim)
  have hst := hβ (U.x β) (U.ys β) trivial (by
    change (M (U.x β) (U.ys β) → (U.ys β = U.a → False) → ∃ w, M (U.ys β) w) → False
    intro hh
    obtain ⟨w, hw⟩ := hh rfl (fun h => U.noConfusion h)
    cases w <;> simp only [M] at hw)
  change β < β at hst
  exact Nat.lt_irrefl _ hst

theorem part4 : ∃ H : CumHierarchy,
      WellFounded H.mem ∧
      FullReflecting H ∧
      (∀ k : Nat, PiReflecting k H) ∧
      SigmaCollection 1 H ∧
      SigmaAdmissible 1 H ∧
      ¬ SigmaCollection 2 H ∧
      ¬ SigmaAdmissible 2 H ∧
      (∀ β : H.Idx, ¬ SigmaElemStage 1 H β) ∧
      ¬ SigmaElemPiReflecting 1 3 H := by
  have hpi : ∀ k : Nat, PiReflecting k Hm := fun k φ ρ _ hb hs => full_refl φ ρ hb hs
  have hnc : ¬ SigmaCollection 2 Hm := fun hc => not_adm (adm_of_coll 2 Hm hc)
  exact ⟨Hm, M_wf, full_refl, hpi, (part3 Hm (hpi 2)).1, (part3 Hm (hpi 2)).2, hnc, not_adm,
    not_elem, fun hr => hnc (coll_of_refl 1 Hm hr)⟩

end OMA.P_mo_431655

theorem OMA.solution : type_of% @OMA.S_mo_431655.main :=
  ⟨OMA.P_mo_431655.part1, OMA.P_mo_431655.part2, OMA.P_mo_431655.part3, OMA.P_mo_431655.part4⟩
