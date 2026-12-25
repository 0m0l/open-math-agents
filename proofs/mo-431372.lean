import OMAStatements.S_mo_431372

namespace OMA.S_mo_431372.P
open OMA.S_mo_431372
universe u

section H
variable {M : SetStruct.{u}}
theorem h_neg (φ : Formula) (ρ : Nat → M.Dom) : Holds M (.neg φ) ρ ↔ ¬ Holds M φ ρ := Iff.rfl
theorem h_and (φ ψ : Formula) (ρ : Nat → M.Dom) : Holds M (.and φ ψ) ρ ↔ (Holds M φ ρ ∧ Holds M ψ ρ) := by
  show ¬ (Holds M φ ρ → ¬ Holds M ψ ρ) ↔ _
  exact ⟨fun h => ⟨Classical.byContradiction fun h1 => h fun h2 => absurd h2 h1,
    Classical.byContradiction fun h1 => h fun _ => h1⟩, fun ⟨h1, h2⟩ h => h h1 h2⟩
theorem h_or (φ ψ : Formula) (ρ : Nat → M.Dom) : Holds M (.or φ ψ) ρ ↔ (Holds M φ ρ ∨ Holds M ψ ρ) := by
  show (¬ Holds M φ ρ → Holds M ψ ρ) ↔ _
  exact ⟨fun h => (Classical.em (Holds M φ ρ)).elim Or.inl (fun h1 => Or.inr (h h1)),
    fun h h1 => h.elim (fun h2 => absurd h2 h1) id⟩
theorem h_iff (φ ψ : Formula) (ρ : Nat → M.Dom) : Holds M (.iff φ ψ) ρ ↔ (Holds M φ ρ ↔ Holds M ψ ρ) := by
  rw [Formula.iff, h_and]; exact ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun h => ⟨h.1, h.2⟩⟩
theorem h_ex (φ : Formula) (ρ : Nat → M.Dom) : Holds M (.ex φ) ρ ↔ ∃ a, Holds M φ (consEnv a ρ) := by
  show ¬ (∀ a, ¬ Holds M φ (consEnv a ρ)) ↔ _
  exact ⟨fun h => Classical.byContradiction fun h1 => h fun a ha => h1 ⟨a, ha⟩, fun ⟨a, ha⟩ h => h a ha⟩
theorem h_all (φ : Formula) (ρ : Nat → M.Dom) : Holds M (.all φ) ρ ↔ ∀ a, Holds M φ (consEnv a ρ) := Iff.rfl
theorem h_imp (φ ψ : Formula) (ρ : Nat → M.Dom) : Holds M (.imp φ ψ) ρ ↔ (Holds M φ ρ → Holds M ψ ρ) := Iff.rfl
theorem h_mem (i j : Nat) (ρ : Nat → M.Dom) : Holds M (.mem i j) ρ ↔ M.mem (ρ i) (ρ j) := Iff.rfl
theorem h_eq (i j : Nat) (ρ : Nat → M.Dom) : Holds M (.eq i j) ρ ↔ ρ i = ρ j := Iff.rfl
end H
theorem c0 {α : Type u} (x : α) (ρ : Nat → α) : consEnv x ρ 0 = x := rfl
theorem cS {α : Type u} (x : α) (ρ : Nat → α) (n : Nat) : consEnv x ρ (n + 1) = ρ n := rfl

section S1
variable (M : SetStruct.{u})

theorem lc_iff (x : M.Dom) : LeastClass M x ↔ IsSet M x ∧ ∀ y, M.mem y x → LeastClass M y :=
  ⟨fun h => by cases h with | intro _ h1 h2 => exact ⟨h1, h2⟩, fun ⟨h1, h2⟩ => .intro x h1 h2⟩

theorem lc_ind (C : M.Dom → Prop) (hC : ∀ x, IsSet M x → (∀ y, M.mem y x → C y) → C x) :
    ∀ x, LeastClass M x → C x := by
  intro x hx
  induction hx with
  | intro x hs _ ih => exact hC x hs ih

theorem bisim_isBisim : IsBisimulation M (Bisim M) := by
  intro x y ⟨R, hR, hxy⟩
  exact ⟨fun u hu => by obtain ⟨v, hv, huv⟩ := (hR x y hxy).1 u hu; exact ⟨v, hv, R, hR, huv⟩,
         fun v hv => by obtain ⟨u, hu, huv⟩ := (hR x y hxy).2 v hv; exact ⟨u, hu, R, hR, huv⟩⟩

theorem bisim_refl (x : M.Dom) : Bisim M x x :=
  ⟨Eq, fun _ _ h => h ▸ ⟨fun u hu => ⟨u, hu, rfl⟩, fun v hv => ⟨v, hv, rfl⟩⟩, rfl⟩

theorem bisim_symm {x y : M.Dom} (h : Bisim M x y) : Bisim M y x := by
  obtain ⟨R, hR, hxy⟩ := h
  exact ⟨fun a b => R b a, fun a b hab => ⟨(hR b a hab).2, (hR b a hab).1⟩, hxy⟩

theorem bisim_trans {x y z : M.Dom} (h1 : Bisim M x y) (h2 : Bisim M y z) : Bisim M x z := by
  obtain ⟨R₁, hR₁, hxy⟩ := h1
  obtain ⟨R₂, hR₂, hyz⟩ := h2
  refine ⟨fun a c => ∃ b, R₁ a b ∧ R₂ b c, fun a c ⟨b, hab, hbc⟩ => ?_, _, hxy, hyz⟩
  refine ⟨fun u hu => ?_, fun w hw => ?_⟩
  · rcases (hR₁ a b hab).1 u hu with ⟨v, hv, huv⟩
    rcases (hR₂ b c hbc).1 v hv with ⟨w, hw, hvw⟩
    exact ⟨w, hw, v, huv, hvw⟩
  · rcases (hR₂ b c hbc).2 w hw with ⟨v, hv, hvw⟩
    rcases (hR₁ a b hab).2 v hv with ⟨u, hu, huv⟩
    exact ⟨u, hu, v, huv, hvw⟩

def sq (x : SubI M) : (ScottQuot M).Dom := Quotient.mk (bisimSetoid M) x

theorem sq_mem (a b : SubI M) : (ScottQuot M).mem (sq M a) (sq M b) ↔ ∃ u, M.mem u b.1 ∧ Bisim M u a.1 :=
  Iff.rfl

theorem sq_eq (a b : SubI M) : sq M a = sq M b ↔ Bisim M a.1 b.1 :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem sq_rep (z : (ScottQuot M).Dom) : ∃ a, z = sq M a := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep z; exact ⟨a, rfl⟩

theorem lc_mem {x : SubI M} {u : M.Dom} (h : M.mem u x.1) : LeastClass M u := ((lc_iff M x.1).1 x.2).2 u h

theorem sq_ext (a b : (ScottQuot M).Dom) (h : Coext (ScottQuot M) a b) : a = b := by
  obtain ⟨x, rfl⟩ := sq_rep M a
  obtain ⟨y, rfl⟩ := sq_rep M b
  apply (sq_eq M x y).2
  let R : M.Dom → M.Dom → Prop := fun p q => Bisim M p q ∨ (p = x.1 ∧ q = y.1)
  refine ⟨R, fun p q hpq => ?_, Or.inr ⟨rfl, rfl⟩⟩
  rcases hpq with hb | ⟨rfl, rfl⟩
  · obtain ⟨h1, h2⟩ := bisim_isBisim M p q hb
    exact ⟨fun u hu => by obtain ⟨v, hv, huv⟩ := h1 u hu; exact ⟨v, hv, Or.inl huv⟩,
      fun v hv => by obtain ⟨u, hu, huv⟩ := h2 v hv; exact ⟨u, hu, Or.inl huv⟩⟩
  · refine ⟨fun u hu => ?_, fun v hv => ?_⟩
    · have := (h (sq M ⟨u, lc_mem M hu⟩)).1 ⟨u, hu, bisim_refl M u⟩
      obtain ⟨v, hv, hvu⟩ := this
      exact ⟨v, hv, Or.inl (bisim_symm M hvu)⟩
    · have := (h (sq M ⟨v, lc_mem M hv⟩)).2 ⟨v, hv, bisim_refl M v⟩
      obtain ⟨u, hu, huv⟩ := this
      exact ⟨u, hu, Or.inl huv⟩

theorem sq_wf : WellFounded (ScottQuot M).mem := by
  have key : ∀ v, LeastClass M v → ∀ h : LeastClass M v, Acc (ScottQuot M).mem (sq M ⟨v, h⟩) := by
    apply lc_ind M
    intro x _ ih h
    refine Acc.intro _ fun z hz => ?_
    obtain ⟨w, rfl⟩ := sq_rep M z
    obtain ⟨u, hu, huw⟩ := (sq_mem M w ⟨x, h⟩).1 hz
    have e : sq M w = sq M ⟨u, lc_mem M (x := ⟨x, h⟩) hu⟩ := (sq_eq M _ _).2 (bisim_symm M huw)
    rw [e]; exact ih u hu _
  exact ⟨fun z => by obtain ⟨a, rfl⟩ := sq_rep M z; exact key a.1 a.2 a.2⟩

theorem sq_reg (ρ : Nat → (ScottQuot M).Dom) : Holds (ScottQuot M) axiomRegularity ρ := by
  simp only [axiomRegularity, h_all, h_imp, h_ex, h_and, h_neg, h_mem, c0, cS]
  intro a ⟨x, hx⟩
  apply Classical.byContradiction
  intro hn
  have : ∀ y, Acc (ScottQuot M).mem y → ¬ (ScottQuot M).mem y a := by
    intro y hy
    induction hy with
    | intro y _ ih =>
      intro hya
      exact hn ⟨y, hya, fun z hz hza => ih z hz hza⟩
  exact this x ((sq_wf M).apply x) hx
end S1

end OMA.S_mo_431372.P

namespace OMA.S_mo_431372.P
open OMA.S_mo_431372
universe u

section S2
variable (M : SetStruct.{u}) (hST : SatisfiesST M)
include hST

theorem st_empty : ∃ r : M.Dom, IsSet M r ∧ ∀ z, ¬ M.mem z r := by
  obtain ⟨I, hI, _⟩ := hST.strongInfinity
  obtain ⟨r, hr, hm⟩ := hST.extentReplacement .bot (fun _ => I) I hI (fun _ _ _ h => h.elim)
  exact ⟨r, hr, fun z hz => by obtain ⟨_, _, h⟩ := (hm z).1 hz; exact h⟩

theorem st_pair (X Y : M.Dom) : ∃ p : M.Dom, IsSet M p ∧ ∀ z, M.mem z p ↔ z = X ∨ z = Y := by
  obtain ⟨r, hr, hre⟩ := st_empty M hST
  obtain ⟨P1, hP1, hP1m⟩ := hST.powerSet r hr
  obtain ⟨P2, hP2, hP2m⟩ := hST.powerSet P1 hP1
  have rP1 : M.mem r P1 := (hP1m r).2 ⟨hr, fun z hz => hz⟩
  have rP2 : M.mem r P2 := (hP2m r).2 ⟨hr, fun z hz => absurd hz (hre z)⟩
  have P1P2 : M.mem P1 P2 := (hP2m P1).2 ⟨hP1, fun z hz => hz⟩
  let φ : Formula := .or (.and (fmEmpty 1) (.eq 0 2)) (.and (.neg (fmEmpty 1)) (.eq 0 3))
  let ρ : Nat → M.Dom := consEnv X (consEnv Y (fun _ => X))
  have hφ : ∀ i v, Holds M φ (consEnv v (consEnv i ρ)) ↔
      ((∀ z, ¬ M.mem z i) ∧ v = X) ∨ ((¬ ∀ z, ¬ M.mem z i) ∧ v = Y) := by
    intro i v
    simp only [φ, fmEmpty, h_or, h_and, h_neg, h_all, h_mem, h_eq, c0, cS, ρ]
  have hfun : ExtentFunctional M φ ρ := by
    intro i v w h1 h2 z
    rw [hφ] at h1 h2
    have : v = w := by
      rcases h1 with ⟨a1, rfl⟩ | ⟨a1, rfl⟩ <;> rcases h2 with ⟨a2, rfl⟩ | ⟨a2, rfl⟩
      · rfl
      · exact absurd a1 a2
      · exact absurd a2 a1
      · rfl
    rw [this]
  obtain ⟨p, hp, hpm⟩ := hST.extentReplacement φ ρ P2 hP2 hfun
  refine ⟨p, hp, fun z => ?_⟩
  rw [hpm z]
  constructor
  · rintro ⟨i, _, h⟩
    rcases (hφ i z).1 h with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨r, rP2, (hφ r _).2 (Or.inl ⟨hre, rfl⟩)⟩
    · exact ⟨P1, P1P2, (hφ P1 _).2 (Or.inr ⟨fun h => h r rP1, rfl⟩)⟩

theorem st_quot : (∃ e : (ScottQuot M).Dom, ∀ x, ¬ (ScottQuot M).mem x e) ∧
    (∀ a b : (ScottQuot M).Dom, ∃ p, ∀ x, (ScottQuot M).mem x p ↔ x = a ∨ x = b) ∧
    (∀ a : (ScottQuot M).Dom, ∃ u, ∀ x, (ScottQuot M).mem x u ↔
        ∃ y, (ScottQuot M).mem x y ∧ (ScottQuot M).mem y a) := by
  refine ⟨?_, fun a b => ?_, fun a => ?_⟩
  · obtain ⟨r, hr, hre⟩ := st_empty M hST
    have hlc : LeastClass M r := (lc_iff M r).2 ⟨hr, fun y hy => absurd hy (hre y)⟩
    refine ⟨sq M ⟨r, hlc⟩, fun z hz => ?_⟩
    obtain ⟨w, rfl⟩ := sq_rep M z
    obtain ⟨u, hu, _⟩ := (sq_mem M w ⟨r, hlc⟩).1 hz
    exact hre u hu
  · obtain ⟨x, rfl⟩ := sq_rep M a
    obtain ⟨y, rfl⟩ := sq_rep M b
    obtain ⟨p, hp, hpm⟩ := st_pair M hST x.1 y.1
    have hlc : LeastClass M p := (lc_iff M p).2 ⟨hp, fun z hz => by
      rcases (hpm z).1 hz with rfl | rfl
      · exact x.2
      · exact y.2⟩
    refine ⟨sq M ⟨p, hlc⟩, fun z => ?_⟩
    obtain ⟨w, rfl⟩ := sq_rep M z
    rw [sq_mem, sq_eq, sq_eq]
    constructor
    · rintro ⟨t, ht, htw⟩
      rcases (hpm t).1 ht with rfl | rfl
      · exact Or.inl (bisim_symm M htw)
      · exact Or.inr (bisim_symm M htw)
    · rintro (h | h)
      · exact ⟨x.1, (hpm _).2 (Or.inl rfl), bisim_symm M h⟩
      · exact ⟨y.1, (hpm _).2 (Or.inr rfl), bisim_symm M h⟩
  · obtain ⟨x, rfl⟩ := sq_rep M a
    have hxs : IsSet M x.1 := ((lc_iff M x.1).1 x.2).1
    obtain ⟨u, hu, hum⟩ := hST.infiniteUnion x.1 hxs
    have hlc : LeastClass M u := (lc_iff M u).2 ⟨hu, fun z hz => by
      obtain ⟨y, hzy, hyx⟩ := (hum z).1 hz
      exact lc_mem M (x := ⟨y, lc_mem M hyx⟩) hzy⟩
    refine ⟨sq M ⟨u, hlc⟩, fun z => ?_⟩
    obtain ⟨w, rfl⟩ := sq_rep M z
    rw [sq_mem]
    constructor
    · rintro ⟨t, ht, htw⟩
      obtain ⟨y, hty, hyx⟩ := (hum t).1 ht
      have hylc : LeastClass M y := lc_mem M hyx
      exact ⟨sq M ⟨y, hylc⟩, (sq_mem M w ⟨y, hylc⟩).2 ⟨t, hty, htw⟩,
        (sq_mem M ⟨y, hylc⟩ x).2 ⟨y, hyx, bisim_refl M y⟩⟩
    · rintro ⟨Y, hzY, hYa⟩
      obtain ⟨yy, rfl⟩ := sq_rep M Y
      obtain ⟨t, ht, htw⟩ := (sq_mem M w yy).1 hzY
      obtain ⟨s, hs, hsy⟩ := (sq_mem M yy x).1 hYa
      obtain ⟨t', ht', ht't⟩ := (bisim_isBisim M s yy.1 hsy).2 t ht
      exact ⟨t', (hum t').2 ⟨s, ht', hs⟩, bisim_trans M ht't htw⟩
end S2

end OMA.S_mo_431372.P

namespace OMA.S_mo_431372.P
open OMA.S_mo_431372
universe u

theorem iso_holds {M N : SetStruct.{u}} (e : SetStructIso M N) :
    ∀ (φ : Formula) (ρ : Nat → M.Dom), Holds M φ ρ ↔ Holds N φ (fun n => e.toFun (ρ n))
  | .eq i j, ρ => by
      show ρ i = ρ j ↔ e.toFun (ρ i) = e.toFun (ρ j)
      constructor
      · intro h; rw [h]
      · intro h; rw [← e.left_inv (ρ i), h, e.left_inv]
  | .mem i j, ρ => e.map_mem (ρ i) (ρ j)
  | .bot, _ => Iff.rfl
  | .imp φ ψ, ρ => by
      show (Holds M φ ρ → Holds M ψ ρ) ↔ (Holds N φ _ → Holds N ψ _)
      rw [iso_holds e φ ρ, iso_holds e ψ ρ]
  | .all φ, ρ => by
      show (∀ x, Holds M φ (consEnv x ρ)) ↔ (∀ y, Holds N φ (consEnv y (fun n => e.toFun (ρ n))))
      have key : ∀ x, (fun n => e.toFun (consEnv x ρ n)) = consEnv (e.toFun x) (fun n => e.toFun (ρ n)) := by
        intro x; funext n; cases n <;> rfl
      constructor
      · intro h y
        have := (iso_holds e φ (consEnv (e.invFun y) ρ)).1 (h _)
        rw [key, e.right_inv] at this; exact this
      · intro h x
        have := h (e.toFun x)
        rw [← key] at this
        exact (iso_holds e φ (consEnv x ρ)).2 this

section S3
variable (M : SetStruct.{u}) (hZF : SatisfiesZF M) (hwf : WellFounded M.mem)

theorem zf_isSet (x : M.Dom) (hZF : SatisfiesZF M) : IsSet M x := by
  obtain ⟨p, hp⟩ := hZF.pairing x x; exact ⟨p, (hp x).2 (Or.inl rfl)⟩

theorem zf_lc (hZF : SatisfiesZF M) (hwf : WellFounded M.mem) (x : M.Dom) : LeastClass M x := by
  induction x using hwf.induction with
  | _ x ih => exact .intro x (zf_isSet M x hZF) ih

theorem zf_bisim (hZF : SatisfiesZF M) (hwf : WellFounded M.mem) (x : M.Dom) :
    ∀ y, Bisim M x y → x = y := by
  induction x using hwf.induction with
  | _ x ih =>
  intro y hxy
  apply hZF.extensionality
  intro z
  obtain ⟨h1, h2⟩ := bisim_isBisim M x y hxy
  constructor
  · intro hz
    obtain ⟨v, hv, hzv⟩ := h1 z hz
    rw [ih z hz v hzv]; exact hv
  · intro hz
    obtain ⟨w, hw, hwz⟩ := h2 z hz
    rw [← ih w hw z hwz]; exact hw

noncomputable def zfIso (hZF : SatisfiesZF M) (hwf : WellFounded M.mem) : SetStructIso (ScottQuot M) M where
  toFun := Quotient.lift (fun a : SubI M => a.1) (fun a b h => zf_bisim M hZF hwf a.1 b.1 h)
  invFun := fun x => sq M ⟨x, zf_lc M hZF hwf x⟩
  left_inv := fun z => by
    obtain ⟨a, rfl⟩ := sq_rep M z
    rfl
  right_inv := fun _ => rfl
  map_mem := fun z1 z2 => by
    obtain ⟨a, rfl⟩ := sq_rep M z1
    obtain ⟨b, rfl⟩ := sq_rep M z2
    show (∃ u, M.mem u b.1 ∧ Bisim M u a.1) ↔ M.mem a.1 b.1
    constructor
    · rintro ⟨u, hu, hua⟩; rw [← zf_bisim M hZF hwf u a.1 hua]; exact hu
    · intro h; exact ⟨a.1, h, bisim_refl M a.1⟩

/-! von Neumann stages and numerals inside a well-founded ZF model -/
noncomputable def zemp (hZF : SatisfiesZF M) : M.Dom := Classical.choose hZF.emptySet
theorem zemp_spec (hZF : SatisfiesZF M) (z : M.Dom) : ¬ M.mem z (zemp M hZF) := Classical.choose_spec hZF.emptySet z

theorem zf_insert (hZF : SatisfiesZF M) (x y : M.Dom) : ∃ s, ∀ z, M.mem z s ↔ M.mem z x ∨ z = y := by
  obtain ⟨p, hp⟩ := hZF.pairing y y
  obtain ⟨q, hq⟩ := hZF.pairing x p
  obtain ⟨u, hu⟩ := hZF.union q
  refine ⟨u, fun z => ?_⟩
  rw [hu z]
  constructor
  · rintro ⟨w, hzw, hwq⟩
    rcases (hq w).1 hwq with rfl | rfl
    · exact Or.inl hzw
    · exact Or.inr (((hp z).1 hzw).elim id id)
  · rintro (h | rfl)
    · exact ⟨x, h, (hq x).2 (Or.inl rfl)⟩
    · exact ⟨p, (hp z).2 (Or.inl rfl), (hq p).2 (Or.inr rfl)⟩

noncomputable def Vn (hZF : SatisfiesZF M) : Nat → M.Dom
  | 0 => zemp M hZF
  | n + 1 => Classical.choose (hZF.powerSet (Vn hZF n))
theorem Vn_succ (hZF : SatisfiesZF M) (n : Nat) (z : M.Dom) :
    M.mem z (Vn M hZF (n + 1)) ↔ Subset M z (Vn M hZF n) :=
  Classical.choose_spec (hZF.powerSet (Vn M hZF n)) z

noncomputable def Nn (hZF : SatisfiesZF M) : Nat → M.Dom
  | 0 => zemp M hZF
  | n + 1 => Classical.choose (zf_insert M hZF (Nn hZF n) (Nn hZF n))
theorem Nn_succ (hZF : SatisfiesZF M) (n : Nat) (z : M.Dom) :
    M.mem z (Nn M hZF (n + 1)) ↔ M.mem z (Nn M hZF n) ∨ z = Nn M hZF n :=
  Classical.choose_spec (zf_insert M hZF (Nn M hZF n) (Nn M hZF n)) z

theorem Nn_mem (hZF : SatisfiesZF M) : ∀ n z, M.mem z (Nn M hZF n) ↔ ∃ j, j < n ∧ z = Nn M hZF j
  | 0, z => ⟨fun h => absurd h (zemp_spec M hZF z), fun ⟨j, hj, _⟩ => absurd hj (Nat.not_lt_zero j)⟩
  | n + 1, z => by
      rw [Nn_succ, Nn_mem hZF n]
      constructor
      · rintro (⟨j, hj, rfl⟩ | rfl)
        · exact ⟨j, by omega, rfl⟩
        · exact ⟨n, by omega, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        by_cases h : j < n
        · exact Or.inl ⟨j, h, rfl⟩
        · have : j = n := by omega
          subst this; exact Or.inr rfl

theorem not_mem_self' (hwf : WellFounded M.mem) (x : M.Dom) : ¬ M.mem x x := by
  intro h
  have : ∀ y, Acc M.mem y → y ≠ x := fun y hy => by
    induction hy with
    | intro y _ ih => intro e; subst e; exact ih y h rfl
  exact this x (hwf.apply x) rfl

theorem Nn_inj (hZF : SatisfiesZF M) (hwf : WellFounded M.mem) (i j : Nat) (h : Nn M hZF i = Nn M hZF j) : i = j := by
  apply Classical.byContradiction
  intro hne
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · have := (Nn_mem M hZF j _).2 ⟨i, hl, rfl⟩; rw [h] at this; exact not_mem_self' M hwf _ this
  · have := (Nn_mem M hZF i _).2 ⟨j, hl, rfl⟩; rw [← h] at this; exact not_mem_self' M hwf _ this

def IsOrdZ (z : M.Dom) : Prop :=
  (∀ a b, M.mem a b → M.mem b z → M.mem a z) ∧ (∀ w, M.mem w z → ∀ a b, M.mem a b → M.mem b w → M.mem a w)

theorem Nn_ord (hZF : SatisfiesZF M) (n : Nat) : IsOrdZ M (Nn M hZF n) := by
  have tr : ∀ k, ∀ a b, M.mem a b → M.mem b (Nn M hZF k) → M.mem a (Nn M hZF k) := by
    intro k a b hab hb
    obtain ⟨j, hj, rfl⟩ := (Nn_mem M hZF k b).1 hb
    obtain ⟨i, hi, rfl⟩ := (Nn_mem M hZF j a).1 hab
    exact (Nn_mem M hZF k _).2 ⟨i, by omega, rfl⟩
  refine ⟨tr n, fun w hw => ?_⟩
  obtain ⟨j, _, rfl⟩ := (Nn_mem M hZF n w).1 hw
  exact tr j

theorem Nn_in_Vn (hZF : SatisfiesZF M) : ∀ n j, M.mem (Nn M hZF j) (Vn M hZF n) ↔ j < n
  | 0, j => ⟨fun h => absurd h (zemp_spec M hZF _), fun h => absurd h (Nat.not_lt_zero j)⟩
  | n + 1, j => by
      rw [Vn_succ]
      constructor
      · intro h
        apply Classical.byContradiction
        intro hj
        have := h (Nn M hZF n) ((Nn_mem M hZF j _).2 ⟨n, by omega, rfl⟩)
        exact absurd ((Nn_in_Vn hZF n n).1 this) (Nat.lt_irrefl n)
      · intro hj z hz
        obtain ⟨i, hi, rfl⟩ := (Nn_mem M hZF j z).1 hz
        exact (Nn_in_Vn hZF n i).2 (by omega)

theorem trans_sub_Nn (hZF : SatisfiesZF M) : ∀ n z, (∀ a b, M.mem a b → M.mem b z → M.mem a z) →
    (∀ w, M.mem w z → M.mem w (Nn M hZF n)) → ∃ k, k ≤ n ∧ z = Nn M hZF k
  | 0, z, _, hs => ⟨0, Nat.le_refl 0, hZF.extensionality _ _ fun w =>
      ⟨fun h => absurd (hs w h) (zemp_spec M hZF w), fun h => absurd h (zemp_spec M hZF w)⟩⟩
  | n + 1, z, ht, hs => by
      by_cases hn : M.mem (Nn M hZF n) z
      · refine ⟨n + 1, Nat.le_refl _, hZF.extensionality _ _ fun w => ⟨fun h => hs w h, fun h => ?_⟩⟩
        rcases (Nn_succ M hZF n w).1 h with h | rfl
        · exact ht w _ h hn
        · exact hn
      · obtain ⟨k, hk, e⟩ := trans_sub_Nn hZF n z ht (fun w hw => by
          rcases (Nn_succ M hZF n w).1 (hs w hw) with h | rfl
          · exact h
          · exact absurd hw hn)
        exact ⟨k, by omega, e⟩

theorem ord_in_Vn (hZF : SatisfiesZF M) : ∀ n z, IsOrdZ M z → M.mem z (Vn M hZF n) → ∃ j, j < n ∧ z = Nn M hZF j
  | 0, z, _, h => absurd h (zemp_spec M hZF z)
  | n + 1, z, ho, h => by
      rw [Vn_succ] at h
      have hs : ∀ w, M.mem w z → M.mem w (Nn M hZF n) := by
        intro w hw
        have hwo : IsOrdZ M w := ⟨ho.2 w hw, fun w' hw' => ho.2 w' (ho.1 w' w hw' hw)⟩
        obtain ⟨j, hj, rfl⟩ := ord_in_Vn hZF n w hwo (h w hw)
        exact (Nn_mem M hZF n _).2 ⟨j, hj, rfl⟩
      obtain ⟨k, hk, rfl⟩ := trans_sub_Nn M hZF n z ho.1 hs
      exact ⟨k, by omega, rfl⟩

theorem Nn_iff (hZF : SatisfiesZF M) (n : Nat) (z : M.Dom) :
    M.mem z (Nn M hZF n) ↔ M.mem z (Vn M hZF n) ∧ IsOrdZ M z := by
  constructor
  · intro h
    obtain ⟨j, hj, rfl⟩ := (Nn_mem M hZF n z).1 h
    exact ⟨(Nn_in_Vn M hZF n j).2 hj, Nn_ord M hZF j⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨j, hj, rfl⟩ := ord_in_Vn M hZF n z h2 h1
    exact (Nn_mem M hZF n _).2 ⟨j, hj, rfl⟩
end S3

end OMA.S_mo_431372.P

namespace OMA.S_mo_431372.P
open OMA.S_mo_431372
universe u

section S3b
variable (M : SetStruct.{u})

theorem Vn_chain (hZF : SatisfiesZF M) : ∀ n, ∃ c, (∀ z, M.mem z c ↔ ∃ k, k ≤ n ∧ z = Vn M hZF k)
  | 0 => by
      obtain ⟨p, hp⟩ := hZF.pairing (Vn M hZF 0) (Vn M hZF 0)
      refine ⟨p, fun z => ?_⟩
      rw [hp z]
      constructor
      · rintro (rfl | rfl) <;> exact ⟨0, Nat.le_refl 0, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        have : k = 0 := by omega
        subst this; exact Or.inl rfl
  | n + 1 => by
      obtain ⟨c, hc⟩ := Vn_chain hZF n
      obtain ⟨s, hs⟩ := zf_insert M hZF c (Vn M hZF (n + 1))
      refine ⟨s, fun z => ?_⟩
      rw [hs z, hc z]
      constructor
      · rintro (⟨k, hk, rfl⟩ | rfl)
        · exact ⟨k, by omega, rfl⟩
        · exact ⟨n + 1, Nat.le_refl _, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        by_cases h : k ≤ n
        · exact Or.inl ⟨k, h, rfl⟩
        · have : k = n + 1 := by omega
          subst this; exact Or.inr rfl

theorem chain_Vn (hZF : SatisfiesZF M) (hwf : WellFounded M.mem) (c : M.Dom)
    (hc : ∀ z, M.mem z c → (∀ t, ¬ M.mem t z) ∨ ∃ w, M.mem w c ∧ ∀ t, M.mem t z ↔ Subset M t w) :
    ∀ z, M.mem z c → ∃ k, z = Vn M hZF k := by
  intro z
  induction z using hwf.induction with
  | _ z ih =>
  intro hz
  rcases hc z hz with he | ⟨w, hw, hp⟩
  · exact ⟨0, hZF.extensionality _ _ fun t => ⟨fun h => absurd h (he t), fun h => absurd h (zemp_spec M hZF t)⟩⟩
  · have hwz : M.mem w z := (hp w).2 (fun t ht => ht)
    obtain ⟨k, rfl⟩ := ih w hwz hw
    exact ⟨k + 1, hZF.extensionality _ _ fun t => by rw [hp t, Vn_succ]⟩

def fTr (x : Nat) : Formula := .all (.all (.imp (.mem 1 0) (.imp (.mem 0 (x + 2)) (.mem 1 (x + 2)))))
def fOrdZ (x : Nat) : Formula := .and (fTr x) (.all (.imp (.mem 0 (x + 1)) (fTr 0)))
def fPsi : Formula :=
  .and (.ex (.and (.mem 1 0) (.all (.imp (.mem 0 1)
      (.or (fmEmpty 0) (.ex (.and (.mem 0 2) (fmPowerSet 1 0))))))))
    (.all (.iff (.mem 0 2) (.and (.mem 0 1) (fOrdZ 0))))

theorem h_fTr (ρ : Nat → M.Dom) (x : Nat) :
    Holds M (fTr x) ρ ↔ ∀ a b, M.mem a b → M.mem b (ρ x) → M.mem a (ρ x) := by
  simp only [fTr, h_all, h_imp, h_mem, c0, cS]
theorem h_fOrdZ (ρ : Nat → M.Dom) (x : Nat) : Holds M (fOrdZ x) ρ ↔ IsOrdZ M (ρ x) := by
  simp only [fOrdZ, h_and, h_fTr, h_all, h_imp, h_mem, c0, cS]
  exact Iff.rfl

theorem h_fPsi (ρ : Nat → M.Dom) (k y : M.Dom) :
    Holds M fPsi (consEnv y (consEnv k ρ)) ↔
      (∃ c, M.mem y c ∧ ∀ z, M.mem z c →
        (∀ t, ¬ M.mem t z) ∨ ∃ w, M.mem w c ∧ ∀ t, M.mem t z ↔ Subset M t w) ∧
      (∀ z, M.mem z k ↔ M.mem z y ∧ IsOrdZ M z) := by
  simp only [fPsi, fmEmpty, fmPowerSet, fmSubset, h_and, h_or, h_ex, h_all, h_imp, h_iff, h_neg,
    h_mem, h_fOrdZ, c0, cS]
  exact Iff.rfl

theorem zf_strongInf (hZF : SatisfiesZF M) (hwf : WellFounded M.mem) :
    ∃ I : M.Dom, IsSet M I ∧ ∀ x : M.Dom, M.mem x I ↔ ∃ n, x = Vn M hZF n := by
  obtain ⟨ω0, ⟨e0, he0, he0e⟩, hsucc⟩ := hZF.infinity
  have hN : ∀ n, M.mem (Nn M hZF n) ω0 := by
    intro n
    induction n with
    | zero =>
      have : e0 = Nn M hZF 0 := hZF.extensionality _ _ fun t =>
        ⟨fun h => absurd h (he0e t), fun h => absurd h (zemp_spec M hZF t)⟩
      rw [← this]; exact he0
    | succ n ih =>
      obtain ⟨s, hs, hsm⟩ := hsucc _ ih
      have : s = Nn M hZF (n + 1) := hZF.extensionality _ _ fun t => by rw [hsm t, Nn_succ]
      rw [← this]; exact hs
  let ρ : Nat → M.Dom := fun _ => ω0
  have psi_iff : ∀ k y, Holds M fPsi (consEnv y (consEnv k ρ)) ↔ ∃ n, y = Vn M hZF n ∧ k = Nn M hZF n := by
    intro k y
    rw [h_fPsi]
    constructor
    · rintro ⟨⟨c, hyc, hc⟩, hk⟩
      obtain ⟨n, rfl⟩ := chain_Vn M hZF hwf c hc y hyc
      exact ⟨n, rfl, hZF.extensionality _ _ fun z => by rw [hk z, Nn_iff]⟩
    · rintro ⟨n, rfl, rfl⟩
      obtain ⟨c, hc⟩ := Vn_chain M hZF n
      refine ⟨⟨c, (hc _).2 ⟨n, Nat.le_refl n, rfl⟩, fun z hz => ?_⟩, fun z => Nn_iff M hZF n z⟩
      obtain ⟨k, hk, rfl⟩ := (hc z).1 hz
      cases k with
      | zero => exact Or.inl (zemp_spec M hZF)
      | succ k => exact Or.inr ⟨Vn M hZF k, (hc _).2 ⟨k, by omega, rfl⟩, fun t => Vn_succ M hZF k t⟩
  obtain ⟨r, hr⟩ := hZF.replacement fPsi ρ ω0 (fun x y z h1 h2 => by
    obtain ⟨n1, rfl, e1⟩ := (psi_iff x y).1 h1
    obtain ⟨n2, rfl, e2⟩ := (psi_iff x z).1 h2
    rw [Nn_inj M hZF hwf n1 n2 (e1.symm.trans e2)])
  refine ⟨r, zf_isSet M r hZF, fun x => ?_⟩
  rw [hr x]
  constructor
  · rintro ⟨k, _, h⟩
    obtain ⟨n, rfl, _⟩ := (psi_iff k x).1 h
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨Nn M hZF n, hN n, (psi_iff _ _).2 ⟨n, rfl, rfl⟩⟩

theorem zf_st (hZF : SatisfiesZF M) (hwf : WellFounded M.mem) : SatisfiesST M := by
  have hs := fun x => zf_isSet M x hZF
  refine ⟨?_, fun a b _ _ => ?_, fun a _ => ?_, fun a _ => ?_, fun φ ρ a _ hf => ?_⟩
  · obtain ⟨I, hI, hIm⟩ := zf_strongInf M hZF hwf
    refine ⟨I, hI, fun x => ?_⟩
    rw [hIm x]
    constructor
    · rintro ⟨n, rfl⟩ v _ he hp
      induction n with
      | zero => exact he _ (hs _) (zemp_spec M hZF)
      | succ n ih =>
        exact hp _ _ (hs _) (hs _) ih (fun y => by rw [Vn_succ]; exact ⟨fun h => ⟨hs y, h⟩, fun h => h.2⟩)
    · intro h
      apply (hIm x).1
      apply h I hI
      · intro w _ hw
        exact (hIm w).2 ⟨0, hZF.extensionality _ _ fun t =>
          ⟨fun h => absurd h (hw t), fun h => absurd h (zemp_spec M hZF t)⟩⟩
      · intro w u _ _ hw hu
        obtain ⟨n, rfl⟩ := (hIm w).1 hw
        exact (hIm u).2 ⟨n + 1, hZF.extensionality _ _ fun t => by
          rw [hu t, Vn_succ]; exact ⟨fun h => h.2, fun h => ⟨hs t, h⟩⟩⟩
  · obtain ⟨p, hp⟩ := hZF.pairing a b
    obtain ⟨v, hv⟩ := hZF.union p
    refine ⟨v, hs v, fun x => ?_⟩
    rw [hv x]
    constructor
    · rintro ⟨y, hxy, hyp⟩
      rcases (hp y).1 hyp with rfl | rfl
      · exact Or.inl hxy
      · exact Or.inr hxy
    · rintro (h | h)
      · exact ⟨a, h, (hp a).2 (Or.inl rfl)⟩
      · exact ⟨b, h, (hp b).2 (Or.inr rfl)⟩
  · obtain ⟨v, hv⟩ := hZF.union a
    exact ⟨v, hs v, hv⟩
  · obtain ⟨p, hp⟩ := hZF.powerSet a
    exact ⟨p, hs p, fun x => by rw [hp x]; exact ⟨fun h => ⟨hs x, h⟩, fun h => h.2⟩⟩
  · obtain ⟨r, hr⟩ := hZF.replacement φ ρ a (fun x y z h1 h2 => hZF.extensionality _ _ (hf x y z h1 h2))
    exact ⟨r, hs r, hr⟩

theorem part3 (hZF : SatisfiesZF M) (hwf : WellFounded M.mem) :
    SatisfiesST M ∧ (∀ x : M.Dom, LeastClass M x) ∧
    (∃ e : SetStructIso (ScottQuot M) M,
      ∀ (φ : Formula) (ρ : Nat → (ScottQuot M).Dom),
        Holds (ScottQuot M) φ ρ ↔ Holds M φ (fun n => e.toFun (ρ n))) ∧
    ((∀ ρ, Holds M (.neg axiomAC) ρ) → (∀ ρ, Holds (ScottQuot M) (.neg axiomAC) ρ)) ∧
    ((∀ ρ, Holds M (.neg axiomCH) ρ) → (∀ ρ, Holds (ScottQuot M) (.neg axiomCH) ρ)) := by
  refine ⟨zf_st M hZF hwf, zf_lc M hZF hwf, ⟨zfIso M hZF hwf, iso_holds _⟩,
    fun h ρ => (iso_holds (zfIso M hZF hwf) _ ρ).2 (h _), fun h ρ => (iso_holds (zfIso M hZF hwf) _ ρ).2 (h _)⟩
end S3b

end OMA.S_mo_431372.P

namespace OMA.S_mo_431372.P
open OMA.S_mo_431372

/-! A well-founded model of ZF in `Type 1`: well-founded trees indexed by small types,
modulo extensional equivalence. -/
inductive PS : Type 1
  | mk (α : Type) (f : α → PS) : PS

def PS.idx : PS → Type
  | .mk α _ => α
def PS.fn : (t : PS) → t.idx → PS
  | .mk _ f => f

def peq : PS → PS → Prop
  | .mk _ f, .mk _ g => (∀ a, ∃ b, peq (f a) (g b)) ∧ (∀ b, ∃ a, peq (f a) (g b))

theorem peq_refl : ∀ t : PS, peq t t
  | .mk _ f => ⟨fun a => ⟨a, peq_refl (f a)⟩, fun b => ⟨b, peq_refl (f b)⟩⟩

theorem peq_symm : ∀ s t : PS, peq s t → peq t s
  | .mk _ f, .mk _ g, ⟨h1, h2⟩ =>
      ⟨fun b => by obtain ⟨a, ha⟩ := h2 b; exact ⟨a, peq_symm _ _ ha⟩,
       fun a => by obtain ⟨b, hb⟩ := h1 a; exact ⟨b, peq_symm _ _ hb⟩⟩

theorem peq_trans : ∀ s t r : PS, peq s t → peq t r → peq s r
  | .mk _ f, .mk _ g, .mk _ k, ⟨a1, a2⟩, ⟨b1, b2⟩ =>
      ⟨fun n => by
        obtain ⟨m, hm⟩ := a1 n
        obtain ⟨l, hl⟩ := b1 m
        exact ⟨l, peq_trans _ _ _ hm hl⟩,
       fun l => by
        obtain ⟨m, hm⟩ := b2 l
        obtain ⟨n, hn⟩ := a2 m
        exact ⟨n, peq_trans _ _ _ hn hm⟩⟩

def memP (a : PS) : PS → Prop
  | .mk _ g => ∃ b, peq a (g b)

theorem memP_congr {a a' b b' : PS} (ha : peq a a') (hb : peq b b') (h : memP a b) : memP a' b' := by
  cases b with
  | mk β g =>
    cases b' with
    | mk γ g' =>
      obtain ⟨n, hn⟩ := h
      obtain ⟨m, hm⟩ := hb.1 n
      exact ⟨m, peq_trans _ _ _ (peq_symm _ _ ha) (peq_trans _ _ _ hn hm)⟩

def psetoid : Setoid PS := ⟨peq, ⟨peq_refl, fun h => peq_symm _ _ h, fun h1 h2 => peq_trans _ _ _ h1 h2⟩⟩

def ZQ : Type 1 := Quotient psetoid

def memZ : ZQ → ZQ → Prop :=
  Quotient.lift₂ (s₁ := psetoid) (s₂ := psetoid) memP (fun _ _ _ _ h1 h2 =>
    propext ⟨memP_congr h1 h2, memP_congr (peq_symm _ _ h1) (peq_symm _ _ h2)⟩)

def qz (t : PS) : ZQ := Quotient.mk psetoid t

theorem qz_eq {s t : PS} : qz s = qz t ↔ peq s t := ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem zrep (z : ZQ) : ∃ t, z = qz t := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep z; exact ⟨a, rfl⟩

theorem memZ_qz (z : ZQ) (t : PS) : memZ z (qz t) ↔ ∃ i : t.idx, z = qz (t.fn i) := by
  obtain ⟨a, rfl⟩ := zrep z
  cases t with
  | mk α f =>
    show (∃ b, peq a (f b)) ↔ _
    exact ⟨fun ⟨n, h⟩ => ⟨n, Quotient.sound h⟩, fun ⟨n, h⟩ => ⟨n, Quotient.exact h⟩⟩

def zModel : SetStruct.{1} := ⟨ZQ, memZ⟩

theorem z_ext (x y : ZQ) (h : ∀ z, memZ z x ↔ memZ z y) : x = y := by
  obtain ⟨s, rfl⟩ := zrep x
  obtain ⟨t, rfl⟩ := zrep y
  cases s with
  | mk α f =>
    cases t with
    | mk β g =>
      apply Quotient.sound
      refine ⟨fun n => ?_, fun m => ?_⟩
      · obtain ⟨m, hm⟩ := (memZ_qz _ (.mk β g)).1 ((h _).1 ((memZ_qz _ (.mk α f)).2 ⟨n, rfl⟩))
        exact ⟨m, qz_eq.1 hm⟩
      · obtain ⟨n, hn⟩ := (memZ_qz _ (.mk α f)).1 ((h _).2 ((memZ_qz _ (.mk β g)).2 ⟨m, rfl⟩))
        exact ⟨n, qz_eq.1 hn.symm⟩

theorem z_wf : WellFounded memZ := by
  have : ∀ t : PS, Acc memZ (qz t) := by
    intro t
    induction t with
    | mk α f ih =>
      exact Acc.intro _ fun z hz => by
        obtain ⟨n, rfl⟩ := (memZ_qz z (.mk α f)).1 hz
        exact ih n
  exact ⟨fun z => by obtain ⟨t, rfl⟩ := zrep z; exact this t⟩

def succT (t : PS) : PS := .mk (Option t.idx) (fun o => match o with
  | none => t
  | some i => t.fn i)

def zN : Nat → PS
  | 0 => .mk Empty (fun e => e.elim)
  | n + 1 => succT (zN n)

theorem z_empty (z : ZQ) : ¬ memZ z (qz (zN 0)) := by
  intro h
  obtain ⟨i, _⟩ := (memZ_qz z (zN 0)).1 h
  exact i.elim

theorem z_succ (t : PS) (z : ZQ) : memZ z (qz (succT t)) ↔ memZ z (qz t) ∨ z = qz t := by
  rw [memZ_qz, memZ_qz]
  constructor
  · rintro ⟨o, rfl⟩
    cases o with
    | none => exact Or.inr rfl
    | some i => exact Or.inl ⟨i, rfl⟩
  · rintro (⟨i, rfl⟩ | rfl)
    · exact ⟨some i, rfl⟩
    · exact ⟨none, rfl⟩

open Classical in
theorem z_ZF : SatisfiesZF zModel := by
  refine ⟨fun a b h => z_ext a b h, fun a ⟨x, hx⟩ => ?_, ⟨qz (zN 0), z_empty⟩, fun a b => ?_, fun a => ?_,
    fun a => ?_, ?_, fun φ ρ a hf => ?_⟩
  · -- regularity
    apply Classical.byContradiction
    intro hn
    have : ∀ y, Acc memZ y → ¬ memZ y a := by
      intro y hy
      induction hy with
      | intro y _ ih =>
        intro hya
        exact hn ⟨y, hya, fun z hz hza => ih z hz hza⟩
    exact this x (z_wf.apply x) hx
  · obtain ⟨s, rfl⟩ := zrep a
    obtain ⟨t, rfl⟩ := zrep b
    refine ⟨qz (.mk Bool (fun b => if b then s else t)), fun z => ?_⟩
    refine (memZ_qz z _).trans ?_
    constructor
    · rintro ⟨i, rfl⟩
      cases i
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rintro (rfl | rfl)
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
  · obtain ⟨t, rfl⟩ := zrep a
    refine ⟨qz (.mk ((i : t.idx) × (t.fn i).idx) (fun p => (t.fn p.1).fn p.2)), fun z => ?_⟩
    refine (memZ_qz z _).trans ?_
    constructor
    · rintro ⟨⟨i, j⟩, rfl⟩
      exact ⟨qz (t.fn i), (memZ_qz _ _).2 ⟨j, rfl⟩, (memZ_qz _ _).2 ⟨i, rfl⟩⟩
    · rintro ⟨y, hzy, hyt⟩
      obtain ⟨i, rfl⟩ := (memZ_qz y t).1 hyt
      obtain ⟨j, rfl⟩ := (memZ_qz z _).1 hzy
      exact ⟨⟨i, j⟩, rfl⟩
  · obtain ⟨t, rfl⟩ := zrep a
    refine ⟨qz (.mk (t.idx → Prop) (fun P => .mk {i // P i} (fun i => t.fn i.1))), fun z => ?_⟩
    refine (memZ_qz z _).trans ?_
    constructor
    · rintro ⟨P, rfl⟩ w hw
      obtain ⟨i, rfl⟩ := (memZ_qz w _).1 hw
      exact (memZ_qz _ t).2 ⟨i.1, rfl⟩
    · intro hs
      refine ⟨fun i => memZ (qz (t.fn i)) z, z_ext _ _ fun w => ?_⟩
      refine Iff.trans ?_ (memZ_qz w _).symm
      constructor
      · intro hw
        obtain ⟨i, rfl⟩ := (memZ_qz w t).1 (hs w hw)
        exact ⟨⟨i, hw⟩, rfl⟩
      · rintro ⟨i, rfl⟩
        exact i.2
  · have hom : ∀ x, memZ x (qz (.mk Nat zN)) ↔ ∃ m : Nat, x = qz (zN m) := fun x => memZ_qz x _
    refine ⟨qz (.mk Nat zN), ⟨qz (zN 0), (hom _).2 ⟨0, rfl⟩, z_empty⟩, fun x hx => ?_⟩
    obtain ⟨n, rfl⟩ := (hom x).1 hx
    exact ⟨qz (zN (n + 1)), (hom _).2 ⟨n + 1, rfl⟩, fun z => z_succ (zN n) z⟩
  · obtain ⟨t, rfl⟩ := zrep a
    let S := {i : t.idx // ∃ y : ZQ, Holds zModel φ (consEnv y (consEnv (qz (t.fn i)) ρ))}
    have hc : ∀ i : S, ∃ r : PS, Holds zModel φ (consEnv (qz r) (consEnv (qz (t.fn i.1)) ρ)) := by
      intro i
      obtain ⟨y, hy⟩ := i.2
      obtain ⟨r, rfl⟩ := zrep y
      exact ⟨r, hy⟩
    refine ⟨qz (.mk S (fun i => Classical.choose (hc i))), fun y => ?_⟩
    refine (memZ_qz y _).trans ?_
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨qz (t.fn i.1), (memZ_qz _ t).2 ⟨i.1, rfl⟩, Classical.choose_spec (hc i)⟩
    · rintro ⟨x, hx, hφ⟩
      obtain ⟨i, rfl⟩ := (memZ_qz x t).1 hx
      let j : S := ⟨i, y, hφ⟩
      exact ⟨j, hf _ _ _ hφ (Classical.choose_spec (hc j))⟩

theorem part4 : ∃ M : SetStruct.{1},
    SatisfiesZF M ∧ WellFounded M.mem ∧ SatisfiesST M ∧
    (∀ x : M.Dom, LeastClass M x) ∧
    (∀ a b : (ScottQuot M).Dom, Coext (ScottQuot M) a b → a = b) ∧
    WellFounded (ScottQuot M).mem :=
  ⟨zModel, z_ZF, z_wf, zf_st zModel z_ZF z_wf, zf_lc zModel z_ZF z_wf, sq_ext zModel, sq_wf zModel⟩

def toyMem (x y : Nat) : Prop := (x = 0 ∧ y = 2) ∨ (x = 3 ∧ y = 3)
def toy : SetStruct.{0} := ⟨Nat, toyMem⟩

theorem part5 : ∃ M : SetStruct.{0},
    (∃ a b : M.Dom, a ≠ b ∧ Coext M a b) ∧
    (∃ q : M.Dom, M.mem q q ∧ ¬ LeastClass M q) ∧
    (∃ x : M.Dom, LeastClass M x) ∧
    (∀ a b : (ScottQuot M).Dom, Coext (ScottQuot M) a b → a = b) ∧
    WellFounded (ScottQuot M).mem := by
  have h0 : ∀ z : Nat, ¬ toyMem z 0 := fun z h => by
    rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
  have h1 : ∀ z : Nat, ¬ toyMem z 1 := fun z h => by
    rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
  have h33 : toyMem 3 3 := Or.inr ⟨rfl, rfl⟩
  have h02 : toyMem 0 2 := Or.inl ⟨rfl, rfl⟩
  have hne : (0 : Nat) ≠ 1 := by decide
  refine ⟨toy, ⟨(0 : Nat), (1 : Nat), hne, fun z => ⟨fun h => absurd h (h0 z), fun h => absurd h (h1 z)⟩⟩,
    ⟨(3 : Nat), h33, ?_⟩, ⟨(0 : Nat), ?_⟩, sq_ext toy, sq_wf toy⟩
  · intro h
    have : ∀ x : toy.Dom, LeastClass toy x → x ≠ (3 : Nat) := lc_ind toy _ fun x _ ih e => by
      subst e; exact ih (3 : Nat) h33 rfl
    exact this _ h rfl
  · exact (lc_iff toy _).2 ⟨⟨(2 : Nat), h02⟩, fun y hy => absurd hy (h0 y)⟩

theorem main' : type_of% @OMA.S_mo_431372.main :=
  ⟨fun M => ⟨lc_iff M, fun C hC x hx => lc_ind M C hC x hx, sq_ext M, sq_wf M, sq_reg M⟩,
   fun M h => st_quot M h, fun M hZF hwf => part3 M hZF hwf, part4, part5⟩

end OMA.S_mo_431372.P

theorem OMA.solution : type_of% @OMA.S_mo_431372.main := OMA.S_mo_431372.P.main'
