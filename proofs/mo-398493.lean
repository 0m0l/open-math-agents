import OMAStatements.S_mo_398493

namespace OMA.X_mo_398493

open OMA.S_mo_398493

private abbrev natAlg : Arith ℕ := ⟨0,Nat.succ,Nat.add,Nat.mul⟩

private abbrev standard : Model where
  W := Unit
  rel := fun _ _ => True
  refl := fun _ => trivial
  trans := fun _ _ => trivial
  D := fun _ => ℕ
  ar := fun _ => natAlg
  push := fun _ x => x
  push_id := by intros; rfl
  push_comp := by intros; rfl
  push_zero := by intros; rfl
  push_succ := by intros; rfl
  push_add := by intros; rfl
  push_mul := by intros; rfl

private inductive Stage where
  | base
  | leaf (b : Bool)

private abbrev rel : Stage → Stage → Prop
  | .base, _ => True
  | .leaf _, .base => False
  | .leaf b, .leaf c => b = c

private abbrev fibre : Stage → Type
  | .base => Bool → ℕ
  | .leaf _ => ℕ

private abbrev ops : (w : Stage) → Arith (fibre w)
  | .base => ⟨fun _ => 0, fun x i => (x i).succ, fun x y i => x i + y i,
      fun x y i => x i * y i⟩
  | .leaf _ => natAlg

private abbrev send : {w v : Stage} → rel w v → fibre w → fibre v
  | .base, .base, _, x => x
  | .base, .leaf b, _, x => x b
  | .leaf _, .base, h, _ => h.elim
  | .leaf _, .leaf _, _, x => x

private abbrev fork : Model where
  W := Stage
  rel := rel
  refl := by intro w; cases w <;> simp [rel]
  trans := by intro w v u; cases w <;> cases v <;> cases u <;> simp [rel]; exact Eq.trans
  D := fibre
  ar := ops
  push := send
  push_id := by intro w; cases w <;> intros <;> rfl
  push_comp := by
    intro w v u h k x
    cases w <;> cases v <;> cases u <;> first | rfl | exact h.elim | exact k.elim | exact congrArg x k
  push_zero := by intro w v h; cases w <;> cases v <;> first | rfl | exact h.elim
  push_succ := by intro w v h x; cases w <;> cases v <;> first | rfl | exact h.elim
  push_add := by intro w v h x y; cases w <;> cases v <;> first | rfl | exact h.elim
  push_mul := by intro w v h x y; cases w <;> cases v <;> first | rfl | exact h.elim

private def truth : Formula → (ℕ → ℕ) → Prop
  | .eq s t, ρ => val natAlg ρ s = val natAlg ρ t
  | .bot, _ => False
  | .conj p q, ρ => truth p ρ ∧ truth q ρ
  | .disj p q, ρ => truth p ρ ∨ truth q ρ
  | .impl p q, ρ => truth p ρ → truth q ρ
  | .all p, ρ => ∀ x, truth p (cons x ρ)
  | .ex p, ρ => ∃ x, truth p (cons x ρ)

private theorem stdIff (p : Formula) (ρ : ℕ → ℕ) :
    Forces standard p () ρ ↔ truth p ρ := by
  induction p generalizing ρ <;> simp [Forces,truth,standard, *,Function.comp_def]

private theorem atLeaf (p : Formula) (b : Bool) (ρ : ℕ → ℕ) :
    Forces fork p (.leaf b) ρ ↔ truth p ρ := by
  induction p generalizing ρ with
  | eq | bot => rfl
  | conj p q ih jh => exact and_congr (ih _) (jh _)
  | disj p q ih jh => exact or_congr (ih _) (jh _)
  | ex p ih => exact exists_congr fun _ => ih _
  | impl p q ih jh =>
    constructor
    · intro h ht
      exact (jh _).mp (h (.leaf b) rfl ((ih _).mpr ht))
    · intro h v k hp
      cases v with
      | base => exact k.elim
      | leaf c =>
        change b = c at k
        subst c
        exact (jh _).mpr (h ((ih _).mp hp))
  | all p ih =>
    constructor
    · intro h x; exact (ih _).mp (h (.leaf b) rfl x)
    · intro h v k x
      cases v with
      | base => exact k.elim
      | leaf c =>
        change b = c at k
        subst c
        exact (ih _).mpr (h x)

private def coord (b : Bool) (ρ : ℕ → Bool → ℕ) := fun i => ρ i b

private theorem coordCons (x : Bool → ℕ) (ρ : ℕ → Bool → ℕ) (b : Bool) :
    coord b (cons x ρ) = cons (x b) (coord b ρ) := by
  funext n; cases n <;> rfl

private theorem coordVal (s : Term) (ρ : ℕ → Bool → ℕ) (b : Bool) :
    val (ops .base) ρ s b = val natAlg (coord b ρ) s := by
  induction s <;> simp [val,ops,natAlg,coord, *]

private theorem atBase (p : Formula) (hd : NoOr p) (ρ : ℕ → Bool → ℕ) :
    Forces fork p .base ρ ↔ ∀ b, truth p (coord b ρ) := by
  induction p generalizing ρ with
  | eq s t =>
    change val (ops .base) ρ s = val (ops .base) ρ t ↔ _
    constructor
    · intro h b
      exact (coordVal s ρ b).symm.trans ((congrFun h b).trans (coordVal t ρ b))
    · intro h; exact funext fun b => (coordVal s ρ b).trans ((h b).trans (coordVal t ρ b).symm)
  | bot => exact ⟨False.elim,fun h => h false⟩
  | disj => exact hd.elim
  | conj p q ih jh =>
    exact ⟨fun h b => ⟨(ih hd.1 _).mp h.1 b,(jh hd.2 _).mp h.2 b⟩,
      fun h => ⟨(ih hd.1 _).mpr fun b => (h b).1,(jh hd.2 _).mpr fun b => (h b).2⟩⟩
  | impl p q ih jh =>
    constructor
    · intro h b hp
      exact (atLeaf _ _ _).mp (h (.leaf b) trivial ((atLeaf _ _ _).mpr hp))
    · intro h v k hp
      cases v with
      | base =>
        exact (jh hd.2 _).mpr fun b => h b ((ih hd.1 _).mp hp b)
      | leaf b =>
        exact (atLeaf _ _ _).mpr (h b ((atLeaf _ _ _).mp hp))
  | all p ih =>
    constructor
    · intro h b x
      exact (atLeaf _ _ _).mp (h (.leaf b) trivial x)
    · intro h v k x
      cases v with
      | base =>
        apply (ih hd _).mpr
        intro b; rw [coordCons]; exact h b (x b)
      | leaf b => exact (atLeaf _ _ _).mpr (h b x)
  | ex p ih =>
    constructor
    · rintro ⟨x,hx⟩ b
      exact ⟨x b,coordCons x ρ b ▸ (ih hd _).mp hx b⟩
    · intro h
      choose x hx using (show ∀ b, ∃ n, truth p (cons n (coord b ρ)) from h)
      refine ⟨x,(ih hd _).mpr ?_⟩
      intro b; rw [coordCons]; exact hx b

private theorem stdRob : Robinson standard := by
  intro w
  exact ⟨Nat.succ_injective,Nat.succ_ne_zero,
    fun x h => ⟨x.pred,(Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero (h w trivial))).symm⟩,
    Nat.add_zero,Nat.add_succ,Nat.mul_zero,Nat.mul_succ⟩

private theorem stdInd : Induction standard := by
  intro p w ρ h₀ hs x
  induction x with
  | zero => exact h₀
  | succ x ih => exact hs w trivial x ih

private theorem forkRob : Robinson fork := by
  intro w
  cases w with
  | leaf b =>
    exact ⟨Nat.succ_injective,Nat.succ_ne_zero,
      fun x h => ⟨x.pred,(Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero (h (.leaf b) rfl))).symm⟩,
      Nat.add_zero,Nat.add_succ,Nat.mul_zero,Nat.mul_succ⟩
  | base =>
    refine ⟨fun _ _ h => funext fun b => Nat.succ_injective (congrFun h b),
      fun x h => Nat.succ_ne_zero _ (congrFun h false), ?_, ?_, ?_, ?_, ?_⟩
    · intro x h
      exact ⟨fun b => (x b).pred,funext fun b =>
        (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero (h (.leaf b) trivial))).symm⟩
    · intro x; funext b; exact Nat.add_zero _
    · intro x y; funext b; exact Nat.add_succ _ _
    · intro x; funext b; exact Nat.mul_zero _
    · intro x y; funext b; exact Nat.mul_succ _ _

private theorem forkStrong : StrongInduction fork := by
  intro p w ρ step
  have leafInd (b : Bool) (h : fork.rel w (.leaf b)) (m : ℕ) :
      Forces fork p (.leaf b) (cons m (fork.push h ∘ ρ)) := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      apply step (.leaf b) h m
      intro u k y hy
      cases u with
      | base => exact k.elim
      | leaf c =>
        change b = c at k
        subst c
        obtain ⟨z,hz⟩ := hy
        change y + z.succ = m at hz
        exact ih y (hz ▸ Nat.lt_add_of_pos_right (Nat.succ_pos z))
  cases w with
  | leaf b => exact leafInd b rfl
  | base =>
    have aux (m : ℕ) : ∀ x : Bool → ℕ, x false = m → Forces fork p .base (cons x ρ) := by
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro x hx
        apply step .base trivial x
        intro u k y hy
        cases u with
        | leaf b => exact leafInd b trivial y
        | base =>
          obtain ⟨z,hz⟩ := hy
          have ht := congrFun hz false
          change y false + (z false).succ = x false at ht
          exact ih (y false) (by omega) y rfl
    exact fun x => aux (x false) x rfl

private theorem forkNotInd : ¬ Induction fork := by
  intro hi
  let p := Formula.disj (.eq (.var 0) .zero) (.ex (.eq (.var 1) (.succ (.var 0))))
  let x : Bool → ℕ := fun b => if b then 1 else 0
  have h : x = (fun _ => 0) ∨ ∃ y : Bool → ℕ, x = (fun b => (y b).succ) :=
    hi p .base (fun _ _ => 0) (Or.inl rfl) (fun _ _ v _ => Or.inr ⟨v,rfl⟩) x
  rcases h with h | ⟨y,h⟩
  · have he := congrFun h true; simp [x] at he
  · have he := congrFun h false; simp [x] at he

end OMA.X_mo_398493

open OMA.S_mo_398493 OMA.X_mo_398493 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_398493.main) := by
  rintro ⟨Γ,free,hΓ⟩
  have hs := ((hΓ standard).mpr ⟨stdRob,stdInd⟩).2.2
  apply forkNotInd
  apply ((hΓ fork).mp ⟨forkRob,forkStrong,?_⟩).2
  intro p hp w ρ
  cases w with
  | base => exact (atBase p (free p hp) ρ).mpr fun b => (stdIff _ _).mp (hs p hp () _)
  | leaf b => exact (atLeaf _ _ _).mpr ((stdIff _ _).mp (hs p hp () _))

