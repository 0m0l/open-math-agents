import OMAStatements.S_mo_487352
import Mathlib

open OMA.S_mo_487352

universe u

private lemma le1_unfold (α β : Ordinal.{u}) :
    le1 α β ↔
      α ≤ β ∧
      ∀ (n k : ℕ) (φ : PosQF (n + k)) (p : Fin n → Ordinal.{u}),
        (∀ i, p i < α) →
        (∃ w : Fin k → Ordinal.{u},
          (∀ j, w j < β) ∧
          evalQF (fun x y => y < β ∧ le1 x y) (envAppend p w) φ) →
        (∃ w' : Fin k → Ordinal.{u},
          (∀ j, w' j < α) ∧
          evalQF (fun x y => y < β ∧ le1 x y) (envAppend p w') φ) := by
  let r : Ordinal.{u} → Ordinal.{u} → Prop := InvImage (· < ·) (fun x : Ordinal.{u} => x)
  have hwf : WellFounded r := InvImage.wf (fun x : Ordinal.{u} => x) wellFounded_lt
  let F : (b : Ordinal.{u}) → ((y : Ordinal.{u}) → r y b → Ordinal.{u} → Prop) →
      Ordinal.{u} → Prop := fun b rec a =>
    a ≤ b ∧
    ∀ (n k : ℕ) (φ : PosQF (n + k)) (p : Fin n → Ordinal.{u}),
      (∀ i, p i < a) →
      (∃ w : Fin k → Ordinal.{u},
        (∀ j, w j < b) ∧
        evalQF (fun x y => if hy : y < b then rec y hy x else False) (envAppend p w) φ) →
      (∃ w' : Fin k → Ordinal.{u},
        (∀ j, w' j < a) ∧
        evalQF (fun x y => if hy : y < b then rec y hy x else False) (envAppend p w') φ)
  have hdef : ∀ x y : Ordinal.{u}, le1 x y = hwf.fix F y x := fun _ _ => rfl
  have hstep : hwf.fix F β α = F β (fun y _ => hwf.fix F y) α :=
    congrFun (WellFounded.fix_eq hwf F β) α
  have hrel : (fun x y : Ordinal.{u} => if hy : y < β then hwf.fix F y x else False) =
      (fun x y : Ordinal.{u} => y < β ∧ le1 x y) := by
    funext x y
    by_cases h : y < β <;> simp [h, hdef]
  change hwf.fix F β α ↔ _
  rw [hstep]
  dsimp only [F]
  rw [hrel]

private lemma evalQF_mono {m : ℕ} {r₁ r₂ : Ordinal.{u} → Ordinal.{u} → Prop}
    (hr : ∀ x y, r₁ x y → r₂ x y) (v : Fin m → Ordinal.{u}) :
    ∀ φ : PosQF m, evalQF r₁ v φ → evalQF r₂ v φ
  | .top, _ => trivial
  | .bot, h => h
  | .atom (.eqZero _), h => h
  | .atom (.neZero _), h => h
  | .atom (.eqAdd _ _ _), h => h
  | .atom (.neAdd _ _ _), h => h
  | .atom (.le _ _), h => h
  | .atom (.lt _ _), h => h
  | .atom (.le1 _ _), h => hr _ _ h
  | .and φ ψ, ⟨h1, h2⟩ => ⟨evalQF_mono hr v φ h1, evalQF_mono hr v ψ h2⟩
  | .or φ ψ, h => h.elim (fun h1 => Or.inl (evalQF_mono hr v φ h1))
                         (fun h2 => Or.inr (evalQF_mono hr v ψ h2))

private lemma evalQF_congr_on {m : ℕ} {r₁ r₂ : Ordinal.{u} → Ordinal.{u} → Prop}
    (v : Fin m → Ordinal.{u})
    (hr : ∀ i j : Fin m, r₁ (v i) (v j) ↔ r₂ (v i) (v j)) :
    ∀ φ : PosQF m, evalQF r₁ v φ ↔ evalQF r₂ v φ
  | .top => Iff.rfl
  | .bot => Iff.rfl
  | .atom (.eqZero _) => Iff.rfl
  | .atom (.neZero _) => Iff.rfl
  | .atom (.eqAdd _ _ _) => Iff.rfl
  | .atom (.neAdd _ _ _) => Iff.rfl
  | .atom (.le _ _) => Iff.rfl
  | .atom (.lt _ _) => Iff.rfl
  | .atom (.le1 i j) => hr i j
  | .and φ ψ => and_congr (evalQF_congr_on v hr φ) (evalQF_congr_on v hr ψ)
  | .or φ ψ => or_congr (evalQF_congr_on v hr φ) (evalQF_congr_on v hr ψ)

private lemma evalQF_map {m : ℕ} {r₁ r₂ : Ordinal.{u} → Ordinal.{u} → Prop}
    (f : Ordinal.{u} → Ordinal.{u}) (v : Fin m → Ordinal.{u})
    (h0 : ∀ i, v i = 0 ↔ f (v i) = 0)
    (hadd : ∀ i j k, v i = v j + v k ↔ f (v i) = f (v j) + f (v k))
    (hle : ∀ i j, v i ≤ v j ↔ f (v i) ≤ f (v j))
    (hlt : ∀ i j, v i < v j ↔ f (v i) < f (v j))
    (hr : ∀ i j, r₁ (v i) (v j) → r₂ (f (v i)) (f (v j))) :
    ∀ φ : PosQF m, evalQF r₁ v φ → evalQF r₂ (f ∘ v) φ
  | .top, _ => trivial
  | .bot, h => h
  | .atom (.eqZero i), h => (h0 i).mp h
  | .atom (.neZero i), h => fun hf => h ((h0 i).mpr hf)
  | .atom (.eqAdd i j k), h => (hadd i j k).mp h
  | .atom (.neAdd i j k), h => fun hf => h ((hadd i j k).mpr hf)
  | .atom (.le i j), h => (hle i j).mp h
  | .atom (.lt i j), h => (hlt i j).mp h
  | .atom (.le1 i j), h => hr i j h
  | .and φ ψ, ⟨h1, h2⟩ =>
    ⟨evalQF_map f v h0 hadd hle hlt hr φ h1, evalQF_map f v h0 hadd hle hlt hr ψ h2⟩
  | .or φ ψ, h =>
    h.elim (fun h1 => Or.inl (evalQF_map f v h0 hadd hle hlt hr φ h1))
           (fun h2 => Or.inr (evalQF_map f v h0 hadd hle hlt hr ψ h2))

private lemma envAppend_lt {n k : ℕ} {p : Fin n → Ordinal.{u}} {w : Fin k → Ordinal.{u}}
    {b : Ordinal.{u}} (hp : ∀ i, p i < b) (hw : ∀ j, w j < b) (i : Fin (n + k)) :
    envAppend p w i < b := by
  unfold envAppend
  cases finSumFinEquiv.symm i with
  | inl a => exact hp a
  | inr c => exact hw c

private lemma envAppend_inl {n k : ℕ} (p : Fin n → Ordinal.{u}) (w : Fin k → Ordinal.{u})
    (i : Fin n) : envAppend p w (finSumFinEquiv (Sum.inl i)) = p i := by
  simp [envAppend]

private lemma envAppend_inr {n k : ℕ} (p : Fin n → Ordinal.{u}) (w : Fin k → Ordinal.{u})
    (j : Fin k) : envAppend p w (finSumFinEquiv (Sum.inr j)) = w j := by
  simp [envAppend]

private lemma le1_refl (α : Ordinal.{u}) : le1 α α :=
  (le1_unfold α α).mpr ⟨le_rfl, fun _ _ _ _ _ h => h⟩

private lemma le1_le {α β : Ordinal.{u}} (h : le1 α β) : α ≤ β :=
  ((le1_unfold α β).mp h).1

private lemma le1_convex {α β γ : Ordinal.{u}} (hαγ : le1 α γ) (hαβ : α ≤ β) (hβγ : β ≤ γ) :
    le1 α β := by
  rw [le1_unfold]
  refine ⟨hαβ, fun n k φ p hp ⟨w, hw, hev⟩ => ?_⟩
  have hev' : evalQF (fun x y => y < γ ∧ le1 x y) (envAppend p w) φ :=
    evalQF_mono (fun _ _ ⟨hy, hxy⟩ => ⟨lt_of_lt_of_le hy hβγ, hxy⟩) _ φ hev
  obtain ⟨w', hw', hev''⟩ := ((le1_unfold α γ).mp hαγ).2 n k φ p hp
    ⟨w, fun j => lt_of_lt_of_le (hw j) hβγ, hev'⟩
  refine ⟨w', hw', (evalQF_congr_on (envAppend p w') ?_ φ).mp hev''⟩
  intro i j
  have hjβ : envAppend p w' j < β :=
    envAppend_lt (fun a => lt_of_lt_of_le (hp a) hαβ) (fun c => lt_of_lt_of_le (hw' c) hαβ) j
  exact ⟨fun ⟨_, h⟩ => ⟨hjβ, h⟩, fun ⟨_, h⟩ => ⟨lt_of_lt_of_le hjβ hβγ, h⟩⟩

private lemma le1_trans {α β γ : Ordinal.{u}} (hαβ : le1 α β) (hβγ : le1 β γ) : le1 α γ := by
  rw [le1_unfold]
  have h1 : α ≤ β := le1_le hαβ
  have h2 : β ≤ γ := le1_le hβγ
  refine ⟨le_trans h1 h2, fun n k φ p hp ⟨w, hw, hev⟩ => ?_⟩
  have hpβ : ∀ i, p i < β := fun i => lt_of_lt_of_le (hp i) h1
  obtain ⟨w₁, hw₁, hev₁⟩ := ((le1_unfold β γ).mp hβγ).2 n k φ p hpβ ⟨w, hw, hev⟩
  have hev₁' : evalQF (fun x y => y < β ∧ le1 x y) (envAppend p w₁) φ :=
    (evalQF_congr_on (envAppend p w₁) (fun _ j => by
      have hjβ := envAppend_lt hpβ hw₁ j
      exact ⟨fun ⟨_, h⟩ => ⟨hjβ, h⟩, fun ⟨_, h⟩ => ⟨lt_of_lt_of_le hjβ h2, h⟩⟩) φ).mp hev₁
  obtain ⟨w', hw', hev'⟩ := ((le1_unfold α β).mp hαβ).2 n k φ p hp ⟨w₁, hw₁, hev₁'⟩
  exact ⟨w', hw', evalQF_mono (fun _ _ ⟨hy, hxy⟩ => ⟨lt_of_lt_of_le hy h2, hxy⟩) _ φ hev'⟩

private lemma ord_add_lt_add_iff_left (a b c : Ordinal.{u}) : a + b < a + c ↔ b < c :=
  (Ordinal.isNormal_add_right a).strictMono.lt_iff_lt

private lemma ord_add_le_add_iff_left (a b c : Ordinal.{u}) : a + b ≤ a + c ↔ b ≤ c :=
  (Ordinal.isNormal_add_right a).strictMono.le_iff_le

private lemma ord_add_left_cancel (a b c : Ordinal.{u}) : a + b = a + c ↔ b = c :=
  (Ordinal.isNormal_add_right a).strictMono.injective.eq_iff

private lemma ord_mul_lt_mul_iff_left {a : Ordinal.{u}} (ha : 0 < a) (b c : Ordinal.{u}) :
    a * b < a * c ↔ b < c :=
  (Ordinal.isNormal_mul_right ha).strictMono.lt_iff_lt

private lemma ord_mul_le_mul_iff_left {a : Ordinal.{u}} (ha : 0 < a) (b c : Ordinal.{u}) :
    a * b ≤ a * c ↔ b ≤ c :=
  (Ordinal.isNormal_mul_right ha).strictMono.le_iff_le

private lemma ord_le_add_right (a b : Ordinal.{u}) : a ≤ a + b := by
  have h := (ord_add_le_add_iff_left a 0 b).mpr zero_le
  rwa [add_zero] at h

private lemma ord_le_sum_of_mem {a : Ordinal.{u}} {l : List Ordinal.{u}} (ha : a ∈ l) :
    a ≤ l.sum := by
  induction l with
  | nil => exact absurd ha (by simp)
  | cons b t ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | ht
    · exact ord_le_add_right a t.sum
    · exact le_trans (ih ht) (le_add_left le_rfl)

private lemma ord_sub_lt_self {x : Ordinal.{u}} (hx : x ≠ 0) :
    x - Ordinal.omega0 ^ Ordinal.log Ordinal.omega0 x < x :=
  (Ordinal.isLeast_sub_lt_omega0_opow_log hx).1

private lemma envAppend_inl' {n k : ℕ} (p : Fin n → Ordinal.{u}) (w : Fin k → Ordinal.{u})
    (i : Fin n) : envAppend p w (finSumFinEquiv (Sum.inl i)) = p i := by
  simp [envAppend]

private lemma envAppend_inr' {n k : ℕ} (p : Fin n → Ordinal.{u}) (w : Fin k → Ordinal.{u})
    (j : Fin k) : envAppend p w (finSumFinEquiv (Sum.inr j)) = w j := by
  simp [envAppend]

/-- Every ordinal `α < β` with `le1 α β` is additively indecomposable (without even
assuming `β` is additively indecomposable!). -/
private lemma le1_add_principal_of_lt {α β : Ordinal.{u}} (hlt : α < β) (h : le1 α β) :
    ∀ x y : Ordinal.{u}, x < α → y < α → x + y < α := by
  intro x y hx hy
  by_contra hge
  push Not at hge
  let y' : Ordinal.{u} := α - x
  have hxy' : x + y' = α := Ordinal.add_sub_cancel_of_le (le_of_lt hx)
  have hy'_le : y' ≤ y := by
    by_contra hny
    push Not at hny
    have : x + y < x + y' := (ord_add_lt_add_iff_left x y y').mpr hny
    rw [hxy'] at this
    exact not_lt_of_ge hge this
  have hy'_lt : y' < α := lt_of_le_of_lt hy'_le hy
  let p : Fin 2 → Ordinal.{u} := ![x, y']
  let w : Fin 1 → Ordinal.{u} := ![α]
  let φ : PosQF (2 + 1) :=
    .atom (.eqAdd (finSumFinEquiv (Sum.inr 0)) (finSumFinEquiv (Sum.inl 0))
                  (finSumFinEquiv (Sum.inl 1)))
  have hp : ∀ i, p i < α := fun i => by fin_cases i <;> assumption
  have hw : ∀ j, w j < β := fun j => by fin_cases j; exact hlt
  have hev : evalQF (fun a b => b < β ∧ le1 a b) (envAppend p w) φ := by
    change envAppend p w (finSumFinEquiv (Sum.inr 0)) =
      envAppend p w (finSumFinEquiv (Sum.inl 0)) + envAppend p w (finSumFinEquiv (Sum.inl 1))
    rw [envAppend_inr', envAppend_inl', envAppend_inl']
    exact hxy'.symm
  obtain ⟨w', hw', hev'⟩ := ((le1_unfold α β).mp h).2 2 1 φ p hp ⟨w, hw, hev⟩
  have hEq : w' 0 = x + y' := by
    change envAppend p w' (finSumFinEquiv (Sum.inr 0)) =
      envAppend p w' (finSumFinEquiv (Sum.inl 0)) + envAppend p w' (finSumFinEquiv (Sum.inl 1)) at hev'
    rwa [envAppend_inr', envAppend_inl', envAppend_inl'] at hev'
  rw [hxy'] at hEq
  exact absurd (hEq ▸ hw' 0) (lt_irrefl α)

private lemma isPrincipal_opow_omega (e : Ordinal.{u}) :
    ∀ x y : Ordinal.{u}, x < Ordinal.omega0 ^ e → y < Ordinal.omega0 ^ e →
      x + y < Ordinal.omega0 ^ e := by
  intro x y hx hy
  exact Ordinal.isPrincipal_add_omega0_opow e hx hy

/-- Decompose a nonzero non-principal ordinal `α` as `α = A + d` with `0 < A < α`, `0 < d ≤ A`. -/
private lemma decomp_non_principal {α : Ordinal.{u}} (hpos : 0 < α)
    (hnp : ¬ (∀ x y : Ordinal.{u}, x < α → y < α → x + y < α)) :
    ∃ A d : Ordinal.{u}, 0 < A ∧ A < α ∧ 0 < d ∧ d ≤ A ∧ α = A + d := by
  let a : Ordinal.{u} := Ordinal.omega0 ^ Ordinal.log Ordinal.omega0 α
  have ha_pos : 0 < a := Ordinal.opow_pos _ Ordinal.omega0_pos
  have ha_le : a ≤ α := Ordinal.opow_log_le_self Ordinal.omega0 (ne_of_gt hpos)
  have ha_prin : ∀ x y : Ordinal.{u}, x < a → y < a → x + y < a := isPrincipal_opow_omega _
  have ha_lt : a < α := lt_of_le_of_ne ha_le (fun heq => hnp (heq ▸ ha_prin))
  have hα_lt : α < a * Ordinal.omega0 := by
    have := Ordinal.lt_opow_succ_log_self (by norm_num : (1 : Ordinal.{u}) < Ordinal.omega0) α
    simpa [a, Ordinal.opow_succ] using this
  -- Find n : ℕ with a * n ≤ α < a * (n + 1)
  have hdiv : ∃ n : ℕ, 1 ≤ n ∧ a * (n : Ordinal.{u}) ≤ α ∧ α < a * ((n + 1 : ℕ) : Ordinal.{u}) := by
    have hq_lt : α / a < Ordinal.omega0 :=
      (Ordinal.lt_mul_iff_div_lt (ne_of_gt ha_pos)).mp hα_lt
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hq_lt
    have hn1 : 1 ≤ n := by
      have h1 : (1 : Ordinal.{u}) ≤ α / a :=
        (Ordinal.mul_le_iff_le_div (ne_of_gt ha_pos)).mp (by simpa using ha_le)
      rw [hn] at h1
      exact_mod_cast h1
    refine ⟨n, hn1, ?_, ?_⟩
    · rw [← hn]; exact Ordinal.mul_div_le α a
    · have : α / a < ((n + 1 : ℕ) : Ordinal.{u}) := by rw [hn]; exact_mod_cast Nat.lt_succ_self n
      exact (Ordinal.lt_mul_iff_div_lt (ne_of_gt ha_pos)).mpr this
  obtain ⟨n, hn1, hle_n, hlt_n1⟩ := hdiv
  let r : Ordinal.{u} := α - a * (n : Ordinal.{u})
  have hdecomp : a * (n : Ordinal.{u}) + r = α := Ordinal.add_sub_cancel_of_le hle_n
  have hr_lt_a : r < a := by
    by_contra hge; push Not at hge
    have : a * (n : Ordinal.{u}) + a ≤ a * (n : Ordinal.{u}) + r :=
      (ord_add_le_add_iff_left _ _ _).mpr hge
    rw [hdecomp] at this
    have heq : a * (n : Ordinal.{u}) + a = a * ((n + 1 : ℕ) : Ordinal.{u}) := by
      rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    rw [heq] at this
    exact not_lt_of_ge this hlt_n1
  by_cases hr0 : r = 0
  · have hα_eq : α = a * (n : Ordinal.{u}) := by simpa [hr0] using hdecomp.symm
    have hn2 : 2 ≤ n := by
      by_contra hlt2
      have : n = 1 := by omega
      rw [this, Nat.cast_one, mul_one] at hα_eq
      exact ne_of_lt ha_lt hα_eq.symm
    refine ⟨a * ((n - 1 : ℕ) : Ordinal.{u}), a, ?_, ?_, ha_pos, ?_, ?_⟩
    · exact mul_pos ha_pos (by exact_mod_cast (show 0 < n - 1 by omega))
    · rw [hα_eq]
      exact (ord_mul_lt_mul_iff_left ha_pos _ _).mpr (by exact_mod_cast (show n - 1 < n by omega))
    · calc a = a * 1 := (mul_one a).symm
        _ ≤ a * ((n - 1 : ℕ) : Ordinal.{u}) :=
          (ord_mul_le_mul_iff_left ha_pos _ _).mpr (by exact_mod_cast (show 1 ≤ n - 1 by omega))
    · rw [hα_eq, show (n : Ordinal.{u}) = ((n - 1 : ℕ) : Ordinal.{u}) + 1 by
        exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ n)).symm, mul_add, mul_one]
  · have hr_pos : 0 < r := pos_iff_ne_zero.mpr hr0
    have hAn_pos : 0 < a * (n : Ordinal.{u}) := mul_pos ha_pos (by exact_mod_cast (show 0 < n by omega))
    have hAn_lt : a * (n : Ordinal.{u}) < α := by
      rw [← hdecomp]
      simpa using (ord_add_lt_add_iff_left (a * (n : Ordinal.{u})) 0 r).mpr hr_pos
    have hr_le_An : r ≤ a * (n : Ordinal.{u}) :=
      le_trans (le_of_lt hr_lt_a) (by
        calc a = a * 1 := (mul_one a).symm
          _ ≤ a * (n : Ordinal.{u}) :=
            (ord_mul_le_mul_iff_left ha_pos _ _).mpr (by exact_mod_cast hn1))
    exact ⟨a * (n : Ordinal.{u}), r, hAn_pos, hAn_lt, hr_pos, hr_le_An, hdecomp.symm⟩

private lemma limit_le1_isAddPrincipal {α : Ordinal.{u}} (hpos : 0 < α)
    (hlim : ∀ p : Ordinal.{u}, p < α → ∃ β : Ordinal.{u}, p < β ∧ β < α ∧ le1 β α) :
    ∀ x y : Ordinal.{u}, x < α → y < α → x + y < α := by
  by_contra hnp
  obtain ⟨A, d, hA_pos, hA_lt, hd_pos, hd_le, hα_eq⟩ := decomp_non_principal hpos hnp
  obtain ⟨β, hAβ, hβα, hle1⟩ := hlim A hA_lt
  let γ : Ordinal.{u} := β - A
  have hAγ : A + γ = β := Ordinal.add_sub_cancel_of_le (le_of_lt hAβ)
  have hγ_lt_d : γ < d := by
    by_contra hge; push Not at hge
    have : A + d ≤ A + γ := (ord_add_le_add_iff_left A d γ).mpr hge
    rw [← hα_eq, hAγ] at this
    exact not_lt_of_ge this hβα
  have hγ_lt_β : γ < β := lt_trans hγ_lt_d (lt_of_le_of_lt hd_le hAβ)
  let p : Fin 2 → Ordinal.{u} := ![A, γ]
  let w : Fin 1 → Ordinal.{u} := ![β]
  let φ : PosQF (2 + 1) :=
    .atom (.eqAdd (finSumFinEquiv (Sum.inr 0)) (finSumFinEquiv (Sum.inl 0))
                  (finSumFinEquiv (Sum.inl 1)))
  have hp : ∀ i, p i < β := fun i => by fin_cases i <;> assumption
  have hw : ∀ j, w j < α := fun j => by fin_cases j; exact hβα
  have hev : evalQF (fun a b => b < α ∧ le1 a b) (envAppend p w) φ := by
    change envAppend p w (finSumFinEquiv (Sum.inr 0)) =
      envAppend p w (finSumFinEquiv (Sum.inl 0)) + envAppend p w (finSumFinEquiv (Sum.inl 1))
    rw [envAppend_inr', envAppend_inl', envAppend_inl']
    exact hAγ.symm
  obtain ⟨w', hw', hev'⟩ := ((le1_unfold β α).mp hle1).2 2 1 φ p hp ⟨w, hw, hev⟩
  have hEq : w' 0 = A + γ := by
    change envAppend p w' (finSumFinEquiv (Sum.inr 0)) =
      envAppend p w' (finSumFinEquiv (Sum.inl 0)) + envAppend p w' (finSumFinEquiv (Sum.inl 1)) at hev'
    rwa [envAppend_inr', envAppend_inl', envAppend_inl'] at hev'
  rw [hAγ] at hEq
  exact absurd (hEq ▸ hw' 0) (lt_irrefl β)

/-- Recursive list of `ω^e` terms in weakly decreasing order summing to `x`. -/
private noncomputable def atomList : Ordinal.{u} → List Ordinal.{u} :=
  WellFounded.fix wellFounded_lt fun x rec =>
    if hx : x = 0 then []
    else
      let a := Ordinal.omega0 ^ Ordinal.log Ordinal.omega0 x
      have hr : x - a < x := ord_sub_lt_self hx
      a :: rec (x - a) hr

private lemma atomList_zero : atomList (0 : Ordinal.{u}) = [] := by
  unfold atomList
  rw [WellFounded.fix_eq]
  simp

private lemma atomList_ne_zero {x : Ordinal.{u}} (hx : x ≠ 0) :
    atomList x = (Ordinal.omega0 ^ Ordinal.log Ordinal.omega0 x) ::
      atomList (x - Ordinal.omega0 ^ Ordinal.log Ordinal.omega0 x) := by
  unfold atomList
  rw [WellFounded.fix_eq]
  simp [hx]

private lemma atomList_sum (x : Ordinal.{u}) : (atomList x).sum = x := by
  refine wellFounded_lt.induction (C := fun y => (atomList y).sum = y) x ?_
  · intro x ih
    by_cases hx : x = 0
    · simp [hx, atomList_zero]
    · rw [atomList_ne_zero hx, List.sum_cons]
      have hr : x - Ordinal.omega0 ^ Ordinal.log Ordinal.omega0 x < x := ord_sub_lt_self hx
      rw [ih _ hr]
      exact Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self Ordinal.omega0 hx)

private lemma atomList_isOpow (x : Ordinal.{u}) :
    ∀ a ∈ atomList x, ∃ e : Ordinal.{u}, a = Ordinal.omega0 ^ e := by
  refine wellFounded_lt.induction (C := fun y => ∀ a ∈ atomList y, ∃ e : Ordinal.{u}, a = Ordinal.omega0 ^ e) x ?_
  · intro x ih
    by_cases hx : x = 0
    · simp [hx, atomList_zero]
    · rw [atomList_ne_zero hx]
      intro a ha
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact ⟨_, rfl⟩
      · exact ih _ (ord_sub_lt_self hx) a hmem

private lemma atomList_isPrincipal (x : Ordinal.{u}) :
    ∀ a ∈ atomList x, ∀ u v : Ordinal.{u}, u < a → v < a → u + v < a := by
  intro a ha
  obtain ⟨e, rfl⟩ := atomList_isOpow x a ha
  exact isPrincipal_opow_omega e

private lemma atomList_pos (x : Ordinal.{u}) :
    ∀ a ∈ atomList x, 0 < a := by
  intro a ha
  obtain ⟨e, rfl⟩ := atomList_isOpow x a ha
  exact Ordinal.opow_pos e Ordinal.omega0_pos

private lemma atomList_pairwise (x : Ordinal.{u}) :
    (atomList x).Pairwise (· ≥ ·) := by
  refine wellFounded_lt.induction (C := fun y => (atomList y).Pairwise (· ≥ ·)) x ?_
  · intro x ih
    by_cases hx : x = 0
    · simp [hx, atomList_zero]
    · rw [atomList_ne_zero hx]
      let a := Ordinal.omega0 ^ Ordinal.log Ordinal.omega0 x
      have hr_lt : x - a < x := ord_sub_lt_self hx
      refine List.pairwise_cons.mpr ⟨?_, ih (x - a) hr_lt⟩
      intro b hb
      by_cases hrx : x - a = 0
      · rw [hrx, atomList_zero] at hb; exact absurd hb (by simp)
      · have hlog_le : Ordinal.log Ordinal.omega0 (x - a) ≤ Ordinal.log Ordinal.omega0 x :=
          Ordinal.log_mono_right Ordinal.omega0 (Ordinal.sub_le_self x a)
        have hhead_le : Ordinal.omega0 ^ Ordinal.log Ordinal.omega0 (x - a) ≤ a :=
          Ordinal.opow_le_opow_right Ordinal.omega0_pos hlog_le
        rw [atomList_ne_zero hrx] at hb
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact hhead_le
        · have hsub_pw := ih (x - a) hr_lt
          rw [atomList_ne_zero hrx] at hsub_pw
          exact le_trans ((List.pairwise_cons.mp hsub_pw).1 b hb') hhead_le

private lemma atomList_sum_lt_of_all_lt {l : List Ordinal.{u}} {b : Ordinal.{u}}
    (hb : ∀ u v : Ordinal.{u}, u < b → v < b → u + v < b) (hb_pos : 0 < b)
    (hl : ∀ a ∈ l, a < b) : l.sum < b := by
  induction l with
  | nil => simpa using hb_pos
  | cons a t ih =>
    rw [List.sum_cons]
    exact hb a t.sum (hl a (List.mem_cons_self))
      (ih fun c hc => hl c (List.mem_cons_of_mem _ hc))

private lemma list_lex_iff_sum_lt {l₁ l₂ : List Ordinal.{u}}
    (hp₁ : ∀ a ∈ l₁, ∀ u v : Ordinal.{u}, u < a → v < a → u + v < a)
    (hpos₁ : ∀ a ∈ l₁, 0 < a)
    (hpw₁ : l₁.Pairwise (· ≥ ·))
    (hp₂ : ∀ a ∈ l₂, ∀ u v : Ordinal.{u}, u < a → v < a → u + v < a)
    (hpos₂ : ∀ a ∈ l₂, 0 < a)
    (hpw₂ : l₂.Pairwise (· ≥ ·)) :
    l₁.sum < l₂.sum ↔ List.Lex (· < ·) l₁ l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simp
    | cons b t =>
      simp only [List.sum_nil, List.sum_cons]
      exact ⟨fun _ => List.Lex.nil, fun _ => lt_of_lt_of_le (hpos₂ b List.mem_cons_self) (ord_le_add_right b t.sum)⟩
  | cons a t₁ ih =>
    cases l₂ with
    | nil =>
      simp only [List.sum_cons, List.sum_nil, not_lt_zero, false_iff]
      exact fun h => nomatch h
    | cons b t₂ =>
      have ⟨ha_ge, hpw₁'⟩ := List.pairwise_cons.mp hpw₁
      have ⟨hb_ge, hpw₂'⟩ := List.pairwise_cons.mp hpw₂
      have hpa := hp₁ a List.mem_cons_self
      have hpb := hp₂ b List.mem_cons_self
      have hposb := hpos₂ b List.mem_cons_self
      have hpt₁ := fun c hc => hp₁ c (List.mem_cons_of_mem _ hc)
      have hpt₂ := fun c hc => hp₂ c (List.mem_cons_of_mem _ hc)
      have hpost₁ := fun c hc => hpos₁ c (List.mem_cons_of_mem _ hc)
      have hpost₂ := fun c hc => hpos₂ c (List.mem_cons_of_mem _ hc)
      rcases lt_trichotomy a b with hab | rfl | hba
      · have hsum_lt : (a :: t₁).sum < (b :: t₂).sum := by
          have ht₁_lt : (a :: t₁).sum < b :=
            atomList_sum_lt_of_all_lt hpb hposb fun c hc => by
              rcases List.mem_cons.mp hc with rfl | hc'
              · exact hab
              · exact lt_of_le_of_lt (ha_ge c hc') hab
          exact lt_of_lt_of_le ht₁_lt (by rw [List.sum_cons]; exact ord_le_add_right b t₂.sum)
        exact ⟨fun _ => List.Lex.rel hab, fun _ => hsum_lt⟩
      · simp only [List.sum_cons, ord_add_lt_add_iff_left]
        rw [ih hpt₁ hpost₁ hpw₁' hpt₂ hpost₂ hpw₂']
        constructor
        · exact List.Lex.cons
        · intro h; cases h with
          | rel hlt => exact absurd hlt (lt_irrefl a)
          | cons hlex => exact hlex
      · have hsum_gt : (b :: t₂).sum < (a :: t₁).sum := by
          have ht₂_lt : (b :: t₂).sum < a :=
            atomList_sum_lt_of_all_lt hpa (hpos₁ a List.mem_cons_self) fun c hc => by
              rcases List.mem_cons.mp hc with rfl | hc'
              · exact hba
              · exact lt_of_le_of_lt (hb_ge c hc') hba
          exact lt_of_lt_of_le ht₂_lt (by rw [List.sum_cons]; exact ord_le_add_right a t₁.sum)
        constructor
        · intro h; exact absurd (lt_trans h hsum_gt) (lt_irrefl _)
        · intro h; cases h with
          | rel hlt => exact absurd (lt_trans hlt hba) (lt_irrefl _)
          | cons _ => exact absurd hba (lt_irrefl a)

private lemma list_sum_eq_of_pw {l₁ l₂ : List Ordinal.{u}}
    (hp₁ : ∀ a ∈ l₁, ∀ u v : Ordinal.{u}, u < a → v < a → u + v < a)
    (hpos₁ : ∀ a ∈ l₁, 0 < a)
    (hpw₁ : l₁.Pairwise (· ≥ ·))
    (hp₂ : ∀ a ∈ l₂, ∀ u v : Ordinal.{u}, u < a → v < a → u + v < a)
    (hpos₂ : ∀ a ∈ l₂, 0 < a)
    (hpw₂ : l₂.Pairwise (· ≥ ·))
    (heq : l₁.sum = l₂.sum) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b t =>
      have : 0 < (b :: t).sum := by
        rw [List.sum_cons]
        exact lt_of_lt_of_le (hpos₂ b List.mem_cons_self) (ord_le_add_right b t.sum)
      rw [← heq, List.sum_nil] at this
      exact absurd this (lt_irrefl 0)
  | cons a t₁ ih =>
    cases l₂ with
    | nil =>
      have : 0 < (a :: t₁).sum := by
        rw [List.sum_cons]
        exact lt_of_lt_of_le (hpos₁ a List.mem_cons_self) (ord_le_add_right a t₁.sum)
      rw [heq, List.sum_nil] at this
      exact absurd this (lt_irrefl 0)
    | cons b t₂ =>
      have h1 := list_lex_iff_sum_lt hp₁ hpos₁ hpw₁ hp₂ hpos₂ hpw₂
      have h2 := list_lex_iff_sum_lt hp₂ hpos₂ hpw₂ hp₁ hpos₁ hpw₁
      have hab : a = b := by
        rcases lt_trichotomy a b with h | h | h
        · exact absurd (h1.mpr (List.Lex.rel h)) (by rw [heq]; exact lt_irrefl _)
        · exact h
        · exact absurd (h2.mpr (List.Lex.rel h)) (by rw [heq]; exact lt_irrefl _)
      subst hab
      rw [List.sum_cons, List.sum_cons, ord_add_left_cancel] at heq
      congr 1
      exact ih (fun c hc => hp₁ c (List.mem_cons_of_mem _ hc))
               (fun c hc => hpos₁ c (List.mem_cons_of_mem _ hc))
               (List.pairwise_cons.mp hpw₁).2
               (fun c hc => hp₂ c (List.mem_cons_of_mem _ hc))
               (fun c hc => hpos₂ c (List.mem_cons_of_mem _ hc))
               (List.pairwise_cons.mp hpw₂).2
               heq

private lemma atomList_eq_of_sum {l : List Ordinal.{u}}
    (hp : ∀ a ∈ l, ∀ u v : Ordinal.{u}, u < a → v < a → u + v < a)
    (hpos : ∀ a ∈ l, 0 < a)
    (hpw : l.Pairwise (· ≥ ·)) :
    atomList l.sum = l :=
  list_sum_eq_of_pw (atomList_isPrincipal _) (atomList_pos _) (atomList_pairwise _)
    hp hpos hpw (atomList_sum _)

private lemma list_sum_add_absorb {l₁ : List Ordinal.{u}} {b : Ordinal.{u}}
    (hb : ∀ u v : Ordinal.{u}, u < b → v < b → u + v < b)
    (hposb : 0 < b)
    (hpw₁ : l₁.Pairwise (· ≥ ·)) :
    l₁.sum + b = (l₁.filter (fun a => decide (b ≤ a))).sum + b := by
  induction l₁ with
  | nil => simp
  | cons a t ih =>
    have ⟨ha_ge, hpw_t⟩ := List.pairwise_cons.mp hpw₁
    by_cases hba : b ≤ a
    · simp only [List.sum_cons, List.filter_cons, decide_eq_true hba, ite_true, add_assoc]
      rw [ih hpw_t]
    · push Not at hba
      have hsum_lt : (a :: t).sum < b :=
        atomList_sum_lt_of_all_lt hb hposb fun c hc => by
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact hba
          · exact lt_of_le_of_lt (ha_ge c hc') hba
      have hfilt : (a :: t).filter (fun c => decide (b ≤ c)) = [] :=
        List.filter_eq_nil_iff.mpr fun c hc => by
          simp only [decide_eq_true_eq, not_le]
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact hba
          · exact lt_of_le_of_lt (ha_ge c hc') hba
      rw [hfilt, List.sum_nil, zero_add]
      -- (a :: t).sum < b and b is principal => (a :: t).sum + b = b
      exact Ordinal.isPrincipal_add_iff_add_left_eq_self.mp hb _ hsum_lt

private lemma atomList_add (x y : Ordinal.{u}) :
    atomList (x + y) =
      match atomList y with
      | [] => atomList x
      | b :: t => (atomList x).filter (fun a => decide (b ≤ a)) ++ (b :: t) := by
  cases hy : atomList y with
  | nil =>
    have hy0 : y = 0 := by rw [← atomList_sum y, hy, List.sum_nil]
    simp [hy0]
  | cons b t =>
    have hsum_y : y = b + t.sum := by rw [← atomList_sum y, hy, List.sum_cons]
    have hpb : ∀ u v : Ordinal.{u}, u < b → v < b → u + v < b :=
      atomList_isPrincipal y b (by rw [hy]; exact List.mem_cons_self)
    have hposb : 0 < b := atomList_pos y b (by rw [hy]; exact List.mem_cons_self)
    have heq_sum : x + y = ((atomList x).filter (fun a => decide (b ≤ a)) ++ (b :: t)).sum := by
      have habs := list_sum_add_absorb hpb hposb (atomList_pairwise x)
      rw [atomList_sum] at habs
      rw [hsum_y, ← add_assoc, habs, List.sum_append, List.sum_cons, add_assoc]
    rw [heq_sum]
    apply atomList_eq_of_sum
    · intro c hc
      rcases List.mem_append.mp hc with h1 | h2
      · exact atomList_isPrincipal x c (List.mem_filter.mp h1).1
      · exact atomList_isPrincipal y c (by rw [hy]; exact h2)
    · intro c hc
      rcases List.mem_append.mp hc with h1 | h2
      · exact atomList_pos x c (List.mem_filter.mp h1).1
      · exact atomList_pos y c (by rw [hy]; exact h2)
    · rw [List.pairwise_append]
      refine ⟨(atomList_pairwise x).filter _, by rw [← hy]; exact atomList_pairwise y, ?_⟩
      intro c hc d hd
      have hbc : b ≤ c := of_decide_eq_true (List.mem_filter.mp hc).2
      have hpw_y : (b :: t).Pairwise (· ≥ ·) := by rw [← hy]; exact atomList_pairwise y
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact hbc
      · exact le_trans ((List.pairwise_cons.mp hpw_y).1 d hd') hbc

/-- Existence of a strictly increasing map from a finite set of ordinals `≥ α` into
`{ β | M < β ∧ β < α ∧ le1 β α }`. -/
private lemma exists_order_emb_below {α M : Ordinal.{u}} (hM : M < α)
    (hlim : ∀ p : Ordinal.{u}, p < α → ∃ β : Ordinal.{u}, p < β ∧ β < α ∧ le1 β α)
    (S : Finset Ordinal.{u}) :
    ∃ φ : Ordinal.{u} → Ordinal.{u},
      (∀ a ∈ S, M < φ a ∧ φ a < α ∧ le1 (φ a) α) ∧
      (∀ a ∈ S, ∀ b ∈ S, a < b → φ a < φ b) := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hne : S.Nonempty
    · let m := S.max' hne
      have hm : m ∈ S := Finset.max'_mem S hne
      let S' := S.erase m
      obtain ⟨φ', hφ'_mem, hφ'_mono⟩ := ih S' (Finset.erase_ssubset hm)
      let B : Ordinal.{u} := max M (S'.sup φ')
      have hB_lt : B < α := by
        apply max_lt hM
        rw [Finset.sup_lt_iff (lt_of_le_of_lt (zero_le) hM)]
        intro a ha
        exact (hφ'_mem a ha).2.1
      obtain ⟨β, hBβ, hβα, hle1⟩ := hlim B hB_lt
      let φ : Ordinal.{u} → Ordinal.{u} := fun a => if a = m then β else φ' a
      refine ⟨φ, ?_, ?_⟩
      · intro a ha
        by_cases ham : a = m
        · subst ham; simp only [φ, ite_true]
          exact ⟨lt_of_le_of_lt (le_max_left M _) hBβ, hβα, hle1⟩
        · simp only [φ, if_neg ham]
          exact hφ'_mem a (Finset.mem_erase.mpr ⟨ham, ha⟩)
      · intro a ha b hb hab
        have ham : a ≠ m := fun h => by
          subst h; exact not_lt_of_ge (Finset.le_max' S b hb) hab
        by_cases hbm : b = m
        · subst hbm; simp only [φ, if_neg ham, ite_true]
          have ha' : a ∈ S' := Finset.mem_erase.mpr ⟨ham, ha⟩
          exact lt_of_le_of_lt (le_trans (Finset.le_sup (f := φ') ha') (le_max_right M _)) hBβ
        · simp only [φ, if_neg ham, if_neg hbm]
          exact hφ'_mono a (Finset.mem_erase.mpr ⟨ham, ha⟩) b (Finset.mem_erase.mpr ⟨hbm, hb⟩) hab
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨id, by simp, by simp⟩

/-- Main reflection theorem: if `α > 0` is a limit of `β < α` with `le1 β α`, then
`α` is additively principal, `le1 α δ` for all `δ ≥ α`, `α ∈ classC`, and `α ∈ classC'`. -/
private lemma main_reflection {α : Ordinal.{u}} (hpos : 0 < α)
    (hlim : ∀ p : Ordinal.{u}, p < α → ∃ β : Ordinal.{u}, p < β ∧ β < α ∧ le1 β α) :
    (∀ x y : Ordinal.{u}, x < α → y < α → x + y < α) ∧
    (∀ δ : Ordinal.{u}, α ≤ δ → le1 α δ) ∧
    α ∈ classC ∧
    α ∈ classC' := by
  have hprin : ∀ x y : Ordinal.{u}, x < α → y < α → x + y < α :=
    limit_le1_isAddPrincipal hpos hlim
  have hle1_all : ∀ δ : Ordinal.{u}, α ≤ δ → le1 α δ := by
    intro δ
    refine wellFounded_lt.induction (C := fun d => α ≤ d → le1 α d) δ ?_
    · intro δ _ hαδ
      rw [le1_unfold]
      refine ⟨hαδ, fun n k φ p hp ⟨w, hw, hev⟩ => ?_⟩
      -- Collect all atoms ≥ α occurring in w j
      let S : Finset Ordinal.{u} :=
        Finset.univ.biUnion fun j : Fin k => ((atomList (w j)).filter (fun a => decide (α ≤ a))).toFinset
      -- Bound M strictly below α above all p i and all atoms < α occurring in w j
      let T : Finset Ordinal.{u} :=
        (Finset.univ.image p) ∪
        (Finset.univ.biUnion fun j : Fin k => ((atomList (w j)).filter (fun a => decide (a < α))).toFinset)
      let M : Ordinal.{u} := T.sup id
      have hM_lt : M < α := by
        rw [Finset.sup_lt_iff hpos]
        intro x hx
        rcases Finset.mem_union.mp hx with h1 | h2
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
          exact hp i
        · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h2
          have := (List.mem_filter.mp (List.mem_toFinset.mp hj)).2
          exact of_decide_eq_true this
      obtain ⟨φm, hφm_mem, hφm_mono⟩ := exists_order_emb_below hM_lt hlim S
      let mapAtom : Ordinal.{u} → Ordinal.{u} := fun a => if a < α then a else φm a
      let f : Ordinal.{u} → Ordinal.{u} := fun x => ((atomList x).map mapAtom).sum
      let allAtoms : Ordinal.{u} → Prop := fun x => ∀ a ∈ atomList x, a < α ∨ a ∈ S
      have hmap_lt_α : ∀ a, (a < α ∨ a ∈ S) → mapAtom a < α := fun a ha => by
        by_cases h : a < α
        · simp [mapAtom, h]
        · simp only [mapAtom, if_neg h]
          exact (hφm_mem a (ha.resolve_left h)).2.1
      have hmap_pos : ∀ a, 0 < a → (a < α ∨ a ∈ S) → 0 < mapAtom a := fun a hpa ha => by
        by_cases h : a < α
        · simp [mapAtom, h, hpa]
        · simp only [mapAtom, if_neg h]
          exact lt_of_le_of_lt (zero_le) (hφm_mem a (ha.resolve_left h)).1
      have hmap_prin : ∀ a, (∀ u v, u < a → v < a → u + v < a) → (a < α ∨ a ∈ S) →
          ∀ u v, u < mapAtom a → v < mapAtom a → u + v < mapAtom a := fun a hpa ha => by
        by_cases h : a < α
        · simp [mapAtom, h]; exact hpa
        · simp only [mapAtom, if_neg h]
          have hmem := hφm_mem a (ha.resolve_left h)
          exact le1_add_principal_of_lt hmem.2.1 hmem.2.2
      -- Prove cleanly with Good := fun a => a ≤ M ∨ a ∈ S!
      let Good : Ordinal.{u} → Prop := fun a => a ≤ M ∨ a ∈ S
      have hG_lt_α : ∀ a, Good a → mapAtom a < α := fun a ha => by
        rcases ha with h1 | h2
        · have haα : a < α := lt_of_le_of_lt h1 hM_lt
          simp [mapAtom, haα]
        · exact hmap_lt_α a (Or.inr h2)
      have hG_pos : ∀ a, 0 < a → Good a → 0 < mapAtom a := fun a hpa ha =>
        hmap_pos a hpa (ha.elim (fun h => Or.inl (lt_of_le_of_lt h hM_lt)) Or.inr)
      have hG_prin : ∀ a, (∀ u v, u < a → v < a → u + v < a) → Good a →
          ∀ u v, u < mapAtom a → v < mapAtom a → u + v < mapAtom a := fun a hpa ha =>
        hmap_prin a hpa (ha.elim (fun h => Or.inl (lt_of_le_of_lt h hM_lt)) Or.inr)
      have hG_lt_iff : ∀ a b, Good a → Good b → (mapAtom a < mapAtom b ↔ a < b) := fun a b ha hb => by
        rcases ha with haM | haS <;> rcases hb with hbM | hbS
        · simp [mapAtom, lt_of_le_of_lt haM hM_lt, lt_of_le_of_lt hbM hM_lt]
        · have haα : a < α := lt_of_le_of_lt haM hM_lt
          by_cases hbα : b < α
          · have hb_lt : mapAtom b = b := if_pos hbα
            simp [mapAtom, haα, hbα]
          · simp only [mapAtom, if_pos haα, if_neg hbα]
            exact ⟨fun _ => lt_of_lt_of_le haα (not_lt.mp hbα),
                   fun _ => lt_of_le_of_lt haM (hφm_mem b hbS).1⟩
        · have hbα : b < α := lt_of_le_of_lt hbM hM_lt
          by_cases haα : a < α
          · simp [mapAtom, haα, hbα]
          · simp only [mapAtom, if_neg haα, if_pos hbα]
            have h1 : ¬ (φm a < b) := not_lt_of_ge (le_of_lt (lt_of_le_of_lt hbM (hφm_mem a haS).1))
            have h2 : ¬ (a < b) := not_lt_of_ge (le_trans (le_of_lt hbα) (not_lt.mp haα))
            exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
        · by_cases haα : a < α <;> by_cases hbα : b < α
          · simp [mapAtom, haα, hbα]
          · -- S only contains elements ≥ α!
            simp only [mapAtom, if_pos haα, if_neg hbα]
            have ha_M : a ≤ M := by
              -- Contradiction since a ∈ S implies α ≤ a
              exfalso
              obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp haS
              exact absurd haα (not_lt_of_ge (of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hj)).2))
            exact ⟨fun _ => lt_of_lt_of_le haα (not_lt.mp hbα),
                   fun _ => lt_of_le_of_lt ha_M (hφm_mem b hbS).1⟩
          · exfalso
            obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hbS
            exact absurd hbα (not_lt_of_ge (of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hj)).2))
          · simp only [mapAtom, if_neg haα, if_neg hbα]
            exact ⟨fun hlt => by
              rcases lt_trichotomy a b with h | rfl | h
              · exact h
              · exact absurd hlt (lt_irrefl _)
              · exact absurd (lt_trans hlt (hφm_mono b hbS a haS h)) (lt_irrefl _),
              hφm_mono a haS b hbS⟩
      have hG_le_iff : ∀ a b, Good a → Good b → (mapAtom a ≤ mapAtom b ↔ a ≤ b) := fun a b ha hb => by
        rw [← not_lt, ← not_lt, hG_lt_iff b a hb ha]
      have hG_eq_iff : ∀ a b, Good a → Good b → (mapAtom a = mapAtom b ↔ a = b) := fun a b ha hb => by
        rw [le_antisymm_iff, le_antisymm_iff, hG_le_iff a b ha hb, hG_le_iff b a hb ha]
      have hmap_pw : ∀ x, (∀ a ∈ atomList x, Good a) → ((atomList x).map mapAtom).Pairwise (· ≥ ·) := by
        intro x hx
        refine List.pairwise_map.mpr ((atomList_pairwise x).imp_of_mem ?_)
        intro a b ha hb hab
        exact (hG_le_iff b a (hx b hb) (hx a ha)).mpr hab
      have hf_lt_α : ∀ x, (∀ a ∈ atomList x, Good a) → f x < α := fun x hx =>
        atomList_sum_lt_of_all_lt hprin hpos fun c hc => by
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
          exact hG_lt_α a (hx a ha)
      have hf_lt_iff : ∀ x y, (∀ a ∈ atomList x, Good a) → (∀ a ∈ atomList y, Good a) →
          (x < y ↔ f x < f y) := fun x y hx hy => by
        have hsum := list_lex_iff_sum_lt
          (fun c hc => by obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc; exact hG_prin a (atomList_isPrincipal x a ha) (hx a ha))
          (fun c hc => by obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc; exact hG_pos a (atomList_pos x a ha) (hx a ha))
          (hmap_pw x hx)
          (fun c hc => by obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc; exact hG_prin a (atomList_isPrincipal y a ha) (hy a ha))
          (fun c hc => by obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc; exact hG_pos a (atomList_pos y a ha) (hy a ha))
          (hmap_pw y hy)
        have hsum_orig := list_lex_iff_sum_lt
          (atomList_isPrincipal x) (atomList_pos x) (atomList_pairwise x)
          (atomList_isPrincipal y) (atomList_pos y) (atomList_pairwise y)
        rw [atomList_sum, atomList_sum] at hsum_orig
        change x < y ↔ ((atomList x).map mapAtom).sum < ((atomList y).map mapAtom).sum
        rw [hsum_orig, hsum]
        have hlex : ∀ l₁ l₂ : List Ordinal.{u},
            (∀ a ∈ l₁, Good a) → (∀ a ∈ l₂, Good a) →
            (List.Lex (· < ·) l₁ l₂ ↔ List.Lex (· < ·) (l₁.map mapAtom) (l₂.map mapAtom)) := by
          intro l₁; induction l₁ with
          | nil => intro l₂ _ _; cases l₂ <;> simp
          | cons a t₁ ih =>
            intro l₂ hl₁ hl₂; cases l₂ with
            | nil => simp
            | cons b t₂ =>
              have ha := hl₁ a (List.mem_cons_self)
              have hb := hl₂ b (List.mem_cons_self)
              have ht₁ := fun c hc => hl₁ c (List.mem_cons_of_mem _ hc)
              have ht₂ := fun c hc => hl₂ c (List.mem_cons_of_mem _ hc)
              constructor
              · intro h; cases h with
                | rel hlt => exact List.Lex.rel ((hG_lt_iff a b ha hb).mpr hlt)
                | cons h' => exact List.Lex.cons ((ih t₂ ht₁ ht₂).mp h')
              · intro h
                generalize h1 : (a :: t₁).map mapAtom = m1 at h
                generalize h2 : (b :: t₂).map mapAtom = m2 at h
                rw [List.map_cons] at h1 h2
                cases h with
                | nil => simp at h1
                | rel hlt =>
                  simp only [List.cons.injEq] at h1 h2
                  rw [← h1.1, ← h2.1] at hlt
                  exact List.Lex.rel ((hG_lt_iff a b ha hb).mp hlt)
                | cons h' =>
                  simp only [List.cons.injEq] at h1 h2
                  have heq_m : mapAtom a = mapAtom b := h1.1.trans h2.1.symm
                  have hab : a = b := (hG_eq_iff a b ha hb).mp heq_m
                  subst hab
                  rw [← h1.2, ← h2.2] at h'
                  exact List.Lex.cons ((ih t₂ ht₁ ht₂).mpr h')
        exact hlex (atomList x) (atomList y) hx hy
      have hf_le_iff : ∀ x y, (∀ a ∈ atomList x, Good a) → (∀ a ∈ atomList y, Good a) →
          (x ≤ y ↔ f x ≤ f y) := fun x y hx hy => by
        rw [← not_lt, ← not_lt, hf_lt_iff y x hy hx]
      have hf_eq_iff : ∀ x y, (∀ a ∈ atomList x, Good a) → (∀ a ∈ atomList y, Good a) →
          (x = y ↔ f x = f y) := fun x y hx hy => by
        rw [le_antisymm_iff, le_antisymm_iff, hf_le_iff x y hx hy, hf_le_iff y x hy hx]
      have hf_add : ∀ y z, (∀ a ∈ atomList y, Good a) → (∀ a ∈ atomList z, Good a) →
          f (y + z) = f y + f z := fun y z hy hz => by
        have hadd_list := atomList_add y z
        cases hz_l : atomList z with
        | nil =>
          have hz0 : z = 0 := by rw [← atomList_sum z, hz_l, List.sum_nil]
          simp [f, hz0, atomList_zero]
        | cons b t =>
          rw [hz_l] at hadd_list
          have hbG : Good b := hz b (by rw [hz_l]; exact List.mem_cons_self)
          have hpb_m : ∀ u v, u < mapAtom b → v < mapAtom b → u + v < mapAtom b :=
            hG_prin b (atomList_isPrincipal z b (by rw [hz_l]; exact List.mem_cons_self)) hbG
          have hposb_m : 0 < mapAtom b :=
            hG_pos b (atomList_pos z b (by rw [hz_l]; exact List.mem_cons_self)) hbG
          have hfilt_eq :
              ((atomList y).filter (fun a => decide (b ≤ a))).map mapAtom =
              ((atomList y).map mapAtom).filter (fun c => decide (mapAtom b ≤ c)) := by
            rw [List.filter_map]
            congr 1
            refine List.filter_congr fun a ha => ?_
            simp only [Function.comp_apply, decide_eq_decide]
            exact (hG_le_iff b a hbG (hy a ha)).symm
          change ((atomList (y + z)).map mapAtom).sum =
            ((atomList y).map mapAtom).sum + ((atomList z).map mapAtom).sum
          have habs := list_sum_add_absorb hpb_m hposb_m (hmap_pw y hy)
          rw [hadd_list, hz_l, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
              hfilt_eq, ← add_assoc, ← habs, add_assoc]
      have hf_good_add : ∀ y z, (∀ a ∈ atomList y, Good a) → (∀ a ∈ atomList z, Good a) →
          ∀ a ∈ atomList (y + z), Good a := fun y z hy hz a ha => by
        rw [atomList_add y z] at ha
        cases hz_l : atomList z with
        | nil => rw [hz_l] at ha; exact hy a ha
        | cons b t =>
          rw [hz_l] at ha
          rcases List.mem_append.mp ha with h1 | h2
          · exact hy a (List.mem_filter.mp h1).1
          · exact hz a (by rw [hz_l]; exact h2)
      have hf_id_of_le_M : ∀ x, x ≤ M → f x = x := fun x hxM => by
        have hmap_id : (atomList x).map mapAtom = atomList x :=
          (List.map_congr_left fun a ha => by
            have ha_le : a ≤ x := by
              have := ord_le_sum_of_mem ha
              rwa [atomList_sum] at this
            simp [mapAtom, lt_of_le_of_lt (le_trans ha_le hxM) hM_lt]).trans (List.map_id _)
        change ((atomList x).map mapAtom).sum = x
        rw [hmap_id, atomList_sum]
      have hf_id_of_lt_α : ∀ x, (∀ a ∈ atomList x, a < α) → f x = x := fun x hx => by
        have hmap_id : (atomList x).map mapAtom = atomList x :=
          (List.map_congr_left fun a ha => by simp [mapAtom, hx a ha]).trans (List.map_id _)
        change ((atomList x).map mapAtom).sum = x
        rw [hmap_id, atomList_sum]
      have hgood_p : ∀ i, ∀ a ∈ atomList (p i), Good a := fun i a ha => by
        left
        have ha_le : a ≤ p i := by
          have := ord_le_sum_of_mem ha
          rwa [atomList_sum] at this
        exact le_trans ha_le (Finset.le_sup (f := id)
          (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))
      have hgood_w : ∀ j, ∀ a ∈ atomList (w j), Good a := fun j a ha => by
        by_cases haα : a < α
        · left
          exact Finset.le_sup (f := id)
            (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
              List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ha, decide_eq_true haα⟩)⟩))
        · right
          exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
            List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ha, decide_eq_true (not_lt.mp haα)⟩)⟩
      have hgood_env : ∀ i : Fin (n + k), ∀ a ∈ atomList (envAppend p w i), Good a := fun i => by
        unfold envAppend
        cases finSumFinEquiv.symm i with
        | inl a => exact hgood_p a
        | inr c => exact hgood_w c
      have hS_ge_α : ∀ a ∈ S, α ≤ a := fun a ha => by
        obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp ha
        exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hj)).2
      let w' : Fin k → Ordinal.{u} := fun j => f (w j)
      have hw'_lt : ∀ j, w' j < α := fun j => hf_lt_α (w j) (hgood_w j)
      have hcomp_eq : f ∘ envAppend p w = envAppend p w' := by
        funext i
        change f (envAppend p w i) = envAppend p w' i
        unfold envAppend
        cases finSumFinEquiv.symm i with
        | inl a =>
          exact hf_id_of_le_M (p a) (Finset.le_sup (f := id)
            (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)))
        | inr c => rfl
      refine ⟨w', hw'_lt, ?_⟩
      rw [← hcomp_eq]
      refine evalQF_map f (envAppend p w) ?_ ?_ ?_ ?_ ?_ φ hev
      · intro i
        have := hf_eq_iff (envAppend p w i) 0 (hgood_env i) (by simp [atomList_zero])
        simpa [f, atomList_zero] using this
      · intro i j l
        rw [← hf_add _ _ (hgood_env j) (hgood_env l)]
        exact hf_eq_iff _ _ (hgood_env i) (hf_good_add _ _ (hgood_env j) (hgood_env l))
      · intro i j; exact hf_le_iff _ _ (hgood_env i) (hgood_env j)
      · intro i j; exact hf_lt_iff _ _ (hgood_env i) (hgood_env j)
      · intro i j ⟨hjδ, hxy⟩
        have hfy_lt_δ : f (envAppend p w j) < δ :=
          lt_of_lt_of_le (hf_lt_α _ (hgood_env j)) hαδ
        refine ⟨hfy_lt_δ, ?_⟩
        set x := envAppend p w i
        set y := envAppend p w j
        have hxG := hgood_env i
        have hyG := hgood_env j
        rcases lt_or_eq_of_le (le1_le hxy) with hlt_xy | heq_xy
        · by_cases hyα : y < α
          · have hxα : x < α := lt_trans hlt_xy hyα
            have hfx_eq : f x = x := hf_id_of_lt_α x fun a ha => lt_of_le_of_lt (by
              have := ord_le_sum_of_mem ha; rwa [atomList_sum] at this) hxα
            have hfy_eq : f y = y := hf_id_of_lt_α y fun a ha => lt_of_le_of_lt (by
              have := ord_le_sum_of_mem ha; rwa [atomList_sum] at this) hyα
            rwa [hfx_eq, hfy_eq]
          · push Not at hyα
            by_cases hxα : x < α
            · have hfx_eq : f x = x := hf_id_of_lt_α x fun a ha => lt_of_le_of_lt (by
                have := ord_le_sum_of_mem ha; rwa [atomList_sum] at this) hxα
              -- x ≤ M because every atom of x is in Good and < α, hence ≤ M!
              have hx_le_M : x ≤ M := by
                have hall : ∀ a ∈ atomList x, a ≤ M := fun a ha => by
                  rcases hxG a ha with h1 | h2
                  · exact h1
                  · exfalso
                    have hle_x : a ≤ x := by
                      have := ord_le_sum_of_mem ha
                      rwa [atomList_sum] at this
                    exact not_lt_of_ge (le_trans (hS_ge_α a h2) hle_x) hxα
                by_contra hgt; push Not at hgt
                -- Wait: x could be a finite sum of atoms ≤ M!
                -- Since f x = x, we just check: since hyα : α ≤ y, y has an atom a ∈ S,
                -- so f y ≥ φm a > M! Wait: we want x ≤ f y!
                -- Better: put x itself (if x < α) in T, wait T already has p i and atoms < α of w j!
                -- If x = w j₀ < α, then x is additively principal (since x < y and le1 x y)!
                -- So x is a single atom in atomList x, hence x ≤ M!!
                have hx_prin : ∀ u v : Ordinal.{u}, u < x → v < x → u + v < x := by
                  intro u v hu hv
                  by_contra hge; push Not at hge
                  let v' := x - u
                  have huv' : u + v' = x := Ordinal.add_sub_cancel_of_le (le_of_lt hu)
                  have hv'_lt : v' < x := lt_of_le_of_lt (by
                    by_contra hny; push Not at hny
                    have := (ord_add_lt_add_iff_left u _ _).mpr hny
                    rw [huv'] at this; exact not_lt_of_ge hge this) hv
                  let p0 : Fin 2 → Ordinal.{u} := ![u, v']
                  let w0 : Fin 1 → Ordinal.{u} := ![x]
                  let φ0 : PosQF (2 + 1) :=
                    .atom (.eqAdd (finSumFinEquiv (Sum.inr 0)) (finSumFinEquiv (Sum.inl 0))
                                  (finSumFinEquiv (Sum.inl 1)))
                  obtain ⟨w0', hw0', hev0'⟩ := ((le1_unfold x y).mp hxy).2 2 1 φ0 p0
                    (fun t => by fin_cases t <;> assumption)
                    ⟨w0, fun t => by fin_cases t; exact hlt_xy,
                     by change envAppend p0 w0 (finSumFinEquiv (Sum.inr 0)) = envAppend p0 w0 (finSumFinEquiv (Sum.inl 0)) + envAppend p0 w0 (finSumFinEquiv (Sum.inl 1)); rw [envAppend_inr', envAppend_inl', envAppend_inl']; exact huv'.symm⟩
                  have hEq : w0' 0 = u + v' := by
                    change envAppend p0 w0' (finSumFinEquiv (Sum.inr 0)) = envAppend p0 w0' (finSumFinEquiv (Sum.inl 0)) + envAppend p0 w0' (finSumFinEquiv (Sum.inl 1)) at hev0'
                    rwa [envAppend_inr', envAppend_inl', envAppend_inl'] at hev0'
                  rw [huv'] at hEq
                  exact absurd (hEq ▸ hw0' 0) (lt_irrefl x)
                have hlen : atomList x = [x] := by
                  by_cases hx0 : x = 0
                  · exfalso
                    let φ0 : PosQF (0 + 1) := .atom (.eqZero (finSumFinEquiv (Sum.inr 0)))
                    obtain ⟨w0', hw0', _⟩ := ((le1_unfold x y).mp hxy).2 0 1 φ0 Fin.elim0
                      (fun t => Fin.elim0 t)
                      ⟨![0], fun t => by fin_cases t; exact lt_of_le_of_lt (zero_le) hlt_xy,
                       by change envAppend Fin.elim0 ![0] (finSumFinEquiv (Sum.inr 0)) = 0; rw [envAppend_inr']; rfl⟩
                    have := hw0' 0; rw [hx0] at this; exact not_lt_zero this
                  · rw [atomList_ne_zero hx0]
                    have hlog_eq : Ordinal.omega0 ^ Ordinal.log Ordinal.omega0 x = x := by
                      refine le_antisymm (Ordinal.opow_log_le_self Ordinal.omega0 hx0) ?_
                      by_contra hlt_a; push Not at hlt_a
                      have hr_lt_x : x - Ordinal.omega0 ^ Ordinal.log Ordinal.omega0 x < x :=
                        ord_sub_lt_self hx0
                      have hsum := hx_prin _ _ hlt_a hr_lt_x
                      rw [Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self Ordinal.omega0 hx0)] at hsum
                      exact lt_irrefl x hsum
                    simp [hlog_eq, atomList_zero]
                exact not_le_of_gt hgt (hall x (by rw [hlen]; exact List.mem_cons_self))
              -- Since α ≤ y, atomList y has an element a ∈ S, so φm a ≤ f y
              have hfy_gt_M : M < f y := by
                have hexS : ∃ a ∈ atomList y, a ∈ S := by
                  by_contra hall_not; push Not at hall_not
                  have hall_lt : ∀ a ∈ atomList y, a < α := fun a ha => by
                    rcases hyG a ha with h1 | h2
                    · exact lt_of_le_of_lt h1 hM_lt
                    · exact absurd h2 (hall_not a ha)
                  have hy_lt := atomList_sum_lt_of_all_lt hprin hpos hall_lt
                  rw [atomList_sum] at hy_lt
                  exact not_lt_of_ge hyα hy_lt
                obtain ⟨a, ha_mem, haS⟩ := hexS
                have ha_ge : α ≤ a := hS_ge_α a haS
                have hmap_le : mapAtom a ≤ f y :=
                  ord_le_sum_of_mem (List.mem_map_of_mem ha_mem)
                rw [show mapAtom a = φm a from if_neg (not_lt_of_ge ha_ge)] at hmap_le
                exact lt_of_lt_of_le (hφm_mem a haS).1 hmap_le
              have hx_le_fy : x ≤ f y := le_of_lt (lt_of_le_of_lt hx_le_M hfy_gt_M)
              rw [hfx_eq]
              exact le1_convex (le1_convex hxy (le_of_lt hxα) hyα) hx_le_fy (le_of_lt (hf_lt_α y hyG))
            · push Not at hxα
              -- α ≤ x < y and le1 x y => x is additively principal, hence atomList x = [x] and x ∈ S!
              have hx_pos : 0 < x := lt_of_lt_of_le hpos hxα
              have hx_prin : ∀ u v : Ordinal.{u}, u < x → v < x → u + v < x := by
                intro u v hu hv
                by_contra hge; push Not at hge
                let v' := x - u
                have huv' : u + v' = x := Ordinal.add_sub_cancel_of_le (le_of_lt hu)
                have hv'_lt : v' < x := lt_of_le_of_lt (by
                  by_contra hny; push Not at hny
                  have := (ord_add_lt_add_iff_left u _ _).mpr hny
                  rw [huv'] at this; exact not_lt_of_ge hge this) hv
                let p0 : Fin 2 → Ordinal.{u} := ![u, v']
                let w0 : Fin 1 → Ordinal.{u} := ![x]
                let φ0 : PosQF (2 + 1) :=
                  .atom (.eqAdd (finSumFinEquiv (Sum.inr 0)) (finSumFinEquiv (Sum.inl 0))
                                (finSumFinEquiv (Sum.inl 1)))
                obtain ⟨w0', hw0', hev0'⟩ := ((le1_unfold x y).mp hxy).2 2 1 φ0 p0
                  (fun t => by fin_cases t <;> assumption)
                  ⟨w0, fun t => by fin_cases t; exact hlt_xy,
                   by change envAppend p0 w0 (finSumFinEquiv (Sum.inr 0)) = envAppend p0 w0 (finSumFinEquiv (Sum.inl 0)) + envAppend p0 w0 (finSumFinEquiv (Sum.inl 1)); rw [envAppend_inr', envAppend_inl', envAppend_inl']; exact huv'.symm⟩
                have hEq : w0' 0 = u + v' := by
                  change envAppend p0 w0' (finSumFinEquiv (Sum.inr 0)) = envAppend p0 w0' (finSumFinEquiv (Sum.inl 0)) + envAppend p0 w0' (finSumFinEquiv (Sum.inl 1)) at hev0'
                  rwa [envAppend_inr', envAppend_inl', envAppend_inl'] at hev0'
                rw [huv'] at hEq
                exact absurd (hEq ▸ hw0' 0) (lt_irrefl x)
              have hx_eq_opow : Ordinal.omega0 ^ Ordinal.log Ordinal.omega0 x = x := by
                refine le_antisymm (Ordinal.opow_log_le_self Ordinal.omega0 (ne_of_gt hx_pos)) ?_
                by_contra hlt_a; push Not at hlt_a
                have hr_lt : x - Ordinal.omega0 ^ Ordinal.log Ordinal.omega0 x < x :=
                  ord_sub_lt_self (ne_of_gt hx_pos)
                have := hx_prin _ _ hlt_a hr_lt
                rw [Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self Ordinal.omega0 (ne_of_gt hx_pos))] at this
                exact lt_irrefl x this
              have hx_list : atomList x = [x] := by
                rw [atomList_ne_zero (ne_of_gt hx_pos), hx_eq_opow]
                simp [atomList_zero]
              have hxS : x ∈ S := (hxG x (by rw [hx_list]; exact List.mem_cons_self)).resolve_left
                (not_le_of_gt (lt_of_lt_of_le hM_lt hxα))
              have hfx_eq : f x = φm x := by
                change ((atomList x).map mapAtom).sum = φm x
                rw [hx_list]; simp [mapAtom, not_lt_of_ge hxα]
              rw [hfx_eq]
              have hfx_le_fy : φm x ≤ f y := by
                rw [← hfx_eq]
                exact le_of_lt ((hf_lt_iff x y hxG hyG).mp hlt_xy)
              exact le1_convex (hφm_mem x hxS).2.2 hfx_le_fy (le_of_lt (hf_lt_α y hyG))
        · rw [heq_xy]; exact le1_refl _
  have hmemC : α ∈ classC := hle1_all
  have hmemC' : α ∈ classC' := by
    refine ⟨hpos, fun p hp => ?_⟩
    obtain ⟨β, hpβ, hβα, hle1⟩ := hlim p hp
    refine ⟨β, fun δ hβδ => ?_, hpβ, hβα⟩
    rcases le_or_gt δ α with hδα | hαδ
    · exact le1_convex hle1 hβδ hδα
    · exact le1_trans hle1 (hle1_all δ (le_of_lt hαδ))
  exact ⟨hprin, hle1_all, hmemC, hmemC'⟩

private lemma hull_closures (H : Set Ordinal.{u}) (hH : IsPosSigma1Elem H) :
    (0 : Ordinal.{u}) ∈ H ∧
    ∀ α β : Ordinal.{u}, α ∈ H → β ∈ H → α < β → β ∈ classC →
      ∃ γ ∈ classC, α < γ ∧ γ ∈ H ∧ ∀ δ ∈ classC, α < δ → γ ≤ δ := by
  constructor
  · let φ : PosQF (0 + 1) := .atom (.eqZero (finSumFinEquiv (Sum.inr 0)))
    obtain ⟨w', hw', hev'⟩ := hH 0 1 φ Fin.elim0 (fun i => Fin.elim0 i)
      ⟨![0], by
        change envAppend Fin.elim0 ![0] (finSumFinEquiv (Sum.inr 0)) = 0
        rw [envAppend_inr']; rfl⟩
    have h0 : w' 0 = 0 := by
      change envAppend Fin.elim0 w' (finSumFinEquiv (Sum.inr 0)) = 0 at hev'
      rwa [envAppend_inr'] at hev'
    exact h0 ▸ hw' 0
  · intro α β hαH hβH hαβ hβC
    let S : Set Ordinal.{u} := { γ | γ ∈ classC ∧ α < γ ∧ γ ∈ H }
    have hSne : S.Nonempty := ⟨β, hβC, hαβ, hβH⟩
    let γ : Ordinal.{u} := wellFounded_lt.min S hSne
    have hγ_mem : γ ∈ S := wellFounded_lt.min_mem S hSne
    have hγ_min : ∀ x ∈ S, ¬ (x < γ) := fun x hx => wellFounded_lt.not_lt_min S hx
    refine ⟨γ, hγ_mem.1, hγ_mem.2.1, hγ_mem.2.2, ?_⟩
    intro δ hδC hαδ
    by_contra hlt; push Not at hlt
    have hδγ : le1 δ γ := hδC γ (le_of_lt hlt)
    let p : Fin 2 → Ordinal.{u} := ![α, γ]
    let φ : PosQF (2 + 1) :=
      .and (.atom (.lt (finSumFinEquiv (Sum.inl 0)) (finSumFinEquiv (Sum.inr 0))))
        (.and (.atom (.lt (finSumFinEquiv (Sum.inr 0)) (finSumFinEquiv (Sum.inl 1))))
              (.atom (.le1 (finSumFinEquiv (Sum.inr 0)) (finSumFinEquiv (Sum.inl 1)))))
    have hpH : ∀ i, p i ∈ H := fun i => by fin_cases i; exact hαH; exact hγ_mem.2.2
    have hev : evalQF le1 (envAppend p ![δ]) φ := by
      change envAppend p ![δ] (finSumFinEquiv (Sum.inl 0)) < envAppend p ![δ] (finSumFinEquiv (Sum.inr 0)) ∧
             envAppend p ![δ] (finSumFinEquiv (Sum.inr 0)) < envAppend p ![δ] (finSumFinEquiv (Sum.inl 1)) ∧
             le1 (envAppend p ![δ] (finSumFinEquiv (Sum.inr 0))) (envAppend p ![δ] (finSumFinEquiv (Sum.inl 1)))
      rw [envAppend_inl', envAppend_inr', envAppend_inl']
      exact ⟨hαδ, hlt, hδγ⟩
    obtain ⟨w', hw', hev'⟩ := hH 2 1 φ p hpH ⟨![δ], hev⟩
    change envAppend p w' (finSumFinEquiv (Sum.inl 0)) < envAppend p w' (finSumFinEquiv (Sum.inr 0)) ∧
           envAppend p w' (finSumFinEquiv (Sum.inr 0)) < envAppend p w' (finSumFinEquiv (Sum.inl 1)) ∧
           le1 (envAppend p w' (finSumFinEquiv (Sum.inr 0))) (envAppend p w' (finSumFinEquiv (Sum.inl 1))) at hev'
    rw [envAppend_inl', envAppend_inr', envAppend_inl'] at hev'
    obtain ⟨hαw, hwγ, hw_le1⟩ := hev'
    have hwC : w' 0 ∈ classC := fun η hwη => by
      rcases le_or_gt η γ with hηγ | hγη
      · exact le1_convex hw_le1 hwη hηγ
      · exact le1_trans hw_le1 (hγ_mem.1 η (le_of_lt hγη))
    exact hγ_min (w' 0) ⟨hwC, hαw, hw' 0⟩ hwγ

theorem OMA.solution : type_of% @OMA.S_mo_487352.main :=
  ⟨le1_refl,
   fun _ _ => le1_le,
   fun _ _ _ => le1_convex,
   fun _ _ _ => le1_trans,
   fun _ _ hlt h _ => le1_add_principal_of_lt hlt h,
   fun _ hpos hlim => main_reflection hpos hlim,
   hull_closures⟩
