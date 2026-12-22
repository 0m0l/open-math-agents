import OMAStatements.S_mo_127151
import Mathlib

namespace OMA.S_mo_127151

variable {V : Type}

lemma bd_single (k : ℕ) (σ : Fin (k + 2) → V) :
    bd V k (Finsupp.single σ 1) =
      ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (σ ∘ i.succAbove) (1 : ℤ) := by
  simp [bd]

noncomputable def cone (v : V) (k : ℕ) : Chains V k →ₗ[ℤ] Chains V (k + 1) :=
  Finsupp.lmapDomain ℤ ℤ (fun τ : Fin (k + 1) → V => (Fin.cons v τ : Fin (k + 2) → V))

lemma cone_single (v : V) (k : ℕ) (τ : Fin (k + 1) → V) (a : ℤ) :
    cone v k (Finsupp.single τ a) = Finsupp.single (Fin.cons v τ : Fin (k + 2) → V) a := by
  simp [cone]

lemma cons_comp_zero (v : V) (k : ℕ) (τ : Fin (k + 1) → V) :
    (Fin.cons v τ : Fin (k + 2) → V) ∘ (0 : Fin (k + 2)).succAbove = τ := by
  funext j; simp

lemma cons_comp_succ (v : V) (k : ℕ) (τ : Fin (k + 2) → V) (j : Fin (k + 2)) :
    (Fin.cons v τ : Fin (k + 3) → V) ∘ (j.succ).succAbove =
      (Fin.cons v (τ ∘ j.succAbove) : Fin (k + 2) → V) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · simp [Fin.succ_succAbove_succ]

noncomputable def eps : Chains V 0 →ₗ[ℤ] ℤ := Finsupp.linearCombination ℤ (fun _ => (1 : ℤ))

lemma bd_cone (v : V) (k : ℕ) (x : Chains V (k + 1)) :
    bd V (k + 1) (cone v (k + 1) x) = x - cone v k (bd V k x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | single τ a =>
    have : Finsupp.single τ a = a • Finsupp.single τ (1 : ℤ) := by simp
    rw [this]; simp only [map_zsmul]
    rw [cone_single, bd_single, bd_single, Fin.sum_univ_succ]
    simp only [cons_comp_zero, Fin.val_zero, pow_zero, one_smul, Fin.val_succ, cons_comp_succ,
      map_sum, map_zsmul, cone_single, pow_succ]
    simp [Finset.sum_neg_distrib, smul_sub, sub_eq_add_neg]

lemma bd_cone_zero (v : V) (x : Chains V 0) :
    bd V 0 (cone v 0 x) = x - eps x • Finsupp.single (fun _ => v) 1 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_smul]; abel
  | single τ a =>
    have : Finsupp.single τ a = a • Finsupp.single τ (1 : ℤ) := by simp
    rw [this]; simp only [map_zsmul]
    rw [cone_single, bd_single, Fin.sum_univ_two]
    have h1 : (Fin.cons v τ : Fin 2 → V) ∘ (1 : Fin 2).succAbove = fun _ => v := by
      funext j; fin_cases j; rfl
    rw [cons_comp_zero, h1]
    simp [eps, smul_sub, sub_eq_add_neg]


lemma single_eq_smul {k : ℕ} (τ : Fin (k + 1) → V) (a : ℤ) :
    (Finsupp.single τ a : Chains V k) = a • Finsupp.single τ (1 : ℤ) := by simp

lemma eps_bd (x : Chains V 1) : eps (bd V 0 x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single τ a =>
    rw [single_eq_smul, map_zsmul, map_zsmul, bd_single, Fin.sum_univ_two]
    simp [eps]

lemma cons_self (k : ℕ) (σ : Fin (k + 2) → V) :
    (Fin.cons (σ 0) (Fin.tail σ) : Fin (k + 2) → V) = σ := Fin.cons_self_tail σ

lemma bd_bd (k : ℕ) (x : Chains V (k + 2)) : bd V k (bd V (k + 1) x) = 0 := by
  induction k with
  | zero =>
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single σ a =>
      rw [← cons_self 1 σ, ← cone_single, bd_cone, map_sub, bd_cone_zero, eps_bd]
      simp
  | succ k ih =>
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single σ a =>
      rw [← cons_self (k + 2) σ, ← cone_single, bd_cone, map_sub, bd_cone, ih]
      simp

lemma supp_ind {α : Type} {A : Set α} {P : (α →₀ ℤ) → Prop} (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y)) (hsmul : ∀ (r : ℤ) x, P x → P (r • x))
    (hs : ∀ a ∈ A, P (Finsupp.single a 1)) : ∀ x ∈ Finsupp.supported ℤ ℤ A, P x := by
  intro x hx
  rw [Finsupp.supported_eq_span_single] at hx
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨a, ha, rfl⟩ := hy; exact hs a ha
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul r y _ hy => exact hsmul r y hy

lemma all_ind {α : Type} {P : (α →₀ ℤ) → Prop} (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y)) (hsmul : ∀ (r : ℤ) x, P x → P (r • x))
    (hs : ∀ a, P (Finsupp.single a 1)) : ∀ x, P x := by
  intro x
  exact supp_ind (A := Set.univ) h0 hadd hsmul (fun a _ => hs a) x (by simp)

lemma map_supp {α β : Type} (f : (α →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ)) (A : Set α) (B : Set β)
    (h : ∀ a ∈ A, f (Finsupp.single a 1) ∈ Finsupp.supported ℤ ℤ B) :
    ∀ x ∈ Finsupp.supported ℤ ℤ A, f x ∈ Finsupp.supported ℤ ℤ B :=
  supp_ind (by simp) (fun x y hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun r x hx => by rw [map_zsmul]; exact Submodule.smul_mem _ r hx) h


section ord
variable [LinearOrder V]

noncomputable def scone (v : V) (k : ℕ) : Chains V k →ₗ[ℤ] Chains V (k + 1) :=
  Finsupp.linearCombination ℤ (fun τ : Fin (k + 1) → V =>
    if v < τ 0 then Finsupp.single (Fin.cons v τ : Fin (k + 2) → V) (1 : ℤ) else 0)

lemma scone_single (v : V) (k : ℕ) (τ : Fin (k + 1) → V) :
    scone v k (Finsupp.single τ 1) = if v < τ 0 then cone v k (Finsupp.single τ 1) else 0 := by
  simp [scone, cone_single]

lemma scone_eq_cone (v : V) (k : ℕ) (x : Chains V k)
    (hx : x ∈ Finsupp.supported ℤ ℤ {τ : Fin (k + 1) → V | v < τ 0}) :
    scone v k x = cone v k x := by
  refine supp_ind (P := fun x => scone v k x = cone v k x) (by simp)
    (fun x y hx hy => by simp only [map_add, hx, hy])
    (fun r x hx => by simp only [map_zsmul, hx]) ?_ x hx
  intro τ hτ
  rw [scone_single, if_pos (show v < τ 0 from hτ)]

lemma scone_bd_self (k : ℕ) (τ : Fin (k + 2) → V) (hτ : StrictMono τ) :
    scone (τ 0) k (bd V k (Finsupp.single τ 1)) = Finsupp.single τ 1 := by
  rw [bd_single, Fin.sum_univ_succ, map_add, map_sum]
  have h1 : ∀ j : Fin (k + 1), scone (τ 0) k
      ((-1 : ℤ) ^ ((j.succ : Fin (k + 2)) : ℕ) •
        Finsupp.single (τ ∘ (j.succ : Fin (k + 2)).succAbove) (1 : ℤ)) = 0 := by
    intro j
    rw [map_zsmul, scone_single, if_neg]
    · simp
    · simp [Fin.succ_succAbove_zero]
  rw [Finset.sum_eq_zero (fun j _ => h1 j), add_zero, map_zsmul, scone_single, if_pos]
  · rw [cone_single]
    have : (Fin.cons (τ 0) (τ ∘ (0 : Fin (k + 2)).succAbove) : Fin (k + 2) → V) = τ := by
      rw [Fin.succAbove_zero]; exact Fin.cons_self_tail τ
    rw [this]; simp
  · simp only [Fin.succAbove_zero, Function.comp_apply]
    exact hτ (Fin.succ_pos 0)

lemma scone_bd (k : ℕ) (v : V) (x : Chains V (k + 1))
    (hx : x ∈ Finsupp.supported ℤ ℤ {τ : Fin (k + 2) → V | StrictMono τ ∧ v ≤ τ 0}) :
    bd V (k + 1) (scone v (k + 1) x) = x - scone v k (bd V k x) := by
  refine supp_ind (P := fun x => bd V (k + 1) (scone v (k + 1) x) = x - scone v k (bd V k x))
    (by simp) (fun x y hx hy => by simp only [map_add, hx, hy]; abel)
    (fun r x hx => by simp only [map_zsmul, hx, smul_sub]) ?_ x hx
  rintro τ ⟨hτ, hv⟩
  by_cases h : v < τ 0
  · rw [scone_single, if_pos h, bd_cone, scone_eq_cone]
    rw [bd_single]
    refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ ?_)
    refine Finsupp.single_mem_supported ℤ _ ?_
    show v < τ (i.succAbove 0)
    exact lt_of_lt_of_le h (hτ.monotone (Fin.zero_le _))
  · have : v = τ 0 := le_antisymm hv (not_lt.1 h)
    subst this
    rw [scone_single, if_neg (lt_irrefl _), scone_bd_self k τ hτ, map_zero]
    simp

lemma scone_bd_zero (v : V) (x : Chains V 0)
    (hx : x ∈ Finsupp.supported ℤ ℤ {τ : Fin 1 → V | v ≤ τ 0}) :
    bd V 0 (scone v 0 x) = x - eps x • Finsupp.single (fun _ => v) 1 := by
  refine supp_ind (P := fun x => bd V 0 (scone v 0 x) = x - eps x • Finsupp.single (fun _ => v) 1)
    (by simp) (fun x y hx hy => by simp only [map_add, hx, hy, add_smul]; abel)
    (fun r x hx => by simp only [map_zsmul, hx, smul_sub, smul_eq_mul, mul_smul]) ?_ x hx
  intro τ hv
  by_cases h : v < τ 0
  · rw [scone_single, if_pos h, bd_cone_zero]
  · have : v = τ 0 := le_antisymm hv (not_lt.1 h)
    have hτ : τ = fun _ => v := by
      funext i; rw [Fin.fin_one_eq_zero i, this]
    rw [scone_single, if_neg h, hτ]
    simp [eps]

noncomputable def mn {k : ℕ} (σ : Fin (k + 1) → V) : V := Finset.univ.inf' Finset.univ_nonempty σ

lemma mn_le {k : ℕ} (σ : Fin (k + 1) → V) (i : Fin (k + 1)) : mn σ ≤ σ i :=
  Finset.inf'_le _ (Finset.mem_univ i)

lemma mn_mem {k : ℕ} (σ : Fin (k + 1) → V) : mn σ ∈ Set.range σ := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin (k + 1))) σ
  exact ⟨i, hi.symm⟩

lemma mn_strict {k : ℕ} (σ : Fin (k + 1) → V) (hσ : StrictMono σ) : mn σ = σ 0 :=
  le_antisymm (mn_le σ 0) (Finset.le_inf' _ _ fun i _ => hσ.monotone (Fin.zero_le i))

noncomputable def pi : (k : ℕ) → Chains V k →ₗ[ℤ] Chains V k
  | 0 => LinearMap.id
  | k + 1 => Finsupp.linearCombination ℤ (fun σ : Fin (k + 2) → V =>
      scone (mn σ) k (pi k (bd V k (Finsupp.single σ 1))))

lemma pi_zero (x : Chains V 0) : pi 0 x = x := rfl

lemma pi_succ_single (k : ℕ) (σ : Fin (k + 2) → V) :
    pi (k + 1) (Finsupp.single σ 1) = scone (mn σ) k (pi k (bd V k (Finsupp.single σ 1))) := by
  simp [pi]

def Tset (A : Set V) (k : ℕ) : Set (Fin (k + 1) → V) := {τ | ∀ i, τ i ∈ A}
def Sset (A : Set V) (k : ℕ) : Set (Fin (k + 1) → V) := {τ | StrictMono τ ∧ ∀ i, τ i ∈ A}

lemma bd_supp (k : ℕ) (A : Set V) (x : Chains V (k + 1))
    (hx : x ∈ Finsupp.supported ℤ ℤ (Tset A (k + 1))) :
    bd V k x ∈ Finsupp.supported ℤ ℤ (Tset A k) := by
  refine map_supp (bd V k) _ _ ?_ x hx
  intro τ hτ
  rw [bd_single]
  refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ ?_)
  exact Finsupp.single_mem_supported ℤ _ (fun j => hτ _)

lemma scone_supp (k : ℕ) (A : Set V) (v : V) (hv : v ∈ A) (x : Chains V k)
    (hx : x ∈ Finsupp.supported ℤ ℤ (Sset A k)) :
    scone v k x ∈ Finsupp.supported ℤ ℤ (Sset A (k + 1)) := by
  refine map_supp (scone v k) _ _ ?_ x hx
  rintro τ ⟨hτ, hA⟩
  rw [scone_single]
  split_ifs with h
  · rw [cone_single]
    refine Finsupp.single_mem_supported ℤ _ ⟨?_, ?_⟩
    · show StrictMono (Matrix.vecCons v τ)
      exact strictMono_vecCons.2 ⟨h, hτ⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hv
      · simpa using hA j
  · exact Submodule.zero_mem _

lemma cone_supp (k : ℕ) (A : Set V) (v : V) (hv : v ∈ A) (x : Chains V k)
    (hx : x ∈ Finsupp.supported ℤ ℤ (Tset A k)) :
    cone v k x ∈ Finsupp.supported ℤ ℤ (Tset A (k + 1)) := by
  refine map_supp (cone v k) _ _ ?_ x hx
  intro τ hA
  rw [cone_single]
  refine Finsupp.single_mem_supported ℤ _ ?_
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using hv
  · simpa using hA j

lemma S_sub_T (A : Set V) (k : ℕ) : Sset A k ⊆ Tset A k := fun _ h => h.2

lemma T_mono {A B : Set V} (h : A ⊆ B) (k : ℕ) : Tset A k ⊆ Tset B k := fun _ hτ i => h (hτ i)
lemma S_mono {A B : Set V} (h : A ⊆ B) (k : ℕ) : Sset A k ⊆ Sset B k :=
  fun _ hτ => ⟨hτ.1, fun i => h (hτ.2 i)⟩

lemma pi_supp (k : ℕ) (A : Set V) (x : Chains V k)
    (hx : x ∈ Finsupp.supported ℤ ℤ (Tset A k)) :
    pi k x ∈ Finsupp.supported ℤ ℤ (Sset A k) := by
  induction k generalizing A with
  | zero =>
    rw [pi_zero]
    refine Finsupp.supported_mono ?_ hx
    intro τ hτ
    refine ⟨fun a b hab => ?_, hτ⟩
    have ha := Fin.fin_one_eq_zero a
    have hb := Fin.fin_one_eq_zero b
    subst ha hb
    exact absurd hab (lt_irrefl _)
  | succ k ih =>
    refine map_supp (pi (k + 1)) _ _ ?_ x hx
    intro σ hσ
    rw [pi_succ_single]
    have h1 := ih (Set.range σ) (bd V k (Finsupp.single σ 1))
      (bd_supp k _ _ (Finsupp.single_mem_supported ℤ _ (fun i => ⟨i, rfl⟩)))
    have h2 := scone_supp k _ (mn σ) (mn_mem σ) _ h1
    refine Finsupp.supported_mono (S_mono ?_ _) h2
    rintro _ ⟨i, rfl⟩
    exact hσ i

lemma pi_chain (k : ℕ) (x : Chains V (k + 1)) : bd V k (pi (k + 1) x) = pi k (bd V k x) := by
  induction k with
  | zero =>
    refine all_ind (P := fun x => bd V 0 (pi 1 x) = pi 0 (bd V 0 x)) (by simp)
      (fun x y hx hy => by simp only [map_add, hx, hy])
      (fun r x hx => by simp only [map_zsmul, hx]) ?_ x
    intro σ
    rw [pi_succ_single]
    show bd V 0 (scone (mn σ) 0 (bd V 0 (Finsupp.single σ 1))) = bd V 0 (Finsupp.single σ 1)
    rw [scone_bd_zero, eps_bd, zero_smul, sub_zero]
    rw [bd_single]
    refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ ?_)
    exact Finsupp.single_mem_supported ℤ _ (mn_le σ _)
  | succ k ih =>
    refine all_ind (P := fun x => bd V (k + 1) (pi (k + 2) x) = pi (k + 1) (bd V (k + 1) x))
      (by simp) (fun x y hx hy => by simp only [map_add, hx, hy])
      (fun r x hx => by simp only [map_zsmul, hx]) ?_ x
    intro σ
    rw [pi_succ_single, scone_bd, ih, bd_bd, map_zero, map_zero, sub_zero]
    have h1 := pi_supp (k + 1) (Set.range σ) (bd V (k + 1) (Finsupp.single σ 1))
      (bd_supp (k + 1) _ _ (Finsupp.single_mem_supported ℤ _ (fun i => ⟨i, rfl⟩)))
    refine Finsupp.supported_mono ?_ h1
    rintro τ ⟨hτ, hA⟩
    refine ⟨hτ, ?_⟩
    obtain ⟨i, hi⟩ := hA 0
    rw [← hi]; exact mn_le σ i

lemma pi_fix (k : ℕ) (σ : Fin (k + 1) → V) (hσ : StrictMono σ) :
    pi k (Finsupp.single σ 1) = Finsupp.single σ 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pi_succ_single]
    have : pi k (bd V k (Finsupp.single σ 1)) = bd V k (Finsupp.single σ 1) := by
      rw [bd_single, map_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [map_zsmul, ih _ (hσ.comp (Fin.strictMono_succAbove i))]
    rw [this, mn_strict σ hσ, scone_bd_self k σ hσ]

end ord


section ord2
variable [LinearOrder V]

noncomputable def H : (k : ℕ) → Chains V k →ₗ[ℤ] Chains V (k + 1)
  | 0 => 0
  | k + 1 => Finsupp.linearCombination ℤ (fun σ : Fin (k + 2) → V =>
      cone (mn σ) (k + 1) (Finsupp.single σ 1 - pi (k + 1) (Finsupp.single σ 1)
        - H k (bd V k (Finsupp.single σ 1))))

lemma H_zero (x : Chains V 0) : H 0 x = 0 := rfl

lemma H_succ_single (k : ℕ) (σ : Fin (k + 2) → V) :
    H (k + 1) (Finsupp.single σ 1) = cone (mn σ) (k + 1) (Finsupp.single σ 1 -
      pi (k + 1) (Finsupp.single σ 1) - H k (bd V k (Finsupp.single σ 1))) := by
  simp [H]

lemma H_supp (k : ℕ) (A : Set V) (x : Chains V k)
    (hx : x ∈ Finsupp.supported ℤ ℤ (Tset A k)) :
    H k x ∈ Finsupp.supported ℤ ℤ (Tset A (k + 1)) := by
  induction k generalizing A with
  | zero => rw [H_zero]; exact Submodule.zero_mem _
  | succ k ih =>
    refine map_supp (H (k + 1)) _ _ ?_ x hx
    intro σ hσ
    rw [H_succ_single]
    have hs : Finsupp.single σ (1 : ℤ) ∈ Finsupp.supported ℤ ℤ (Tset (Set.range σ) (k + 1)) :=
      Finsupp.single_mem_supported ℤ _ (fun i => ⟨i, rfl⟩)
    have h1 := Finsupp.supported_mono (S_sub_T _ _) (pi_supp (k + 1) _ _ hs)
    have h2 := ih (Set.range σ) _ (bd_supp k _ _ hs)
    have h3 := cone_supp (k + 1) _ (mn σ) (mn_mem σ) _
      (Submodule.sub_mem _ (Submodule.sub_mem _ hs h1) h2)
    refine Finsupp.supported_mono (T_mono ?_ _) h3
    rintro _ ⟨i, rfl⟩
    exact hσ i

lemma homotopy (k : ℕ) (x : Chains V (k + 1)) :
    bd V (k + 1) (H (k + 1) x) + H k (bd V k x) = x - pi (k + 1) x := by
  induction k with
  | zero =>
    refine all_ind (P := fun x => bd V 1 (H 1 x) + H 0 (bd V 0 x) = x - pi 1 x) (by simp)
      (fun x y hx hy => by simp only [map_add] at hx hy ⊢; rw [← sub_add_sub_comm, ← hx, ← hy]; abel)
      (fun r x hx => by simp only [map_zsmul, ← smul_add, hx, smul_sub]) ?_ x
    intro σ
    have hy : bd V 0 (Finsupp.single σ 1 - pi (0 + 1) (Finsupp.single σ 1)
        - H 0 (bd V 0 (Finsupp.single σ 1))) = 0 := by
      rw [H_zero, sub_zero, map_sub, pi_chain, pi_zero, sub_self]
    rw [H_succ_single, bd_cone, hy, map_zero, sub_zero, H_zero]
    simp
  | succ k ih =>
    refine all_ind (P := fun x => bd V (k + 2) (H (k + 2) x) + H (k + 1) (bd V (k + 1) x)
        = x - pi (k + 2) x) (by simp)
      (fun x y hx hy => by simp only [map_add] at hx hy ⊢; rw [← sub_add_sub_comm, ← hx, ← hy]; abel)
      (fun r x hx => by simp only [map_zsmul, ← smul_add, hx, smul_sub]) ?_ x
    intro σ
    have e := ih (bd V (k + 1) (Finsupp.single σ 1))
    rw [bd_bd, map_zero, add_zero] at e
    have hy : bd V (k + 1) (Finsupp.single σ 1 - pi (k + 1 + 1) (Finsupp.single σ 1)
        - H (k + 1) (bd V (k + 1) (Finsupp.single σ 1))) = 0 := by
      rw [map_sub, map_sub, pi_chain, e, sub_self]
    rw [H_succ_single, bd_cone, hy, map_zero, sub_zero]
    abel

lemma strict_fin1 (τ : Fin 1 → V) : StrictMono τ := by
  intro a b hab
  have ha := Fin.fin_one_eq_zero a
  have hb := Fin.fin_one_eq_zero b
  subst ha hb
  exact absurd hab (lt_irrefl _)

lemma face_of (faces : Set (Finset V))
    (hf : ∀ s ∈ faces, ∀ t : Finset V, t ⊆ s → t.Nonempty → t ∈ faces)
    {k m : ℕ} (σ : Fin (k + 1) → V) (hσ : Finset.univ.image σ ∈ faces)
    (τ : Fin (m + 1) → V) (hτ : τ ∈ Tset (Set.range σ) m) : Finset.univ.image τ ∈ faces := by
  refine hf _ hσ _ ?_ (Finset.univ_nonempty.image _)
  intro x hx
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx ⊢
  obtain ⟨i, rfl⟩ := hx
  exact hτ i

end ord2

end OMA.S_mo_127151

open OMA.S_mo_127151

theorem OMA.solution : type_of% @OMA.S_mo_127151.main := by
  intro V _ faces hf
  have hpiD : ∀ k, ∀ x ∈ orderedChains faces k, pi k x ∈ simplicialChains faces k := by
    intro k
    refine map_supp (pi k) _ _ ?_
    intro σ hσ
    have hs : Finsupp.single σ (1 : ℤ) ∈ Finsupp.supported ℤ ℤ (Tset (Set.range σ) k) :=
      Finsupp.single_mem_supported ℤ _ (fun i => ⟨i, rfl⟩)
    refine Finsupp.supported_mono ?_ (pi_supp k _ _ hs)
    intro τ hτ
    exact ⟨face_of faces hf σ hσ τ hτ.2, hτ.1⟩
  have hHD : ∀ k, ∀ x ∈ orderedChains faces k, H k x ∈ orderedChains faces (k + 1) := by
    intro k
    refine map_supp (H k) _ _ ?_
    intro σ hσ
    have hs : Finsupp.single σ (1 : ℤ) ∈ Finsupp.supported ℤ ℤ (Tset (Set.range σ) k) :=
      Finsupp.single_mem_supported ℤ _ (fun i => ⟨i, rfl⟩)
    refine Finsupp.supported_mono ?_ (H_supp k _ _ hs)
    intro τ hτ
    exact face_of faces hf σ hσ τ hτ
  refine ⟨?_, ?_, ?_⟩
  · unfold orderedChains simplicialChains
    congr 1
    ext σ
    simp only [Set.mem_ofPred_eq, iff_self_and]
    intro _
    exact strict_fin1 σ
  · intro k z hz hbz
    refine ⟨pi (k + 1) z, hpiD _ z hz, H (k + 1) z, hHD _ z hz, ?_⟩
    have e := homotopy k z
    rw [hbz, map_zero, add_zero] at e
    rw [e]; abel
  · intro k c hc b hb hbc
    refine ⟨pi (k + 1) b, hpiD _ b hb, ?_⟩
    rw [pi_chain, hbc]
    refine supp_ind (P := fun c => pi k c = c) (by simp)
      (fun x y hx hy => by simp only [map_add, hx, hy])
      (fun r x hx => by simp only [map_zsmul, hx]) ?_ c hc
    intro σ hσ
    exact pi_fix k σ hσ.2
