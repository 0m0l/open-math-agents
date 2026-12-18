import OMAStatements.S_mo_151848
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_151848

namespace OMA.X151848

theorem avg_prod {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℚ) :
    unifAvg f = unifAvg (fun a => unifAvg (fun b => f (a, b))) := by
  unfold unifAvg
  rw [Fintype.sum_prod_type, Fintype.card_prod, ← Finset.sum_div, Nat.cast_mul, div_div,
    mul_comm]

theorem avg_const {α : Type*} [Fintype α] [Nonempty α] (c : ℚ) :
    unifAvg (fun _ : α => c) = c := by
  unfold unifAvg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card α : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem avg_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℚ) :
    unifAvg (fun a => f (e a)) = unifAvg f := by
  unfold unifAvg
  rw [Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem avg_comm {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℚ) :
    unifAvg (fun a => unifAvg (fun b => f a b)) = unifAvg (fun b => unifAvg (fun a => f a b)) := by
  rw [← avg_prod (fun p : α × β => f p.1 p.2), ← avg_prod (fun p : β × α => f p.2 p.1),
    ← avg_equiv (Equiv.prodComm α β)]
  rfl

theorem avg_mono {α : Type*} [Fintype α] (f g : α → ℚ) (h : ∀ x, f x ≤ g x) :
    unifAvg f ≤ unifAvg g := by
  unfold unifAvg
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum (fun x _ => h x)

theorem avg_sub {α : Type*} [Fintype α] (f g : α → ℚ) :
    unifAvg (fun x => f x - g x) = unifAvg f - unifAvg g := by
  unfold unifAvg
  rw [Finset.sum_sub_distrib, sub_div]

section
variable {k : ℕ} (G : (Fin (k + 1) → Bool) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool))

def comb {β : Type*} {d : ℕ} (f1 f2 : (Fin d → Bool) → β) : (Fin (d + 1) → Bool) → β :=
  fun x => if x 0 = false then f1 (fun j => x j.succ) else f2 (fun j => x j.succ)

theorem tree_zero (d : ℕ) : ∀ s aux, ggmTree G d 0 s aux = ggmEval G d s := by
  induction d with
  | zero => intro s aux; funext x; rfl
  | succ d ih =>
    intro s aux; funext x
    simp only [ggmTree, ggmEval]
    rw [ih, ih]

theorem eval_succ (d : ℕ) (s) : ggmEval G (d + 1) s = comb (ggmEval G d (G s).1) (ggmEval G d (G s).2) := by
  funext x; simp only [ggmEval, comb]

theorem tree_succ (d c c1 c2 : ℕ) (h1 : min c (2 ^ d - 1) = c1) (h2 : c - (2 ^ d - 1) = c2) (s aux) :
    ggmTree G (d + 1) (c + 1) s aux =
      comb (ggmTree G d c1 (auxRoot aux).1 (auxLeft aux))
        (ggmTree G d c2 (auxRoot aux).2 (auxRight aux)) := by
  funext x; simp only [ggmTree, comb, h1, h2]

theorem plug_zero (d : ℕ) (z aux) :
    ggmPlug G (d + 1) 0 z aux = comb (ggmEval G d z.1) (ggmEval G d z.2) := by
  funext x; simp only [ggmPlug, comb]

theorem plug_left (d c : ℕ) (hc : c < 2 ^ d - 1) (z aux) :
    ggmPlug G (d + 1) (c + 1) z aux =
      comb (ggmPlug G d c z (auxLeft aux)) (ggmEval G d (auxRoot aux).2) := by
  funext x; simp only [ggmPlug, comb, hc, if_true]

theorem plug_right (d c : ℕ) (hc : ¬ c < 2 ^ d - 1) (z aux) :
    ggmPlug G (d + 1) (c + 1) z aux =
      comb (ggmTree G d (2 ^ d - 1) (auxRoot aux).1 (auxLeft aux))
        (ggmPlug G d (c - (2 ^ d - 1)) z (auxRight aux)) := by
  funext x; simp only [ggmPlug, comb, hc, if_false]

end

section
variable {α : Type}

theorem split_inj (d : ℕ) : Function.Injective
    (fun aux : Fin (2 ^ (d + 1) - 1) → α => (auxRoot aux, auxLeft aux, auxRight aux)) := by
  intro a b h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h0, hL, hR⟩ := h
  have h3 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
  have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  funext j
  obtain ⟨j, hj⟩ := j
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · exact h0
  · by_cases hlt : j < 2 ^ d
    · have := congrFun hL ⟨j - 1, by omega⟩
      simp only [auxLeft] at this
      have e : j - 1 + 1 = j := by omega
      simp only [e] at this
      exact this
    · have := congrFun hR ⟨j - 2 ^ d, by omega⟩
      simp only [auxRight] at this
      have e : j - 2 ^ d + 2 ^ d = j := by omega
      simp only [e] at this
      exact this

theorem split_bij [Fintype α] (d : ℕ) : Function.Bijective
    (fun aux : Fin (2 ^ (d + 1) - 1) → α => (auxRoot aux, auxLeft aux, auxRight aux)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨split_inj d, ?_⟩
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  rw [← pow_add, ← pow_succ']
  congr 1
  have h3 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
  have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  omega

noncomputable def join [Fintype α] (d : ℕ) (r : α) (L R : Fin (2 ^ d - 1) → α) : Fin (2 ^ (d + 1) - 1) → α :=
  (Equiv.ofBijective _ (split_bij (α := α) d)).symm (r, L, R)

theorem join_spec [Fintype α] (d : ℕ) (r : α) (L R : Fin (2 ^ d - 1) → α) :
    (auxRoot (join d r L R), auxLeft (join d r L R), auxRight (join d r L R)) = (r, L, R) :=
  Equiv.ofBijective_apply_symm_apply _ (split_bij (α := α) d) (r, L, R)

@[simp] theorem root_join [Fintype α] (d : ℕ) (r : α) (L R : Fin (2 ^ d - 1) → α) :
    auxRoot (join d r L R) = r := congrArg Prod.fst (join_spec d r L R)
@[simp] theorem left_join [Fintype α] (d : ℕ) (r : α) (L R : Fin (2 ^ d - 1) → α) :
    auxLeft (join d r L R) = L := congrArg (fun t => t.2.1) (join_spec d r L R)
@[simp] theorem right_join [Fintype α] (d : ℕ) (r : α) (L R : Fin (2 ^ d - 1) → α) :
    auxRight (join d r L R) = R := congrArg (fun t => t.2.2) (join_spec d r L R)

theorem avg_split [Fintype α] (d : ℕ) (f : (Fin (2 ^ (d + 1) - 1) → α) → ℚ) :
    unifAvg f = unifAvg (fun r => unifAvg fun L => unifAvg fun R => f (join d r L R)) := by
  rw [← avg_equiv (Equiv.ofBijective _ (split_bij (α := α) d)).symm, avg_prod]
  congr 1; funext r
  rw [avg_prod]
  rfl

end

theorem avg_split2 {β : Type} [Fintype β] (d : ℕ) (f : (Fin (2 ^ (d + 1) - 1) → β × β) → ℚ) :
    unifAvg f = unifAvg (fun r1 => unifAvg fun r2 => unifAvg fun L => unifAvg fun R =>
      f (join d (r1, r2) L R)) := by
  rw [avg_split, avg_prod]


section
variable {k : ℕ} (G : (Fin (k + 1) → Bool) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool))

theorem gen {Ω : Type} [Fintype Ω] (ζ : Ω → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool))
    (j : ℕ) (hj : j ≤ 1)
    (hbase : ∀ d (g : ((Fin (d + 1) → Bool) → (Fin (k + 1) → Bool)) → ℚ),
      unifAvg (fun ω : Fin (2 ^ (d + 1) - 1) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool) =>
        unifAvg fun u => g (ggmPlug G (d + 1) 0 (ζ u) ω)) =
      unifAvg (fun s => unifAvg fun aux => g (ggmTree G (d + 1) j s aux))) :
    ∀ d i, i < 2 ^ d - 1 → ∀ g : ((Fin d → Bool) → (Fin (k + 1) → Bool)) → ℚ,
      unifAvg (fun ω : Fin (2 ^ d - 1) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool) =>
        unifAvg fun u => g (ggmPlug G d i (ζ u) ω)) =
      unifAvg (fun s => unifAvg fun aux => g (ggmTree G d (i + j) s aux)) := by
  intro d
  induction d with
  | zero => intro i hi; simp at hi
  | succ d ih =>
    intro i hi g
    rcases i with _ | c
    · simpa using hbase d g
    have h3 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    rw [show c + 1 + j = (c + j) + 1 by omega]
    by_cases hc : c < 2 ^ d - 1
    · simp only [plug_left G d c hc, tree_succ G d (c + j) (c + j) 0 (by omega) (by omega),
        tree_zero]
      rw [avg_split2]
      simp only [avg_const]
      rw [avg_split2]
      simp only [root_join, left_join, avg_const]
      conv_rhs => rw [avg_comm]
      refine congrArg unifAvg (funext fun r2 => ?_)
      exact ih c hc (fun f => g (comb f (ggmEval G d r2)))
    · simp only [plug_right G d c hc, tree_succ G d (c + j) (2 ^ d - 1) (c - (2 ^ d - 1) + j)
        (by omega) (by omega)]
      rw [avg_split2]
      simp only [avg_const]
      rw [avg_split2]
      simp only [root_join, left_join, right_join, avg_const]
      refine congrArg unifAvg (funext fun r1 => ?_)
      conv_rhs => rw [avg_comm]
      refine congrArg unifAvg (funext fun L => ?_)
      exact ih (c - (2 ^ d - 1)) (by omega) (fun f => g (comb (ggmTree G d (2 ^ d - 1) r1 L) f))


theorem base_a (d : ℕ) (g : ((Fin (d + 1) → Bool) → (Fin (k + 1) → Bool)) → ℚ) :
    unifAvg (fun ω : Fin (2 ^ (d + 1) - 1) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool) =>
      unifAvg fun u => g (ggmPlug G (d + 1) 0 (G u) ω)) =
    unifAvg (fun s => unifAvg fun aux : Fin (2 ^ (d + 1) - 1) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool) =>
      g (ggmTree G (d + 1) 0 s aux)) := by
  simp only [plug_zero, tree_zero, eval_succ, avg_const]

theorem tree_one (d : ℕ) (s aux) :
    ggmTree G (d + 1) 1 s aux = comb (ggmEval G d (auxRoot aux).1) (ggmEval G d (auxRoot aux).2) := by
  rw [← tree_zero G d (auxRoot aux).1 (auxLeft aux), ← tree_zero G d (auxRoot aux).2 (auxRight aux)]
  exact tree_succ G d 0 0 0 (by simp) (by simp) s aux

theorem base_b (d : ℕ) (g : ((Fin (d + 1) → Bool) → (Fin (k + 1) → Bool)) → ℚ) :
    unifAvg (fun ω : Fin (2 ^ (d + 1) - 1) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool) =>
      unifAvg fun u => g (ggmPlug G (d + 1) 0 (id u) ω)) =
    unifAvg (fun s => unifAvg fun aux : Fin (2 ^ (d + 1) - 1) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool) =>
      g (ggmTree G (d + 1) 1 s aux)) := by
  simp only [plug_zero, tree_one, avg_const, id]
  rw [avg_split2]
  simp only [root_join, avg_const]
  rw [avg_prod]

theorem comb_map {β γ : Type*} {d : ℕ} (φ : β → γ) (f1 f2 : (Fin d → Bool) → β) :
    (fun x => φ (comb f1 f2 x)) = comb (fun y => φ (f1 y)) (fun y => φ (f2 y)) := by
  funext x; simp only [comb]; split_ifs <;> rfl

theorem comb_bij (d : ℕ) : Function.Bijective
    (fun p : ((Fin d → Bool) → Bool) × ((Fin d → Bool) → Bool) => comb p.1 p.2) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only at h
    have ha : a = a' := by
      funext y
      have := congrFun h (Fin.cons false y)
      simpa [comb] using this
    have hb : b = b' := by
      funext y
      have := congrFun h (Fin.cons true y)
      simpa [comb] using this
    rw [ha, hb]
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [← pow_add, pow_succ]
    congr 1
    ring

theorem full_unif (d : ℕ) : ∀ (h : ((Fin d → Bool) → Bool) → ℚ),
    unifAvg (fun s => unifAvg fun aux : Fin (2 ^ d - 1) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool) =>
      h (fun x => ggmTree G d (2 ^ d - 1) s aux x 0)) = unifAvg h := by
  induction d with
  | zero =>
    intro h
    show unifAvg (fun s : Fin (k + 1) → Bool => unifAvg fun _ : Fin (2 ^ 0 - 1) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool) =>
      h (fun _ => s 0)) = unifAvg h
    simp only [avg_const]
    rw [← avg_equiv (Fin.consEquiv fun _ : Fin (k + 1) => Bool), avg_prod]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, avg_const]
    rw [← avg_equiv (Equiv.funUnique (Fin 0 → Bool) Bool).symm]
    rfl
  | succ d ih =>
    intro h
    have h3 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    obtain ⟨c, hc⟩ : ∃ c, 2 ^ (d + 1) - 1 = c + 1 := ⟨2 ^ (d + 1) - 2, by omega⟩
    have key : ∀ s aux, (fun x => ggmTree G (d + 1) (2 ^ (d + 1) - 1) s aux x 0) =
        comb (fun y => ggmTree G d (2 ^ d - 1) (auxRoot aux).1 (auxLeft aux) y 0)
          (fun y => ggmTree G d (2 ^ d - 1) (auxRoot aux).2 (auxRight aux) y 0) := by
      intro s aux
      rw [hc, tree_succ G d c (2 ^ d - 1) (2 ^ d - 1) (by omega) (by omega)]
      exact comb_map (fun t : Fin (k + 1) → Bool => t 0) _ _
    simp only [key, avg_const]
    rw [avg_split2]
    simp only [root_join, left_join, right_join]
    have e1 : ∀ r1 L, unifAvg (fun r2 => unifAvg fun R : Fin (2 ^ d - 1) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool) =>
        h (comb (fun y => ggmTree G d (2 ^ d - 1) r1 L y 0) (fun y => ggmTree G d (2 ^ d - 1) r2 R y 0))) =
        unifAvg (fun b2 => h (comb (fun y => ggmTree G d (2 ^ d - 1) r1 L y 0) b2)) :=
      fun r1 L => ih (fun b2 => h (comb (fun y => ggmTree G d (2 ^ d - 1) r1 L y 0) b2))
    have e2 : ∀ r1, unifAvg (fun r2 : Fin (k + 1) → Bool => unifAvg fun L : Fin (2 ^ d - 1) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool) =>
        unifAvg fun R : Fin (2 ^ d - 1) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool) =>
        h (comb (fun y => ggmTree G d (2 ^ d - 1) r1 L y 0) (fun y => ggmTree G d (2 ^ d - 1) r2 R y 0))) =
        unifAvg (fun b2 => unifAvg fun L : Fin (2 ^ d - 1) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool) =>
          h (comb (fun y => ggmTree G d (2 ^ d - 1) r1 L y 0) b2)) := by
      intro r1
      rw [avg_comm]
      simp only [e1]
      rw [avg_comm]
    simp only [e2]
    rw [avg_comm]
    have e3 : ∀ b2 : (Fin d → Bool) → Bool, unifAvg (fun r1 : Fin (k + 1) → Bool => unifAvg fun L : Fin (2 ^ d - 1) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool) =>
        h (comb (fun y => ggmTree G d (2 ^ d - 1) r1 L y 0) b2)) = unifAvg (fun b1 => h (comb b1 b2)) :=
      fun b2 => ih (fun b1 => h (comb b1 b2))
    simp only [e3]
    rw [avg_comm, ← avg_prod (fun p : ((Fin d → Bool) → Bool) × ((Fin d → Bool) → Bool) => h (comb p.1 p.2))]
    exact avg_equiv (Equiv.ofBijective _ (comb_bij d)) h


theorem hyb_eq {m : ℕ} (C : ((Fin m → Bool) → Bool) → Bool) (c : ℕ) :
    boolProb (fun p : (Fin (k + 1) → Bool) ×
          (Fin (2 ^ m - 1) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool)) =>
          C (hybridFunc G m c p.1 p.2)) =
      unifAvg (fun s => unifAvg fun aux : Fin (2 ^ m - 1) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool) =>
        (fun f : (Fin m → Bool) → (Fin (k + 1) → Bool) => if C (fun x => f x 0) then (1 : ℚ) else 0)
          (ggmTree G m c s aux)) := by
  unfold boolProb
  rw [avg_prod]
  rfl

theorem part3a {m : ℕ} (C : ((Fin m → Bool) → Bool) → Bool) (i : ℕ) (hi : i < 2 ^ m - 1) :
    unifAvg (fun ω : Fin (2 ^ m - 1) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool) =>
            boolProb (fun s => C (plugFunc G m i (G s) ω))) =
          boolProb (fun p : (Fin (k + 1) → Bool) ×
            (Fin (2 ^ m - 1) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool)) =>
            C (hybridFunc G m i p.1 p.2)) := by
  rw [hyb_eq]
  have := gen G G 0 (by norm_num) (base_a G) m i hi
    (fun f : (Fin m → Bool) → (Fin (k + 1) → Bool) => if C (fun x => f x 0) then (1 : ℚ) else 0)
  exact this

theorem part3b {m : ℕ} (C : ((Fin m → Bool) → Bool) → Bool) (i : ℕ) (hi : i < 2 ^ m - 1) :
    unifAvg (fun ω : Fin (2 ^ m - 1) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool) =>
            boolProb (fun z => C (plugFunc G m i z ω))) =
          boolProb (fun p : (Fin (k + 1) → Bool) ×
            (Fin (2 ^ m - 1) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool)) =>
            C (hybridFunc G m (i + 1) p.1 p.2)) := by
  rw [hyb_eq]
  exact gen G id 1 le_rfl (base_b G) m i hi
    (fun f : (Fin m → Bool) → (Fin (k + 1) → Bool) => if C (fun x => f x 0) then (1 : ℚ) else 0)

theorem part1 {m : ℕ} (C : ((Fin m → Bool) → Bool) → Bool) :
    boolProb (fun p : (Fin (k + 1) → Bool) ×
          (Fin (2 ^ m - 1) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool)) =>
          C (hybridFunc G m 0 p.1 p.2)) =
        boolProb (fun s => C (ggmFunc G m s)) := by
  rw [hyb_eq]
  simp only [tree_zero, avg_const]
  rfl

theorem part2 {m : ℕ} (C : ((Fin m → Bool) → Bool) → Bool) :
    boolProb (fun p : (Fin (k + 1) → Bool) ×
          (Fin (2 ^ m - 1) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool)) =>
          C (hybridFunc G m (2 ^ m - 1) p.1 p.2)) =
        boolProb C := by
  rw [hyb_eq]
  exact full_unif G m (fun b => if C b then (1 : ℚ) else 0)

theorem part4 {m : ℕ} (hm : 1 ≤ m) (C : ((Fin m → Bool) → Bool) → Bool) :
    ∃ (i : Fin (2 ^ m - 1))
          (ω : Fin (2 ^ m - 1) → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool)),
        |boolProb C - boolProb (fun s => C (ggmFunc G m s))| / ((2 ^ m - 1 : ℕ) : ℚ) ≤
          |boolProb (fun z => C (plugFunc G m i.1 z ω)) -
           boolProb (fun s => C (plugFunc G m i.1 (G s) ω))| := by
  set N := 2 ^ m - 1 with hN
  have hN1 : 1 ≤ N := by
    have : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    omega
  have : Nonempty (Fin N) := ⟨⟨0, hN1⟩⟩
  let Δ : ℕ → (Fin N → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool)) → ℚ := fun i ω =>
    boolProb (fun z => C (plugFunc G m i z ω)) - boolProb (fun s => C (plugFunc G m i (G s) ω))
  obtain ⟨⟨i0, ω0⟩, hmax⟩ := Finite.exists_max (fun p : Fin N × (Fin N → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool)) =>
    |Δ p.1.1 p.2|)
  refine ⟨i0, ω0, ?_⟩
  set M := |Δ i0.1 ω0|
  let hyb : ℕ → ℚ := fun c => boolProb (fun p : (Fin (k + 1) → Bool) ×
          (Fin N → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool)) =>
          C (hybridFunc G m c p.1 p.2))
  have hstep : ∀ i ∈ Finset.range N, |hyb (i + 1) - hyb i| ≤ M := by
    intro i hi
    rw [Finset.mem_range] at hi
    have e : hyb (i + 1) - hyb i = unifAvg (fun ω => Δ i ω) := by
      simp only [hyb, Δ]
      rw [avg_sub, part3a G C i hi, part3b G C i hi]
    rw [e, abs_le]
    have hb : ∀ ω, |Δ i ω| ≤ M := fun ω => hmax (⟨i, hi⟩, ω)
    constructor
    · calc -M = unifAvg (fun _ : Fin N → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool) => -M) :=
            (avg_const _).symm
        _ ≤ _ := avg_mono _ _ (fun ω => (abs_le.mp (hb ω)).1)
    · calc unifAvg (fun ω => Δ i ω) ≤ unifAvg (fun _ : Fin N → (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool) => M) :=
            avg_mono _ _ (fun ω => (abs_le.mp (hb ω)).2)
        _ = M := avg_const _
  have htel : hyb N - hyb 0 = ∑ i ∈ Finset.range N, (hyb (i + 1) - hyb i) :=
    (Finset.sum_range_sub hyb N).symm
  have hb : |hyb N - hyb 0| ≤ N * M := by
    rw [htel]
    calc |∑ i ∈ Finset.range N, (hyb (i + 1) - hyb i)| ≤ ∑ i ∈ Finset.range N, |hyb (i + 1) - hyb i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range N, M := Finset.sum_le_sum hstep
      _ = N * M := by simp
  have e1 : hyb N = boolProb C := part2 G C
  have e0 : hyb 0 = boolProb (fun s => C (ggmFunc G m s)) := part1 G C
  rw [← e1, ← e0, div_le_iff₀ (by exact_mod_cast hN1), mul_comm]
  exact hb

end
end OMA.X151848

open OMA.X151848 in
theorem OMA.solution : type_of% @OMA.S_mo_151848.main := by
  intro k m hm G C
  refine ⟨part1 G C, part2 G C, fun i hi => ⟨part3a G C i hi, part3b G C i hi⟩, part4 G hm C, ?_⟩
  intro δ hfalse hδ
  obtain ⟨i, ω, h⟩ := part4 G hm C
  refine ⟨i, ω, le_trans ?_ h⟩
  have h0 : boolProb (fun s => C (ggmFunc G m s)) = 0 := by
    unfold boolProb unifAvg
    simp [hfalse]
  rw [h0, sub_zero]
  exact div_le_div_of_nonneg_right (le_trans hδ (le_abs_self _)) (by positivity)
