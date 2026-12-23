import OMAStatements.S_mo_360628
import Mathlib

-- Problem: mo-360628
-- Upstream: https://mathoverflow.net/questions/360628
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace Sol360628
open OMA.S_mo_360628

abbrev FZ (α : Type) := α →₀ ℤ
noncomputable def E {α : Type} (a : α) : FZ α := Finsupp.single a 1
noncomputable def lc {α M : Type} [AddCommGroup M] (g : α → M) : FZ α →ₗ[ℤ] M :=
  Finsupp.linearCombination ℤ g
theorem lc_E {α M : Type} [AddCommGroup M] (g : α → M) (a : α) : lc g (E a) = g a := by
  simp [lc, E]
theorem single_E {α : Type} (a : α) (c : ℤ) : Finsupp.single a c = c • E a := by
  simp [E]
theorem lext {α M : Type} [AddCommGroup M] {f g : FZ α →ₗ[ℤ] M} (h : ∀ a, f (E a) = g (E a)) :
    f = g := by
  apply Finsupp.lhom_ext
  intro a c
  rw [single_E, map_smul, map_smul, h]

noncomputable def toF {α : Type} : List (ℤ × α) → FZ α
  | [] => 0
  | p :: r => p.1 • E p.2 + toF r

theorem evalZ_eq {α : Type} [DecidableEq α] (v : List (ℤ × α)) (x : α) : evalZ v x = toF v x := by
  induction v with
  | nil => rfl
  | cons p r ih =>
    obtain ⟨c, y⟩ := p
    simp only [evalZ, toF, Finsupp.add_apply, ih, Finsupp.smul_apply, E]
    by_cases h : y = x
    · simp [h]
    · simp [h]

noncomputable def lin {α β : Type} (f : LinMap α β) : FZ α →ₗ[ℤ] FZ β := lc (fun x => toF (f x))
theorem lin_E {α β : Type} (f : LinMap α β) (x : α) : lin f (E x) = toF (f x) := lc_E _ _

theorem linEq_iff {α β : Type} [DecidableEq β] (f g : LinMap α β) : LinEq f g ↔ lin f = lin g := by
  constructor
  · intro h
    apply lext
    intro a
    rw [lin_E, lin_E]
    ext y
    rw [← evalZ_eq, ← evalZ_eq, h]
  · intro h x y
    rw [evalZ_eq, evalZ_eq, ← lin_E, ← lin_E, h]

theorem toF_append {α : Type} (u v : List (ℤ × α)) : toF (u ++ v) = toF u + toF v := by
  induction u with
  | nil => simp [toF]
  | cons p r ih => simp [toF, ih, add_assoc]

theorem toF_fm {α β : Type} (φ : FZ α →ₗ[ℤ] FZ β) (G : ℤ × α → List (ℤ × β))
    (h : ∀ c y, toF (G (c, y)) = c • φ (E y)) (v : List (ℤ × α)) : toF (v.flatMap G) = φ (toF v) := by
  induction v with
  | nil => simp [toF]
  | cons p r ih =>
    obtain ⟨c, y⟩ := p
    rw [List.flatMap_cons, toF_append, ih, h]; simp [toF]

theorem toF_mp {α β : Type} (φ : FZ α →ₗ[ℤ] FZ β) (G : ℤ × α → ℤ × β)
    (h : ∀ c y, (G (c, y)).1 • E (G (c, y)).2 = c • φ (E y)) (v : List (ℤ × α)) :
    toF (v.map G) = φ (toF v) := by
  induction v with
  | nil => simp [toF]
  | cons p r ih =>
    obtain ⟨c, y⟩ := p
    rw [List.map_cons, toF, ih, h]; simp [toF]

theorem toF_scale {α : Type} (k : ℤ) (v : List (ℤ × α)) : toF (scaleZ k v) = k • toF v := by
  have := toF_mp (k • LinearMap.id) (fun p : ℤ × α => (k * p.1, p.2))
    (by intro c y; simp [smul_smul, mul_comm]) v
  simpa [scaleZ] using this

theorem lin_comp {α β γ : Type} (g : LinMap β γ) (f : LinMap α β) :
    lin (linComp g f) = lin g ∘ₗ lin f := by
  apply lext; intro a
  rw [lin_E, LinearMap.comp_apply, lin_E, linComp]
  apply toF_fm
  intro c y
  rw [toF_scale, lin_E]
theorem lin_add {α β : Type} (f g : LinMap α β) : lin (linAdd f g) = lin f + lin g := by
  apply lext; intro a
  rw [lin_E, LinearMap.add_apply, lin_E, lin_E, linAdd, toF_append]
theorem lin_zero {α β : Type} : lin (linZero : LinMap α β) = 0 := by
  apply lext; intro a
  rw [lin_E]; rfl
theorem lin_id {α : Type} : lin (linId : LinMap α α) = LinearMap.id := by
  apply lext; intro a
  rw [lin_E]; simp [linId, toF]

noncomputable def bil {α β γ : Type} (op : α → β → γ) : FZ α →ₗ[ℤ] FZ β →ₗ[ℤ] FZ γ :=
  lc (fun a => lc (fun b => E (op a b)))
theorem bil_E {α β γ : Type} (op : α → β → γ) (a : α) (b : β) : bil op (E a) (E b) = E (op a b) := by
  rw [bil, lc_E, lc_E]
noncomputable abbrev T {α β : Type} : FZ α →ₗ[ℤ] FZ β →ₗ[ℤ] FZ (α × β) := bil Prod.mk
noncomputable def tm {α β γ δ : Type} (f : FZ α →ₗ[ℤ] FZ γ) (g : FZ β →ₗ[ℤ] FZ δ) :
    FZ (α × β) →ₗ[ℤ] FZ (γ × δ) := lc (fun p => T (f (E p.1)) (g (E p.2)))
theorem tm_E {α β γ δ : Type} (f : FZ α →ₗ[ℤ] FZ γ) (g : FZ β →ₗ[ℤ] FZ δ) (a : α) (b : β) :
    tm f g (E (a, b)) = T (f (E a)) (g (E b)) := lc_E _ _

theorem bext {α β M : Type} [AddCommGroup M] {f g : FZ α →ₗ[ℤ] FZ β →ₗ[ℤ] M}
    (h : ∀ a b, f (E a) (E b) = g (E a) (E b)) (x : FZ α) (y : FZ β) : f x y = g x y := by
  have : f = g := lext (fun a => lext (fun b => h a b))
  rw [this]
theorem tm_T {α β γ δ : Type} (f : FZ α →ₗ[ℤ] FZ γ) (g : FZ β →ₗ[ℤ] FZ δ) (x : FZ α) (y : FZ β) :
    tm f g (T x y) = T (f x) (g y) := by
  refine bext (f := (T).compr₂ (tm f g)) (g := (T).compl₁₂ f g) ?_ x y
  intro a b
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, bil_E, tm_E]
theorem tm_tm {α β γ δ ε ζ : Type} (f : FZ α →ₗ[ℤ] FZ γ) (g : FZ β →ₗ[ℤ] FZ δ)
    (f' : FZ γ →ₗ[ℤ] FZ ε) (g' : FZ δ →ₗ[ℤ] FZ ζ) (z : FZ (α × β)) :
    tm f' g' (tm f g z) = tm (f' ∘ₗ f) (g' ∘ₗ g) z := by
  have : tm f' g' ∘ₗ tm f g = tm (f' ∘ₗ f) (g' ∘ₗ g) := by
    apply lext; rintro ⟨a, b⟩
    simp only [LinearMap.comp_apply, tm_E, tm_T]
  exact LinearMap.congr_fun this z
theorem tm_addl {α β γ δ : Type} (f f' : FZ α →ₗ[ℤ] FZ γ) (g : FZ β →ₗ[ℤ] FZ δ) :
    tm (f + f') g = tm f g + tm f' g := by
  apply lext; rintro ⟨a, b⟩
  simp [tm_E]
theorem tm_addr {α β γ δ : Type} (f : FZ α →ₗ[ℤ] FZ γ) (g g' : FZ β →ₗ[ℤ] FZ δ) :
    tm f (g + g') = tm f g + tm f g' := by
  apply lext; rintro ⟨a, b⟩
  simp [tm_E]
theorem tm_smull {α β γ δ : Type} (c : ℤ) (f : FZ α →ₗ[ℤ] FZ γ) (g : FZ β →ₗ[ℤ] FZ δ) :
    tm (c • f) g = c • tm f g := by
  apply lext; rintro ⟨a, b⟩
  simp [tm_E]
theorem tm_smulr {α β γ δ : Type} (c : ℤ) (f : FZ α →ₗ[ℤ] FZ γ) (g : FZ β →ₗ[ℤ] FZ δ) :
    tm f (c • g) = c • tm f g := by
  apply lext; rintro ⟨a, b⟩
  simp [tm_E]

theorem sZ_add (a b : ℤ) : signZ (a + b) = signZ a * signZ b := by
  unfold signZ
  rcases Int.emod_two_eq_zero_or_one a with h | h <;> rcases Int.emod_two_eq_zero_or_one b with h' | h' <;>
    simp [Int.add_emod, h, h']
theorem sZ_sq (a : ℤ) : signZ a * signZ a = 1 := by
  unfold signZ; split_ifs <;> rfl
theorem sZ_one : signZ 1 = -1 := rfl
theorem sZ_neg_one : signZ (-1) = -1 := rfl

noncomputable def sg {α : Type} (d : α → ℤ) : FZ α →ₗ[ℤ] FZ α := lc (fun a => signZ (d a) • E a)
theorem sg_E {α : Type} (d : α → ℤ) (a : α) : sg d (E a) = signZ (d a) • E a := lc_E _ _
theorem sg_sg {α : Type} (d : α → ℤ) : sg d ∘ₗ sg d = LinearMap.id := by
  apply lext; intro a; simp [sg_E, smul_smul, sZ_sq]

theorem toF_sg {α : Type} (d : α → ℤ) (s : ℤ) (v : List (ℤ × α)) (h : ∀ p ∈ v, signZ (d p.2) = s) :
    sg d (toF v) = s • toF v := by
  induction v with
  | nil => simp [toF]
  | cons p r ih =>
    rw [toF, map_add, map_smul, sg_E, ih (fun q hq => h q (List.mem_cons_of_mem _ hq)),
      h p List.mem_cons_self, smul_add, smul_comm]
theorem odd_op {α β : Type} (d₁ : α → ℤ) (d₂ : β → ℤ) (f : LinMap α β) (h : IsOddMap d₁ d₂ f) :
    sg d₂ ∘ₗ lin f = - (lin f ∘ₗ sg d₁) := by
  apply lext; intro a
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, sg_E, lin_E, map_smul]
  rw [toF_sg d₂ _ _ (h a), neg_smul]

theorem lin_tl {α β γ : Type} (f : LinMap α β) :
    lin (tensorLeft (γ := γ) f) = tm (lin f) LinearMap.id := by
  apply lext; rintro ⟨a, b⟩
  rw [lin_E, tm_E, lin_E, tensorLeft]
  exact toF_mp ((T).flip (E b)) _ (by intro c y; simp [bil_E]) _
theorem lin_tr {α β γ : Type} (d : α → ℤ) (g : LinMap β γ) :
    lin (tensorRight d g) = tm (sg d) (lin g) := by
  apply lext; rintro ⟨a, b⟩
  rw [lin_E, tm_E, lin_E, tensorRight, sg_E]
  exact toF_mp (T (signZ (d a) • E a)) _ (by intro c y; simp [bil_E, smul_smul, mul_comm]) _
theorem lin_tre {α β γ : Type} (g : LinMap β γ) :
    lin (tensorRightEven (α := α) g) = tm LinearMap.id (lin g) := by
  apply lext; rintro ⟨a, b⟩
  rw [lin_E, tm_E, lin_E, tensorRightEven]
  exact toF_mp (T (E a)) _ (by intro c y; simp [bil_E]) _
theorem lin_tb {α β γ δ : Type} (f : LinMap α β) (g : LinMap γ δ) :
    lin (tensorBoth f g) = tm (lin f) (lin g) := by
  apply lext; rintro ⟨a, b⟩
  rw [lin_E, tm_E, lin_E, lin_E, tensorBoth]
  refine toF_fm ((T).flip (toF (g b))) _ ?_ _
  intro c y
  refine (toF_mp (c • T (E y)) _ ?_ _).trans ?_
  · intro c' y'; simp [bil_E, smul_smul, mul_comm]
  · simp
noncomputable def asc {α β γ : Type} : FZ ((α × β) × γ) →ₗ[ℤ] FZ (α × (β × γ)) :=
  lc (fun p => E (p.1.1, (p.1.2, p.2)))
theorem lin_asc {α β γ : Type} : lin (assocProd : LinMap ((α × β) × γ) _) = asc := by
  apply lext; intro p
  rw [lin_E, asc, lc_E]; simp [assocProd, toF]
theorem asc_T {α β γ : Type} (a : FZ α) (b : FZ β) (c : FZ γ) :
    asc (T (T a b) c) = T a (T b c) := by
  have h1 : ∀ (b : β) (c : γ) (a : FZ α), asc (T (T a (E b)) (E c)) = T a (T (E b) (E c)) := by
    intro b c a
    have := LinearMap.congr_fun (lext (f := asc ∘ₗ (T).flip (E c) ∘ₗ (T).flip (E b))
      (g := (T).flip (T (E b) (E c))) (by intro a; simp [bil_E, asc, lc_E])) a
    simpa using this
  refine bext (f := ((T).compr₂ asc) ∘ₗ (T a)) (g := (T).compr₂ (T a)) ?_ b c
  intro b c
  simpa using h1 b c a

theorem app_eq {α M : Type} [AddCommGroup M] {f g : FZ α →ₗ[ℤ] M} (h : f = g) (x : FZ α) :
    f x = g x := by rw [h]

section words
variable {α : Type}
noncomputable def S : FZ α →ₗ[ℤ] FZ (NEWord α) := lc (fun a => E (NEWord.single a))
noncomputable def Kc : FZ α →ₗ[ℤ] FZ (NEWord α) →ₗ[ℤ] FZ (NEWord α) := bil NEWord.cons
theorem S_E (a : α) : S (E a) = E (NEWord.single a) := lc_E _ _
theorem Kc_E (a : α) (w : NEWord α) : Kc (E a) (E w) = E (NEWord.cons a w) := bil_E _ _ _
noncomputable def Dl : FZ (NEWord α) →ₗ[ℤ] FZ (NEWord α × NEWord α) := lin deconcat
theorem Dl_S (x : FZ α) : Dl (S x) = 0 := by
  refine app_eq (f := Dl ∘ₗ S) (g := 0) (lext fun a => ?_) x
  simp [S_E, Dl, lin_E, deconcat, toF]
theorem Dl_cons (x : α) (u : NEWord α) : Dl (E (NEWord.cons x u)) =
    T (S (E x)) (E u) + tm (Kc (E x)) LinearMap.id (Dl (E u)) := by
  rw [Dl, lin_E, deconcat, toF, S_E, bil_E, one_smul, lin_E]
  congr 1
  apply toF_mp
  rintro c ⟨y, z⟩
  simp [tm_E, Kc_E, bil_E]
theorem Dl_Kc (x : FZ α) (v : FZ (NEWord α)) : Dl (Kc x v) =
    T (S x) v + tm (Kc x) LinearMap.id (Dl v) := by
  have h1 : ∀ (a : α) (v : FZ (NEWord α)), Dl (Kc (E a) v) =
      T (S (E a)) v + tm (Kc (E a)) LinearMap.id (Dl v) := by
    intro a v
    refine app_eq (f := Dl ∘ₗ Kc (E a)) (g := T (S (E a)) + tm (Kc (E a)) LinearMap.id ∘ₗ Dl)
      (lext fun u => ?_) v
    simp [Kc_E, Dl_cons]
  induction x using Finsupp.induction_linear with
  | zero =>
    have : tm (0 : FZ (NEWord α) →ₗ[ℤ] FZ (NEWord α)) (LinearMap.id : FZ (NEWord α) →ₗ[ℤ] _) = 0 := by
      apply lext; rintro ⟨a, b⟩; simp [tm_E]
    simp [this]
  | add f g hf hg =>
    simp only [map_add, LinearMap.add_apply, hf, hg, tm_addl]; abel
  | single a c =>
    rw [single_E]
    simp only [map_smul, LinearMap.smul_apply, h1, tm_smull, smul_add]

theorem Dl_coassoc (w : FZ (NEWord α)) :
    asc (tm Dl LinearMap.id (Dl w)) = tm LinearMap.id Dl (Dl w) := by
  refine app_eq (f := asc ∘ₗ tm Dl LinearMap.id ∘ₗ Dl) (g := tm LinearMap.id Dl ∘ₗ Dl)
    (lext fun u => ?_) w
  simp only [LinearMap.comp_apply]
  induction u with
  | single a => rw [← S_E, Dl_S]; simp
  | cons a u ih =>
    rw [Dl_cons, map_add, map_add, map_add, tm_T, tm_T, Dl_S, map_zero, LinearMap.zero_apply,
      map_zero, zero_add, tm_tm, tm_tm, LinearMap.id_apply]
    have e1 : asc ∘ₗ tm (Dl ∘ₗ Kc (E a)) (LinearMap.id ∘ₗ LinearMap.id) =
        T (S (E a)) + tm (Kc (E a)) LinearMap.id ∘ₗ asc ∘ₗ tm Dl (LinearMap.id : FZ (NEWord α) →ₗ[ℤ] _) := by
      apply lext; rintro ⟨p, q⟩
      simp only [LinearMap.comp_apply, LinearMap.add_apply, tm_E, Dl_Kc, map_add, LinearMap.id_apply,
        asc_T, bil_E]
      congr 1
      refine app_eq (f := asc ∘ₗ (T).flip (E q) ∘ₗ tm (Kc (E a)) LinearMap.id)
        (g := tm (Kc (E a)) LinearMap.id ∘ₗ asc ∘ₗ (T).flip (E q)) (lext ?_) _
      rintro ⟨r, s⟩
      simp only [LinearMap.comp_apply, LinearMap.flip_apply, tm_E, asc_T, LinearMap.id_apply]
      rw [← bil_E Prod.mk r s, asc_T, tm_T]; rfl
    have := app_eq e1 (Dl (E u))
    simp only [LinearMap.comp_apply, LinearMap.add_apply] at this
    rw [this, ih, tm_tm]
    rfl

def len : NEWord α → ℕ
  | NEWord.single _ => 1
  | NEWord.cons _ u => len u + 1
theorem len_pos (w : NEWord α) : 0 < len w := by cases w <;> simp [len]

theorem Dl_supp {M : Type} [AddCommGroup M] (w : NEWord α) (φ : FZ (NEWord α × NEWord α) →ₗ[ℤ] M)
    (h : ∀ p q, len p + len q = len w → φ (E (p, q)) = 0) : φ (Dl (E w)) = 0 := by
  induction w generalizing φ with
  | single a => rw [← S_E, Dl_S, map_zero]
  | cons a u ih =>
    rw [Dl_cons, map_add, S_E, bil_E, h _ _ (by simp [len]; omega), zero_add]
    refine ih (φ ∘ₗ tm (Kc (E a)) LinearMap.id) ?_
    intro p q hpq
    simp only [LinearMap.comp_apply, tm_E, Kc_E, LinearMap.id_apply, bil_E]
    exact h _ _ (by simp [len]; omega)

noncomputable def Pr : FZ (NEWord α) →ₗ[ℤ] FZ α :=
  lc (fun w => match w with | NEWord.single a => E a | NEWord.cons _ _ => 0)
theorem Pr_S (x : FZ α) : Pr (S x) = x := by
  refine app_eq (f := Pr ∘ₗ S) (g := LinearMap.id) (lext fun a => ?_) x
  simp [S_E, Pr, lc_E]
theorem Pr_K (x : FZ α) (v : FZ (NEWord α)) : Pr (Kc x v) = 0 := by
  refine bext (f := (Kc).compr₂ Pr) (g := 0) ?_ x v
  intro a b
  simp [Kc_E, Pr, lc_E]

theorem ker_zero (v : FZ (NEWord α)) (h1 : Dl v = 0) (h2 : Pr v = 0) : v = 0 := by
  let ρ : FZ (NEWord α × NEWord α) →ₗ[ℤ] FZ (NEWord α) :=
    lc (fun p => match p.1 with | NEWord.single a => E (NEWord.cons a p.2) | NEWord.cons _ _ => 0)
  have : S ∘ₗ Pr + ρ ∘ₗ Dl = LinearMap.id := by
    apply lext; intro w
    cases w with
    | single a =>
      rw [← S_E]; simp [Dl_S, Pr_S]
    | cons a u =>
      have h0 : ρ ∘ₗ tm (Kc (E a)) LinearMap.id = 0 := by
        apply lext; rintro ⟨p, q⟩
        simp [tm_E, Kc_E, bil_E, ρ, lc_E]
      have h0' := app_eq h0 (Dl (E u))
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h0'
      simp only [LinearMap.add_apply, LinearMap.comp_apply, Dl_cons, map_add, h0']
      rw [← Kc_E, Pr_K, S_E, bil_E]
      simp [ρ, lc_E, Kc_E]
  have h := app_eq this v
  simpa [h1, h2] using h.symm

theorem killer {Y : Type} (F : FZ (NEWord α) →ₗ[ℤ] FZ (NEWord α)) (hP : Pr ∘ₗ F = 0)
    (h : ∀ w, (∀ p, len p < len w → F (E p) = 0) → Dl (F (E w)) = 0) : F = 0 := by
  apply lext
  have : ∀ n w, len w = n → F (E w) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro w hw
      exact ker_zero _ (h w (fun p hp => ih _ (hw ▸ hp) p rfl)) (app_eq hP (E w))
  intro w; simpa using this _ w rfl

variable (d : α → ℤ) (b : LinMap (NEWord α) α)
noncomputable def Mb (β : FZ (NEWord α) →ₗ[ℤ] FZ α) : FZ (NEWord α × NEWord α) →ₗ[ℤ] FZ (NEWord α) :=
  lc (fun p => Kc (β (E p.1)) (E p.2))
theorem Mb_T (β : FZ (NEWord α) →ₗ[ℤ] FZ α) (x y : FZ (NEWord α)) : Mb β (T x y) = Kc (β x) y := by
  refine bext (f := (T).compr₂ (Mb β)) (g := Kc ∘ₗ β) ?_ x y
  intro a b
  simp [bil_E, Mb, lc_E]

theorem lift_single (a : α) : lin (liftCoderiv d b) (E (NEWord.single a)) =
    S (lin b (E (NEWord.single a))) := by
  rw [lin_E, lin_E, liftCoderiv]
  apply toF_mp; intro c y; simp [S_E]
theorem lift_cons (a : α) (u : NEWord α) : lin (liftCoderiv d b) (E (NEWord.cons a u)) =
    S (lin b (E (NEWord.cons a u))) + Mb (lin b) (Dl (E (NEWord.cons a u))) +
    signZ (d a) • Kc (E a) (lin (liftCoderiv d b) (E u)) := by
  rw [lin_E, liftCoderiv, applyPrefix, toF_append, toF_append, lin_E, lin_E, Dl, lin_E]
  congr 1
  · congr 1
    · apply toF_mp; intro c y; simp [S_E]
    · apply toF_fm; rintro c ⟨p, q⟩
      rw [← bil_E Prod.mk p q, Mb_T, lin_E]
      refine (toF_mp (c • (Kc).flip (E q)) _ ?_ _).trans ?_
      · intro c' y; simp [Kc_E, smul_smul, mul_comm]
      · simp
  · refine (toF_mp (signZ (d a) • Kc (E a)) _ ?_ _).trans ?_
    · intro c' y; simp [Kc_E, smul_smul, mul_comm]
    · simp

theorem lift_Kc (a : α) : lin (liftCoderiv d b) ∘ₗ Kc (E a) =
    S ∘ₗ lin b ∘ₗ Kc (E a) + Mb (lin b) ∘ₗ Dl ∘ₗ Kc (E a) +
    signZ (d a) • Kc (E a) ∘ₗ lin (liftCoderiv d b) := by
  apply lext; intro u
  simp [Kc_E, lift_cons]

theorem Q_aux (β : FZ (NEWord α) →ₗ[ℤ] FZ α) (w : FZ (NEWord α)) :
    Dl (Mb β (Dl w)) = tm (S ∘ₗ β + Mb β ∘ₗ Dl) LinearMap.id (Dl w) := by
  let Mb1 : FZ (NEWord α × (NEWord α × NEWord α)) →ₗ[ℤ] FZ (NEWord α × NEWord α) :=
    lc (fun t => T (Mb β (E (t.1, t.2.1))) (E t.2.2))
  have m1 : ∀ p q (r : NEWord α), Mb1 (T (E p) (T (E q) (E r))) = T (Mb β (T (E p) (E q))) (E r) := by
    intro p q r; simp [bil_E, Mb1, lc_E]
  have h1 : Dl ∘ₗ Mb β = tm (S ∘ₗ β) LinearMap.id + Mb1 ∘ₗ tm LinearMap.id Dl := by
    apply lext; rintro ⟨p, q⟩
    rw [LinearMap.comp_apply, ← bil_E Prod.mk p q, Mb_T, Dl_Kc]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, tm_T, LinearMap.id_apply]
    congr 1
    refine app_eq (f := tm (Kc (β (E p))) LinearMap.id) (g := Mb1 ∘ₗ T (E p)) (lext ?_) _
    rintro ⟨r, s⟩
    rw [LinearMap.comp_apply, ← bil_E Prod.mk r s, m1, tm_T, Mb_T]; rfl
  have h2 : Mb1 ∘ₗ asc ∘ₗ tm Dl LinearMap.id = tm (Mb β ∘ₗ Dl) LinearMap.id := by
    apply lext; rintro ⟨p, q⟩
    simp only [LinearMap.comp_apply, tm_E, LinearMap.id_apply]
    refine app_eq (f := Mb1 ∘ₗ asc ∘ₗ (T).flip (E q)) (g := (T).flip (E q) ∘ₗ Mb β) (lext ?_) _
    rintro ⟨r, s⟩
    simp only [LinearMap.comp_apply, LinearMap.flip_apply]
    rw [← bil_E Prod.mk r s, asc_T, m1]
  have h3 := app_eq h1 (Dl w)
  have h4 := app_eq h2 (Dl w)
  simp only [LinearMap.comp_apply, LinearMap.add_apply] at h3 h4
  rw [h3, ← Dl_coassoc, h4, tm_addl]; rfl

theorem sg_Kc (a : α) : sg (NEWord.deg d) ∘ₗ Kc (E a) = signZ (d a) • Kc (E a) ∘ₗ sg (NEWord.deg d) := by
  apply lext; intro u
  simp [Kc_E, sg_E, NEWord.deg, sZ_add, smul_smul, mul_comm]

theorem lift_coderiv (w : FZ (NEWord α)) : Dl (lin (liftCoderiv d b) w) =
    tm (lin (liftCoderiv d b)) LinearMap.id (Dl w) +
    tm (sg (NEWord.deg d)) (lin (liftCoderiv d b)) (Dl w) := by
  refine app_eq (f := Dl ∘ₗ lin (liftCoderiv d b)) (g := tm (lin (liftCoderiv d b)) LinearMap.id ∘ₗ Dl +
    tm (sg (NEWord.deg d)) (lin (liftCoderiv d b)) ∘ₗ Dl) (lext fun u => ?_) w
  simp only [LinearMap.comp_apply, LinearMap.add_apply]
  induction u with
  | single a => rw [lift_single, ← S_E, Dl_S, Dl_S]; simp
  | cons a u ih =>
    have hs := lift_single d b a
    have hK := lift_Kc d b a
    have hsg := sg_Kc d a
    rw [lift_cons]
    generalize hD : lin (liftCoderiv d b) = D at *
    rw [map_add, map_add, Dl_S, zero_add, Q_aux, map_smul, Dl_Kc, ih, Dl_cons]
    simp only [map_add, tm_T, tm_tm, hK, hsg, tm_addl, tm_smull, LinearMap.add_apply,
      LinearMap.smul_apply, S_E, hs, sg_E, NEWord.deg, LinearMap.comp_apply, LinearMap.id_apply,
      map_smul, smul_add, LinearMap.comp_id, LinearMap.id_comp, LinearMap.comp_assoc, LinearMap.add_comp]
    have z : Mb (lin b) (Dl (E (NEWord.single a))) = 0 := by rw [← S_E, Dl_S, map_zero]
    rw [z]
    simp only [map_zero, LinearMap.zero_apply, tm_addl, LinearMap.add_apply, tm_smull, LinearMap.smul_apply]
    abel

theorem Pr_lift : Pr ∘ₗ lin (liftCoderiv d b) = lin b := by
  apply lext; intro w
  cases w with
  | single a => rw [LinearMap.comp_apply, lift_single, Pr_S]
  | cons a u =>
    have : Pr ∘ₗ Mb (lin b) = 0 := by
      apply lext; rintro ⟨p, q⟩
      simp [Mb, lc_E, Pr_K]
    have h := app_eq this (Dl (E (NEWord.cons a u)))
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h
    rw [LinearMap.comp_apply, lift_cons]
    simp [Pr_S, Pr_K, h]

theorem lin_proj (D : LinMap (NEWord α) (NEWord α)) : lin (projSingle D) = Pr ∘ₗ lin D := by
  apply lext; intro w
  rw [LinearMap.comp_apply, lin_E, lin_E, projSingle]
  generalize D w = v
  induction v with
  | nil => simp [projSingleVec, toF]
  | cons p r ih =>
    obtain ⟨c, p⟩ := p
    cases p with
    | single y => simp [projSingleVec, toF, ih, ← S_E, Pr_S]
    | cons y u => simp [projSingleVec, toF, ih, ← Kc_E, Pr_K]

theorem cod_iff [DecidableEq α] (D : LinMap (NEWord α) (NEWord α)) : IsCoderiv d D ↔
    Dl ∘ₗ lin D = tm (lin D) LinearMap.id ∘ₗ Dl + tm (sg (NEWord.deg d)) (lin D) ∘ₗ Dl := by
  unfold IsCoderiv
  rw [linEq_iff, lin_add, lin_comp, lin_comp, lin_comp, lin_tl, lin_tr]; rfl

theorem part3 [DecidableEq α] (D : LinMap (NEWord α) (NEWord α)) (h : IsCoderiv d D) :
    LinEq (liftCoderiv d (projSingle D)) D := by
  rw [linEq_iff, ← sub_eq_zero]
  rw [cod_iff] at h
  apply killer (Y := α)
  · rw [LinearMap.comp_sub, Pr_lift, lin_proj, sub_self]
  · intro w hw
    have h1 := app_eq h (E w)
    simp only [LinearMap.comp_apply, LinearMap.add_apply] at h1
    rw [LinearMap.sub_apply, map_sub, lift_coderiv, h1]
    generalize lin (liftCoderiv d (projSingle D)) = L at *
    have := Dl_supp w (tm L LinearMap.id + tm (sg (NEWord.deg d)) L - tm (lin D) LinearMap.id
      - tm (sg (NEWord.deg d)) (lin D)) (by
        intro p q hpq
        have a1 := hw p (by have := len_pos q; omega)
        have a2 := hw q (by have := len_pos p; omega)
        rw [LinearMap.sub_apply, sub_eq_zero] at a1 a2
        simp only [LinearMap.sub_apply, LinearMap.add_apply, tm_E, a1, a2]; abel)
    simp only [LinearMap.sub_apply, LinearMap.add_apply] at this
    rw [← this]; abel

theorem dec_deg (w : NEWord α) (p) (hp : p ∈ deconcat w) :
    NEWord.deg d p.2.1 + NEWord.deg d p.2.2 = NEWord.deg d w := by
  induction w generalizing p with
  | single a => simp [deconcat] at hp
  | cons a u ih =>
    simp only [deconcat, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | ⟨q, hq, rfl⟩
    · rfl
    · have := ih q hq
      simp only [NEWord.deg]; omega

theorem lift_odd (hb : IsOddMap (NEWord.deg d) d b) :
    IsOddMap (NEWord.deg d) (NEWord.deg d) (liftCoderiv d b) := by
  intro w
  induction w with
  | single a =>
    intro p hp
    simp only [liftCoderiv, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact hb _ _ hq
  | cons a u ih =>
    intro p hp
    simp only [liftCoderiv, applyPrefix, List.mem_append, List.mem_map, List.mem_flatMap] at hp
    rcases hp with (⟨q, hq, rfl⟩ | ⟨r, hr, q, hq, rfl⟩) | ⟨q, hq, rfl⟩
    · exact hb _ _ hq
    · have h1 := hb _ _ hq
      have h2 := dec_deg d _ _ hr
      simp only [NEWord.deg, sZ_add] at h1 h2 ⊢
      rw [h1, ← sZ_add, ← h2, sZ_add]; ring
    · have h1 := ih _ hq
      simp only [NEWord.deg, sZ_add] at h1 ⊢
      rw [h1]; ring

theorem sq_zero (hb : IsOddMap (NEWord.deg d) d b)
    (h : lin b ∘ₗ lin (liftCoderiv d b) = 0) :
    lin (liftCoderiv d b) ∘ₗ lin (liftCoderiv d b) = 0 := by
  have hc := lift_coderiv d b
  have ho := odd_op _ _ _ (lift_odd d b hb)
  have hP := Pr_lift d b
  generalize lin (liftCoderiv d b) = D at *
  apply killer (Y := α)
  · rw [← LinearMap.comp_assoc, hP, h]
  · intro w hw
    rw [LinearMap.comp_apply, hc, hc]
    simp only [map_add, tm_tm, LinearMap.comp_id, LinearMap.id_comp, sg_sg, ho]
    have e : tm (-(D ∘ₗ sg (NEWord.deg d))) D = - tm (D ∘ₗ sg (NEWord.deg d)) D := by
      rw [← neg_one_smul ℤ, tm_smull, neg_one_smul]
    rw [e]
    have := Dl_supp w (tm (D ∘ₗ D) LinearMap.id + tm LinearMap.id (D ∘ₗ D)) (by
        intro p q hpq
        have a1 := hw p (by have := len_pos q; omega)
        have a2 := hw q (by have := len_pos p; omega)
        simp only [LinearMap.add_apply, tm_E, a1, a2]; simp)
    simp only [LinearMap.add_apply] at this
    rw [LinearMap.neg_apply, ← this]; abel
end words

theorem partI (α : Type) [DecidableEq α] (d : α → Int) :
      (∀ b : LinMap (NEWord α) α,
        IsOddMap (NEWord.deg d) d b →
        IsOddMap (NEWord.deg d) (NEWord.deg d) (liftCoderiv d b) ∧
        IsCoderiv d (liftCoderiv d b)) ∧
      (∀ b : LinMap (NEWord α) α, LinEq (projSingle (liftCoderiv d b)) b) ∧
      (∀ D : LinMap (NEWord α) (NEWord α), IsCoderiv d D → LinEq (liftCoderiv d (projSingle D)) D) ∧
      (∀ b : LinMap (NEWord α) α,
        IsOddMap (NEWord.deg d) d b →
        (LinEq (linComp (liftCoderiv d b) (liftCoderiv d b)) linZero ↔ IsAInfStasheff d b)) := by
  refine ⟨fun b hb => ⟨lift_odd d b hb, ?_⟩, fun b => ?_, part3 d, fun b hb => ?_⟩
  · rw [cod_iff]; apply LinearMap.ext; intro x; exact lift_coderiv d b x
  · rw [linEq_iff, lin_proj, Pr_lift]
  · unfold IsAInfStasheff
    rw [linEq_iff, linEq_iff, lin_comp, lin_comp, lin_zero, lin_zero]
    constructor
    · intro h; rw [← Pr_lift d b, LinearMap.comp_assoc, h, LinearMap.comp_zero]
    · exact sq_zero d b hb

section simp
variable {X : ReducedSSet}
noncomputable def oE {n : ℕ} : Option (X.Simplex n) → FZ (SSimp X)
  | none => 0
  | some t => E ⟨n, t⟩
noncomputable def dd (i : ℕ) : FZ (SSimp X) →ₗ[ℤ] FZ (SSimp X) :=
  lc (fun s => if h : i < s.1 + 1 then oE (X.face ⟨i, h⟩ s.2) else 0)
theorem dd_oE {n : ℕ} (i : ℕ) (h : i < n + 1) (o : Option (X.Simplex n)) :
    dd i (oE o) = oE (o.bind (X.face ⟨i, h⟩)) := by
  cases o with
  | none => simp [oE]
  | some t => simp only [oE, dd, lc_E, h, dite_true, Option.bind]
theorem dd_out {n : ℕ} (i : ℕ) (h : ¬ i < n + 1) (o : Option (X.Simplex n)) :
    dd i (oE o) = 0 := by
  cases o with
  | none => simp [oE]
  | some t => simp only [oE, dd, lc_E, h, dite_false]

theorem dd_dd (i j : ℕ) (hij : i ≤ j) (x : FZ (SSimp X)) :
    dd i (dd (j + 1) x) = dd j (dd i x) := by
  suffices hh : dd (X := X) i ∘ₗ dd (j + 1) = dd j ∘ₗ dd i from app_eq hh x
  apply lext
  rintro ⟨n, s⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  cases n with
  | zero => exact (X.reduced0 s).elim
  | succ m =>
    change dd i (dd (j + 1) (oE (some s))) = dd j (dd i (oE (some s)))
    by_cases hj : j < m + 1
    · rw [show dd (j + 1) (oE (some s)) = _ from dd_oE (j + 1) (by omega) (some s),
        show dd i (oE (some s)) = _ from dd_oE i (by omega) (some s)]
      have h1 := dd_oE (X := X) (n := m) i (by omega) ((some s).bind (X.face ⟨j + 1, by omega⟩))
      have h2 := dd_oE (X := X) (n := m) j (by omega) ((some s).bind (X.face ⟨i, by omega⟩))
      refine h1.trans (Eq.trans ?_ h2.symm)
      exact congrArg oE (X.face_face ⟨i, by omega⟩ ⟨j, hj⟩ s hij)
    · rw [dd_out (j + 1) (by omega), map_zero]
      by_cases hi : i < m + 1 + 1
      · rw [dd_oE i hi]
        exact (dd_out (X := X) (n := m) j hj _).symm
      · rw [dd_out i hi, map_zero]

def G (n : ℕ) (x : FZ (SSimp X)) : Prop := ∃ o : Option (X.Simplex n), x = oE o
theorem G_E (s : SSimp X) : G s.1 (E s) := ⟨some s.2, rfl⟩
theorem G_dd {n : ℕ} {x : FZ (SSimp X)} (i : ℕ) (h : G (n + 1) x) : G n (dd i x) := by
  obtain ⟨o, rfl⟩ := h
  by_cases hi : i < n + 1 + 1
  · exact ⟨_, dd_oE i hi o⟩
  · exact ⟨none, dd_out i hi o⟩
theorem G0 {x : FZ (SSimp X)} (h : G 0 x) : x = 0 := by
  obtain ⟨o, rfl⟩ := h
  cases o with
  | none => rfl
  | some s => exact (X.reduced0 s).elim
theorem G1 {x : FZ (SSimp X)} (h : G 1 x) : x = 0 := by
  obtain ⟨o, rfl⟩ := h
  cases o with
  | none => rfl
  | some s => exact (X.reduced1 s).elim

noncomputable def L (p : ℕ) : ℕ → FZ (SSimp X) →ₗ[ℤ] FZ (SSimp X)
  | 0 => LinearMap.id
  | k + 1 => L p k ∘ₗ dd (p + k + 1)
noncomputable def B : ℕ → FZ (SSimp X) →ₗ[ℤ] FZ (SSimp X)
  | 0 => LinearMap.id
  | p + 1 => B p ∘ₗ dd 0
theorem L_s (p k : ℕ) (x : FZ (SSimp X)) : L p (k + 1) x = L p k (dd (p + k + 1) x) := rfl
theorem B_s (p : ℕ) (x : FZ (SSimp X)) : B (p + 1) x = B p (dd 0 x) := rfl
theorem G_L (p k : ℕ) (x : FZ (SSimp X)) (h : G (p + k) x) : G p (L p k x) := by
  induction k generalizing x with
  | zero => exact h
  | succ k ih => exact ih _ (G_dd _ h)
theorem G_B (p q : ℕ) (x : FZ (SSimp X)) (h : G (p + q) x) : G q (B p x) := by
  induction p generalizing x with
  | zero => rw [Nat.zero_add] at h; exact h
  | succ p ih =>
    have e : p + 1 + q = p + q + 1 := by omega
    rw [e] at h
    exact ih _ (G_dd _ h)
theorem L_left (p q : ℕ) (x : FZ (SSimp X)) : dd (p + 1) (L (p + 1) q x) = L p (q + 1) x := by
  induction q generalizing x with
  | zero => rfl
  | succ q ih =>
    rw [L_s, ih, L_s p (q + 1)]
    congr 3; omega
theorem B_left (p : ℕ) (x : FZ (SSimp X)) : dd 0 (B p x) = B (p + 1) x := by
  induction p generalizing x with
  | zero => rfl
  | succ p ih => rw [B_s, ih]; rfl
theorem L_low (p q i : ℕ) (hi : i ≤ p) (x : FZ (SSimp X)) : L p q (dd i x) = dd i (L (p + 1) q x) := by
  induction q generalizing x with
  | zero => rfl
  | succ q ih =>
    rw [L_s, ← dd_dd i (p + q + 1) (by omega), ih, L_s]
    congr 4; omega
theorem L_high (p q i : ℕ) (h1 : p + 1 ≤ i) (h2 : i ≤ p + q + 1) (x : FZ (SSimp X)) :
    L p q (dd i x) = L p (q + 1) x := by
  induction q generalizing x with
  | zero => obtain rfl : i = p + 0 + 1 := by omega
            rfl
  | succ q ih =>
    by_cases h : i = p + (q + 1) + 1
    · subst h; rfl
    · rw [L_s, ← dd_dd i (p + q + 1) (by omega), ih (by omega)]; rfl
theorem B_low (p i : ℕ) (h : i ≤ p) (x : FZ (SSimp X)) : B p (dd i x) = B (p + 1) x := by
  induction p generalizing x i with
  | zero => obtain rfl : i = 0 := by omega
            rfl
  | succ p ih =>
    cases i with
    | zero => rfl
    | succ i => rw [B_s, dd_dd 0 i (by omega), ih i (by omega)]; rfl
theorem B_high (p k : ℕ) (x : FZ (SSimp X)) : B p (dd (p + k) x) = dd k (B p x) := by
  induction p generalizing x with
  | zero => rw [Nat.zero_add]; rfl
  | succ p ih =>
    have e : p + 1 + k = p + k + 1 := by omega
    rw [B_s, e, dd_dd 0 (p + k) (by omega), ih]; rfl
theorem L_L (a b q : ℕ) (x : FZ (SSimp X)) : L a b (L (a + b) q x) = L a (b + q) x := by
  induction q generalizing x with
  | zero => rfl
  | succ q ih =>
    rw [L_s, ih, ← Nat.add_assoc, L_s]
    congr 3; omega
theorem B_L (a b q : ℕ) (x : FZ (SSimp X)) : B a (L (a + b) q x) = L b q (B a x) := by
  induction q generalizing x with
  | zero => rfl
  | succ q ih =>
    have e : a + b + q + 1 = a + (b + q + 1) := by omega
    rw [L_s, ih, e, B_high]; rfl
theorem B_B (a b : ℕ) (x : FZ (SSimp X)) : B b (B a x) = B (a + b) x := by
  induction a generalizing x with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    have e : a + 1 + b = a + b + 1 := by omega
    rw [B_s, ih, e]; rfl

theorem toF_range {α : Type} (g : ℕ → List (ℤ × α)) (n : ℕ) :
    toF ((List.range n).flatMap g) = ∑ i ∈ Finset.range n, toF (g i) := by
  induction n with
  | zero => simp [toF]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, toF_append, ih, Finset.sum_range_succ]
    simp
theorem toF_list {α β : Type} (g : β → List (ℤ × α)) (l : List β) :
    toF (l.flatMap g) = (l.map (fun i => toF (g i))).sum := by
  induction l with
  | nil => simp [toF]
  | cons a l ih => rw [List.flatMap_cons, toF_append, ih]; simp

noncomputable def bd (X : ReducedSSet) : FZ (SSimp X) →ₗ[ℤ] FZ (SSimp X) := lin (sBoundary X)
noncomputable def aw (X : ReducedSSet) : FZ (SSimp X) →ₗ[ℤ] FZ (SSimp X × SSimp X) := lin (awCoprod X)

theorem bd_G {n : ℕ} {x : FZ (SSimp X)} (h : G n x) :
    bd X x = ∑ i ∈ Finset.range (n + 1), signZ (i : ℤ) • dd i x := by
  obtain ⟨o, rfl⟩ := h
  cases o with
  | none => simp [oE]
  | some s =>
    rw [Finset.sum_range]
    change lin (sBoundary X) (E ⟨n, s⟩) = _
    rw [lin_E, sBoundary, toF_list, Fin.sum_univ_def]
    congr 1
    apply List.map_congr_left
    intro i _
    rw [dd_oE i.1 i.2]
    simp only [Option.bind, Fin.eta]
    cases X.face i s with
    | none => simp [toF, oE]
    | some t => simp [toF, oE]

theorem oE_front (n k : ℕ) (o : Option (X.Simplex (n + k))) : oE (frontFace X n k o) = L n k (oE o) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [frontFace, L_s]
    refine (ih _).trans ?_
    congr 1
    exact (dd_oE (n + k + 1) (by omega) o).symm
theorem oE_cast (m n : ℕ) (h : m = n) (o : Option (X.Simplex m)) : oE (h ▸ o : Option (X.Simplex n)) = oE o := by
  subst h; rfl
theorem oE_map (m n : ℕ) (h : m = n) (o : Option (X.Simplex m)) :
    oE (o.map (fun t => (h ▸ t : X.Simplex n))) = oE o := by
  subst h; cases o <;> rfl
theorem oE_some (m n : ℕ) (h : m = n) (t : X.Simplex m) :
    oE (some (h ▸ t : X.Simplex n)) = E (⟨m, t⟩ : SSimp X) := by
  subst h; rfl
theorem oE_back (p q : ℕ) (o : Option (X.Simplex (p + q))) : oE (backFace X p q o) = B p (oE o) := by
  induction p with
  | zero => exact oE_cast _ _ _ _
  | succ p ih =>
    rw [backFace, B_s]
    refine (ih _).trans ?_
    congr 1
    rw [dd_oE 0 (by omega)]
    cases o with
    | none => rfl
    | some s => exact oE_map _ _ _ _

theorem aw_G {n : ℕ} {x : FZ (SSimp X)} (h : G n x) :
    aw X x = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, T (L p.1 p.2 x) (B p.1 x) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun p q => T (L p q x) (B p x)) n]
  obtain ⟨o, rfl⟩ := h
  cases o with
  | none => simp [oE]
  | some s =>
    change lin (awCoprod X) (E ⟨n, s⟩) = _
    rw [lin_E, awCoprod, toF_range]
    apply Finset.sum_congr rfl
    intro p hp
    have hp' : p ≤ n := by simpa [Nat.lt_succ_iff] using hp
    have e : p + (n - p) = n := by omega
    have hG : G (p + (n - p)) (oE (some s)) := by rw [e]; exact ⟨_, rfl⟩
    dsimp only
    split_ifs with hc
    · have h1 := oE_front (X := X) p (n - p) (some (e.symm ▸ s))
      have h2 := oE_back (X := X) p (n - p) (some (e.symm ▸ s))
      rw [oE_some _ _ e.symm] at h1 h2
      change _ = T (L p (n - p) (E ⟨n, s⟩)) (B p (E ⟨n, s⟩))
      rw [← h1, ← h2]
      cases frontFace X p (n - p) (some (e.symm ▸ s)) with
      | none => simp [toF, oE]
      | some a =>
        cases backFace X p (n - p) (some (e.symm ▸ s)) with
        | none => simp [toF, oE]
        | some b => simp [toF, oE, bil_E]
    · have g1 := G_L _ _ _ hG
      have g2 := G_B _ _ _ hG
      by_cases h2 : 2 ≤ p
      · have : n - p = 0 ∨ n - p = 1 := by omega
        have : B p (oE (some s)) = 0 := by
          rcases this with h | h <;> rw [h] at g2
          · exact G0 g2
          · exact G1 g2
        rw [this]; simp [toF]
      · have : L p (n - p) (oE (some s)) = 0 := by
          have : p = 0 ∨ p = 1 := by omega
          rcases this with h | h
          · subst h; exact G0 g1
          · subst h; exact G1 g1
        rw [this]; simp [toF]

theorem sZ_succ (a : ℕ) : signZ ((a + 1 : ℕ) : ℤ) = - signZ (a : ℤ) := by
  push_cast; rw [sZ_add, sZ_one]; ring

theorem alt_zero {M : Type} [AddCommGroup M] (a : ℕ → ℕ → M) (h : ∀ i j, i ≤ j → a i (j + 1) = a j i)
    (n : ℕ) : ∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range n,
      signZ (j : ℤ) • signZ (i : ℤ) • a i j = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    simp only [Finset.sum_range_succ _ n] at ih ⊢
    simp only [Finset.sum_add_distrib] at ih ⊢
    have e : ∀ i ∈ Finset.range n, signZ ((n + 1 : ℕ) : ℤ) • signZ (i : ℤ) • a i (n + 1) =
        - (signZ (i : ℤ) • signZ (n : ℤ) • a n i) := by
      intro i hi
      rw [h i n (by simp at hi; omega), sZ_succ, neg_smul, smul_comm]
    rw [Finset.sum_congr rfl e, h n n le_rfl, sZ_succ, Finset.sum_neg_distrib, neg_smul]
    refine Eq.trans ?_ ih
    abel

theorem bd_bd : bd X ∘ₗ bd X = 0 := by
  apply lext; intro s
  obtain ⟨n, s⟩ := s
  cases n with
  | zero => exact (X.reduced0 s).elim
  | succ n =>
    have g : G (n + 1) (E (⟨n + 1, s⟩ : SSimp X)) := ⟨some s, rfl⟩
    generalize E (⟨n + 1, s⟩ : SSimp X) = x at g
    rw [LinearMap.comp_apply, bd_G g, map_sum, LinearMap.zero_apply,
      ← alt_zero (fun i j => dd i (dd j x)) (fun i j hij => dd_dd i j hij x) (n + 1)]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, bd_G (G_dd j g), Finset.smul_sum]

theorem aw_coassoc : asc ∘ₗ tm (aw X) LinearMap.id ∘ₗ aw X = tm LinearMap.id (aw X) ∘ₗ aw X := by
  apply lext; intro s
  have g := G_E s
  generalize E s = x at g
  generalize s.1 = n at g
  simp only [LinearMap.comp_apply]
  rw [aw_G g, map_sum, map_sum, map_sum]
  let f : ℕ → ℕ → ℕ → FZ (SSimp X × (SSimp X × SSimp X)) := fun a b q =>
    T (L a (b + q) x) (T (L b q (B a x)) (B (a + b) x))
  trans ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ∑ r ∈ Finset.HasAntidiagonal.antidiagonal p.1, f r.1 r.2 p.2
  · apply Finset.sum_congr rfl
    rintro ⟨p, q⟩ hpq
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
    subst hpq
    rw [tm_T, aw_G (G_L _ _ _ g), map_sum, LinearMap.sum_apply, map_sum]
    apply Finset.sum_congr rfl
    rintro ⟨a, b⟩ hab
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    subst hab
    simp only [f]
    rw [asc_T, L_L, B_L]; rfl
  · trans ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ∑ r ∈ Finset.HasAntidiagonal.antidiagonal p.2, f p.1 r.1 r.2
    · rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_nbij' (fun t => ⟨(t.2.1, t.2.2 + t.1.2), (t.2.2, t.1.2)⟩)
        (fun t => ⟨(t.1.1 + t.2.1, t.2.2), (t.1.1, t.2.1)⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨⟨p, q⟩, ⟨a, b⟩⟩ h; simp at h ⊢; omega
      · rintro ⟨⟨p, q⟩, ⟨a, b⟩⟩ h; simp at h ⊢; omega
      · rintro ⟨⟨p, q⟩, ⟨a, b⟩⟩ h; simp at h ⊢; obtain ⟨h1, h2⟩ := h; subst h2; simp
      · rintro ⟨⟨p, q⟩, ⟨a, b⟩⟩ h; simp at h ⊢; obtain ⟨h1, h2⟩ := h; subst h2; simp
      · rintro ⟨⟨p, q⟩, ⟨a, b⟩⟩ h; rfl
    · symm
      apply Finset.sum_congr rfl
      rintro ⟨a, r⟩ har
      simp only [Finset.HasAntidiagonal.mem_antidiagonal] at har
      subst har
      rw [tm_T, aw_G (G_B _ _ _ g), map_sum]
      apply Finset.sum_congr rfl
      rintro ⟨b, q⟩ hbq
      simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hbq
      subst hbq
      simp only [f]
      rw [B_B]; rfl

theorem sg_G {n : ℕ} {x : FZ (SSimp X)} (h : G n x) : sg ssimpDeg x = signZ (n : ℤ) • x := by
  obtain ⟨o, rfl⟩ := h
  cases o with
  | none => simp [oE]
  | some s => exact sg_E _ _

theorem leib : aw X ∘ₗ bd X = tm (bd X) LinearMap.id ∘ₗ aw X + tm (sg ssimpDeg) (bd X) ∘ₗ aw X := by
  apply lext; intro s
  obtain ⟨n, s⟩ := s
  cases n with
  | zero => exact (X.reduced0 s).elim
  | succ n =>
    have g : G (n + 1) (E (⟨n + 1, s⟩ : SSimp X)) := ⟨some s, rfl⟩
    generalize E (⟨n + 1, s⟩ : SSimp X) = x at g
    simp only [LinearMap.comp_apply, LinearMap.add_apply]
    rw [aw_G g, map_sum, map_sum, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
    have z1 : L 0 (n + 1) x = 0 := G0 (G_L 0 (n + 1) x (by rwa [Nat.zero_add]))
    have z2 : B (n + 1) x = 0 := G0 (G_B (n + 1) 0 x g)
    simp only [z1, z2, map_zero, LinearMap.zero_apply, zero_add, add_zero]
    rw [← Finset.sum_add_distrib, bd_G g, map_sum]
    have e : ∀ i ∈ Finset.range (n + 1 + 1), aw X (signZ (i : ℤ) • dd i x) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, signZ (i : ℤ) • T (L p.1 p.2 (dd i x)) (B p.1 (dd i x)) := by
      intro i _
      rw [map_smul, aw_G (G_dd i g), Finset.smul_sum]
    rw [Finset.sum_congr rfl e, Finset.sum_comm]
    apply Finset.sum_congr rfl
    rintro ⟨p, q⟩ hpq
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
    subst hpq
    have e1 : p + q + 1 + 1 = (p + 1) + (q + 1) := by omega
    have g1 : G (p + 1) (L (p + 1) q x) := G_L _ _ _ (by rwa [show p + 1 + q = p + q + 1 by omega])
    have g2 : G (q + 1) (B p x) := G_B _ _ _ g
    have g3 : G p (L p (q + 1) x) := G_L _ _ _ g
    rw [e1, Finset.sum_range_add]
    simp only [tm_T]
    rw [bd_G g1, bd_G g2, sg_G g3, Finset.sum_range_succ _ (p + 1), Finset.sum_range_succ' _ (q + 1),
      L_left, B_left]
    have a1 : ∑ i ∈ Finset.range (p + 1), signZ (i : ℤ) • T (L p q (dd i x)) (B p (dd i x)) =
        T (∑ i ∈ Finset.range (p + 1), signZ (i : ℤ) • dd i (L (p + 1) q x)) (B (p + 1) x) := by
      rw [map_sum, LinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro i hi
      have : i ≤ p := by simp at hi; omega
      rw [L_low _ _ _ this, B_low _ _ this, map_smul, LinearMap.smul_apply]
    have a2 : ∑ j ∈ Finset.range (q + 1), signZ ((p + 1 + j : ℕ) : ℤ) •
          T (L p q (dd (p + 1 + j) x)) (B p (dd (p + 1 + j) x)) =
        T (signZ (p : ℤ) • L p (q + 1) x) (∑ i ∈ Finset.range (q + 1), signZ ((i + 1 : ℕ) : ℤ) • dd (i + 1) (B p x)) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have : j ≤ q := by simp at hj; omega
      rw [L_high _ _ _ (by omega) (by omega), show p + 1 + j = p + (j + 1) by omega, B_high]
      simp only [map_smul, LinearMap.smul_apply, smul_smul]
      rw [Nat.cast_add, sZ_add, mul_comm]
    rw [a1, a2]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, sZ_succ]
    have s0 : signZ ((0 : ℕ) : ℤ) = 1 := rfl
    rw [s0]
    simp only [neg_smul, one_smul, LinearMap.id_apply]
    abel

theorem aw_supp {M : Type} [AddCommGroup M] (s : SSimp X) (φ : FZ (SSimp X × SSimp X) →ₗ[ℤ] M)
    (h : ∀ a b : SSimp X, a.1 + b.1 = s.1 → 2 ≤ a.1 → 2 ≤ b.1 → φ (E (a, b)) = 0) :
    φ (aw X (E s)) = 0 := by
  have g := G_E s
  rw [aw_G g, map_sum]
  apply Finset.sum_eq_zero
  rintro ⟨p, q⟩ hpq
  simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
  rw [← hpq] at g
  obtain ⟨o1, h1⟩ := G_L _ _ _ g
  obtain ⟨o2, h2⟩ := G_B _ _ _ g
  simp only [h1, h2]
  cases o1 with
  | none => simp [oE]
  | some a =>
    cases o2 with
    | none => simp [oE]
    | some b =>
      have ha : 2 ≤ p := by
        rcases p with _ | _ | p
        · exact (X.reduced0 a).elim
        · exact (X.reduced1 a).elim
        · omega
      have hb : 2 ≤ q := by
        rcases q with _ | _ | p
        · exact (X.reduced0 b).elim
        · exact (X.reduced1 b).elim
        · omega
      simp only [oE, bil_E]
      exact h ⟨p, a⟩ ⟨q, b⟩ hpq ha hb
end simp

section cobar
variable {X : ReducedSSet}
theorem nw_ind {α M : Type} [AddCommGroup M] {f g : FZ (NEWord α) →ₗ[ℤ] M}
    (h1 : ∀ a, f (S (E a)) = g (S (E a)))
    (h2 : ∀ a u, f (E u) = g (E u) → f (Kc (E a) (E u)) = g (Kc (E a) (E u))) (x : FZ (NEWord α)) :
    f x = g x := by
  refine app_eq (lext fun w => ?_) x
  induction w with
  | single a => rw [← S_E]; exact h1 a
  | cons a u ih => rw [← Kc_E]; exact h2 a u ih

noncomputable def sd (X : ReducedSSet) : FZ (SSimp X) →ₗ[ℤ] FZ (SSimp X) := sg ssimpDeg
noncomputable def sc (X : ReducedSSet) : FZ (CobarWord X) →ₗ[ℤ] FZ (CobarWord X) := sg (cobarDeg X)
noncomputable def ap {α : Type} : FZ (NEWord α) →ₗ[ℤ] FZ (NEWord α) →ₗ[ℤ] FZ (NEWord α) := bil NEWord.append
theorem ap_S {α : Type} (x : FZ α) (v : FZ (NEWord α)) : ap (S x) v = Kc x v := by
  refine bext (f := ap ∘ₗ S) (g := Kc) ?_ x v
  intro a b; simp [S_E, ap, bil_E, Kc_E, NEWord.append]
theorem ap_K {α : Type} (x : FZ α) (u v : FZ (NEWord α)) : ap (Kc x u) v = Kc x (ap u v) := by
  have h1 : ∀ (a : α) (u v : FZ (NEWord α)), ap (Kc (E a) u) v = Kc (E a) (ap u v) := by
    intro a u v
    refine bext (f := ap ∘ₗ Kc (E a)) (g := (ap).compr₂ (Kc (E a))) ?_ u v
    intro b c; simp [ap, bil_E, Kc_E, NEWord.append]
  exact app_eq (f := (ap).flip v ∘ₗ (Kc).flip u) (g := (Kc).flip (ap u v)) (lext fun a => h1 a u v) x
theorem ap_assoc {α : Type} (u v w : FZ (NEWord α)) : ap (ap u v) w = ap u (ap v w) := by
  refine nw_ind (f := (ap).flip w ∘ₗ (ap).flip v) (g := (ap).flip (ap v w)) ?_ ?_ u
  · intro a; simp [ap_S, ap_K]
  · intro a u h; simp only [LinearMap.comp_apply, LinearMap.flip_apply] at h ⊢
    rw [ap_K, ap_K, ap_K, h]
theorem sd_sd (x : FZ (SSimp X)) : sd X (sd X x) = x := app_eq (sg_sg _) x
theorem sc_sc (x : FZ (CobarWord X)) : sc X (sc X x) = x := app_eq (sg_sg _) x
theorem sc_S (x : FZ (SSimp X)) : sc X (S x) = - S (sd X x) := by
  refine app_eq (f := sc X ∘ₗ S) (g := - (S ∘ₗ sd X)) (lext fun a => ?_) x
  simp [S_E, sc, sd, sg_E, cobarDeg, NEWord.deg, sub_eq_add_neg, sZ_add, sZ_neg_one]
theorem sc_K (x : FZ (SSimp X)) (u : FZ (CobarWord X)) : sc X (Kc x u) = - Kc (sd X x) (sc X u) := by
  refine bext (f := (Kc).compr₂ (sc X)) (g := - (Kc).compl₁₂ (sd X) (sc X)) ?_ x u
  intro a b
  simp [Kc_E, sc, sd, sg_E, cobarDeg, NEWord.deg, sub_eq_add_neg, sZ_add, sZ_neg_one, smul_smul, mul_comm]
theorem sc_ap (u v : FZ (CobarWord X)) : sc X (ap u v) = ap (sc X u) (sc X v) := by
  refine nw_ind (f := sc X ∘ₗ (ap).flip v) (g := (ap).flip (sc X v) ∘ₗ sc X) ?_ ?_ u
  · intro a; simp [ap_S, sc_S, sc_K]
  · intro a u h; simp only [LinearMap.comp_apply, LinearMap.flip_apply] at h ⊢
    rw [ap_K, sc_K, sc_K, h, map_neg, LinearMap.neg_apply, ap_K]

noncomputable def qq (X : ReducedSSet) : FZ (SSimp X × SSimp X) →ₗ[ℤ] FZ (CobarWord X) :=
  lc (fun p => Kc (sd X (E p.1)) (S (E p.2)))
theorem qq_T (a b : FZ (SSimp X)) : qq X (T a b) = Kc (sd X a) (S b) := by
  refine bext (f := (T).compr₂ (qq X)) (g := (Kc).compl₁₂ (sd X) S) ?_ a b
  intro a b; simp [bil_E, qq, lc_E]
noncomputable def ga (X : ReducedSSet) : FZ (SSimp X) →ₗ[ℤ] FZ (CobarWord X) := S ∘ₗ bd X - qq X ∘ₗ aw X
theorem ga_eq (x : FZ (SSimp X)) : ga X x = S (bd X x) - qq X (aw X x) := rfl
theorem ga_E (s : SSimp X) : toF (cobarGenDiff X s) = ga X (E s) := by
  rw [cobarGenDiff, toF_append, ga_eq, sub_eq_add_neg, bd, aw, lin_E, lin_E]
  congr 1
  · apply toF_mp; intro c y; simp [S_E]
  · refine (toF_mp (- qq X) _ ?_ _).trans ?_
    · rintro c ⟨a, b⟩
      simp [qq, lc_E, sd, sg_E, S_E, Kc_E, smul_smul, mul_comm]
    · simp

noncomputable def dO (X : ReducedSSet) : FZ (CobarWord X) →ₗ[ℤ] FZ (CobarWord X) := lin (cobarDiff X)
theorem dO_S (x : FZ (SSimp X)) : dO X (S x) = ga X x := by
  refine app_eq (f := dO X ∘ₗ S) (g := ga X) (lext fun a => ?_) x
  rw [LinearMap.comp_apply, S_E, dO, lin_E, cobarDiff, ga_E]
theorem dO_K (x : FZ (SSimp X)) (v : FZ (CobarWord X)) :
    dO X (Kc x v) = ap (ga X x) v - Kc (sd X x) (dO X v) := by
  refine bext (f := (Kc).compr₂ (dO X)) (g := ap ∘ₗ ga X - (Kc).compl₁₂ (sd X) (dO X)) ?_ x v
  intro a b
  simp only [LinearMap.compr₂_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.compl₁₂_apply, Kc_E]
  rw [dO, lin_E, lin_E, cobarDiff, toF_append, sub_eq_add_neg (ap _ _), ← ga_E]
  congr 1
  · refine (toF_mp ((ap).flip (E b)) _ ?_ _).trans rfl
    intro c y; simp [ap, bil_E]
  · refine (toF_mp (- Kc (sd X (E a))) _ ?_ _).trans rfl
    intro c y
    simp [sd, sg_E, Kc_E, sub_eq_add_neg, sZ_add, sZ_neg_one, smul_smul, mul_comm]
theorem dO_ap (u v : FZ (CobarWord X)) : dO X (ap u v) = ap (dO X u) v + ap (sc X u) (dO X v) := by
  refine nw_ind (f := dO X ∘ₗ (ap).flip v) (g := (ap).flip v ∘ₗ dO X + (ap).flip (dO X v) ∘ₗ sc X) ?_ ?_ u
  · intro a
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.add_apply]
    rw [ap_S, dO_K, dO_S, sc_S, map_neg, LinearMap.neg_apply, ap_S]; abel
  · intro a u h
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.add_apply] at h ⊢
    rw [ap_K, dO_K, dO_K, h, sc_K]
    simp only [map_neg, map_sub, map_add, LinearMap.neg_apply, LinearMap.sub_apply, ap_K, ap_assoc]
    abel

theorem sd_G {n : ℕ} {x : FZ (SSimp X)} (h : G n x) : sd X x = signZ (n : ℤ) • x := sg_G h
theorem sd_bd (x : FZ (SSimp X)) : sd X (bd X x) = - bd X (sd X x) := by
  refine app_eq (f := sd X ∘ₗ bd X) (g := - (bd X ∘ₗ sd X)) (lext ?_) x
  rintro ⟨n, s⟩
  cases n with
  | zero => exact (X.reduced0 s).elim
  | succ n =>
    have g : G (n + 1) (E (⟨n + 1, s⟩ : SSimp X)) := ⟨some s, rfl⟩
    generalize E (⟨n + 1, s⟩ : SSimp X) = x at g
    rw [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.comp_apply, sd_G g, map_smul, bd_G g,
      map_sum, sZ_succ, neg_smul, neg_neg, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, sd_G (G_dd i g), smul_comm]
theorem aw_sd (x : FZ (SSimp X)) : aw X (sd X x) = tm (sd X) (sd X) (aw X x) := by
  refine app_eq (f := aw X ∘ₗ sd X) (g := tm (sd X) (sd X) ∘ₗ aw X) (lext fun s => ?_) x
  have h := aw_supp s (signZ (s.1 : ℤ) • LinearMap.id - tm (sd X) (sd X)) (by
    intro a b hab _ _
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, tm_E]
    rw [sd_G (G_E a), sd_G (G_E b), ← hab, Nat.cast_add, sZ_add]
    simp [bil_E, smul_smul, mul_comm])
  rw [LinearMap.sub_apply, sub_eq_zero] at h
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← h, sd_G (G_E s), map_smul]; rfl
theorem text {α β M : Type} [AddCommGroup M] {f g : FZ (α × β) →ₗ[ℤ] M}
    (h : ∀ a b, f (T (E a) (E b)) = g (T (E a) (E b))) (x : FZ (α × β)) : f x = g x := by
  refine app_eq (lext ?_) x
  rintro ⟨a, b⟩; rw [← bil_E Prod.mk a b]; exact h a b
theorem sc_qq (z : FZ (SSimp X × SSimp X)) : sc X (qq X z) = qq X (tm (sd X) (sd X) z) := by
  refine text (f := sc X ∘ₗ qq X) (g := qq X ∘ₗ tm (sd X) (sd X)) ?_ z
  intro a b
  simp only [LinearMap.comp_apply, qq_T, tm_T, sc_K, sc_S, map_neg, neg_neg]
theorem sc_ga (x : FZ (SSimp X)) : sc X (ga X x) = ga X (sd X x) := by
  rw [ga_eq, ga_eq, map_sub, sc_S, sc_qq, aw_sd, sd_bd, map_neg, neg_neg]
theorem sc_dO (u : FZ (CobarWord X)) : sc X (dO X u) = - dO X (sc X u) := by
  refine nw_ind (f := sc X ∘ₗ dO X) (g := - (dO X ∘ₗ sc X)) ?_ ?_ u
  · intro a
    simp only [LinearMap.comp_apply, LinearMap.neg_apply]
    rw [dO_S, sc_S, sc_ga, map_neg, dO_S, neg_neg]
  · intro a u h
    simp only [LinearMap.comp_apply, LinearMap.neg_apply] at h ⊢
    rw [dO_K, map_sub, sc_ap, sc_ga, sc_K, sc_K, h, map_neg, map_neg (dO X), dO_K]; abel

theorem dO_ga (x : FZ (SSimp X)) : dO X (ga X x) = 0 := by
  let cub : FZ (SSimp X × (SSimp X × SSimp X)) →ₗ[ℤ] FZ (CobarWord X) :=
    lc (fun t => Kc (E t.1) (qq X (E t.2)))
  have c1 : ∀ a z, cub (T a z) = Kc a (qq X z) := by
    intro a z
    refine bext (f := (T).compr₂ cub) (g := (Kc).compl₁₂ LinearMap.id (qq X)) ?_ a z
    intro a b; simp [bil_E, cub, lc_E]
  have hl := app_eq (leib (X := X)) x
  have hc := app_eq (aw_coassoc (X := X)) x
  have hb := app_eq (bd_bd (X := X)) x
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.zero_apply] at hl hc hb
  have key : ∀ z, dO X (qq X z) = - qq X (tm (bd X) LinearMap.id z) - qq X (tm (sg ssimpDeg) (bd X) z)
      - cub (asc (tm (aw X) LinearMap.id z)) + cub (tm LinearMap.id (aw X) z) := by
    intro z
    refine text (f := dO X ∘ₗ qq X) (g := - (qq X ∘ₗ tm (bd X) LinearMap.id) - qq X ∘ₗ tm (sg ssimpDeg) (bd X)
      - cub ∘ₗ asc ∘ₗ tm (aw X) LinearMap.id + cub ∘ₗ tm LinearMap.id (aw X)) ?_ z
    intro a b
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      tm_T, LinearMap.id_apply]
    have e : ∀ z : FZ (SSimp X × SSimp X), ap (qq X (tm (sd X) (sd X) z)) (S (E b)) = cub (asc (T z (E b))) := by
      intro z
      refine text (f := (ap).flip (S (E b)) ∘ₗ qq X ∘ₗ tm (sd X) (sd X)) (g := cub ∘ₗ asc ∘ₗ (T).flip (E b)) ?_ z
      intro p q
      simp only [LinearMap.comp_apply, LinearMap.flip_apply, tm_T, asc_T, c1, qq_T, sd_sd, ap_K, ap_S]
    rw [← e, ← aw_sd, c1, qq_T, qq_T, qq_T, dO_K, dO_S, sd_sd, ga_eq, ga_eq]
    change _ = - Kc (sd X (bd X (E a))) (S (E b)) - Kc (sd X (sd X (E a))) (S (bd X (E b))) - _ + _
    rw [sd_sd, sd_bd]
    simp only [map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply, ap_S]
    abel
  rw [ga_eq, map_sub, dO_S, ga_eq, hb, key, hl, hc, map_zero, map_add]
  abel
theorem dO_dO (u : FZ (CobarWord X)) : dO X (dO X u) = 0 := by
  refine nw_ind (f := dO X ∘ₗ dO X) (g := 0) ?_ ?_ u
  · intro a; simp [dO_S, dO_ga]
  · intro a u h
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h ⊢
    rw [dO_K, map_sub, dO_ap, dO_K, dO_ga, sc_ga, h]
    simp

abbrev BW (X : ReducedSSet) := NEWord (CobarWord X)
def op1 {α : Type} (u : NEWord α) : NEWord (NEWord α) → NEWord (NEWord α)
  | NEWord.single v => NEWord.single (u.append v)
  | NEWord.cons v w => NEWord.cons (u.append v) w
noncomputable def M1 {α : Type} : FZ (NEWord α) →ₗ[ℤ] FZ (NEWord (NEWord α)) →ₗ[ℤ] FZ (NEWord (NEWord α)) := bil op1
theorem M1_S {α : Type} (u v : FZ (NEWord α)) : M1 u (S v) = S (ap u v) := by
  refine bext (f := (M1).compl₂ S) (g := (ap).compr₂ S) ?_ u v
  intro a b; simp [M1, S_E, bil_E, ap, op1]
theorem M1_K {α : Type} (u v : FZ (NEWord α)) (w : FZ (NEWord (NEWord α))) :
    M1 u (Kc v w) = Kc (ap u v) w := by
  have h1 : ∀ a b (w : FZ (NEWord (NEWord α))), M1 (E a) (Kc (E b) w) = Kc (ap (E a) (E b)) w := by
    intro a b w
    refine app_eq (f := M1 (E a) ∘ₗ Kc (E b)) (g := Kc (ap (E a) (E b))) (lext fun c => ?_) w
    simp [M1, Kc_E, bil_E, ap, op1]
  refine bext (f := (M1).compl₂ ((Kc).flip w)) (g := (ap).compr₂ ((Kc).flip w)) ?_ u v
  intro a b; exact h1 a b w
theorem M1_M1 {α : Type} (u v : FZ (NEWord α)) (w : FZ (NEWord (NEWord α))) :
    M1 u (M1 v w) = M1 (ap u v) w := by
  refine nw_ind (f := M1 u ∘ₗ M1 v) (g := M1 (ap u v)) ?_ ?_ w
  · intro a; simp only [LinearMap.comp_apply, M1_S, ap_assoc]
  · intro a w _; simp only [LinearMap.comp_apply, M1_K, ap_assoc]

noncomputable def be (X : ReducedSSet) : FZ (BW X) →ₗ[ℤ] FZ (CobarWord X) := lin (cobarAInfOps X)
noncomputable def DD (X : ReducedSSet) : FZ (BW X) →ₗ[ℤ] FZ (BW X) := lin (barCobarDiff X)
theorem be_S (u : FZ (CobarWord X)) : be X (S u) = dO X u := by
  refine app_eq (f := be X ∘ₗ S) (g := dO X) (lext fun a => ?_) u
  rw [LinearMap.comp_apply, S_E, be, lin_E, dO, lin_E, cobarAInfOps]
theorem be_K (u : FZ (CobarWord X)) (w : FZ (BW X)) : be X (Kc u w) = - ap (sc X u) (Pr w) := by
  refine bext (f := (Kc).compr₂ (be X)) (g := - (ap).compl₁₂ (sc X) Pr) ?_ u w
  intro a b
  simp only [LinearMap.compr₂_apply, LinearMap.neg_apply, LinearMap.compl₁₂_apply]
  cases b with
  | single v =>
    rw [← S_E, Pr_S, S_E, Kc_E, be, lin_E]
    simp [cobarAInfOps, toF, barLetterDeg, sZ_add, sZ_one, sc, sg_E, ap, bil_E]
  | cons v w =>
    rw [← Kc_E, Pr_K, Kc_E, Kc_E, be, lin_E]
    simp [cobarAInfOps, toF]
theorem sB_eq (a : CobarWord X) : signZ (barLetterDeg X a) • E a = - sc X (E a) := by
  simp [barLetterDeg, sZ_add, sZ_one, sc, sg_E]
theorem DD_S (u : FZ (CobarWord X)) : DD X (S u) = S (dO X u) := by
  refine app_eq (f := DD X ∘ₗ S) (g := S ∘ₗ dO X) (lext fun a => ?_) u
  rw [LinearMap.comp_apply, LinearMap.comp_apply, S_E, DD, barCobarDiff, lift_single, ← S_E, ← be_S]; rfl
theorem DD_K (u : FZ (CobarWord X)) (w : FZ (BW X)) :
    DD X (Kc u w) = Kc (dO X u) w - M1 (sc X u) w - Kc (sc X u) (DD X w) := by
  refine bext (f := (Kc).compr₂ (DD X)) (g := Kc ∘ₗ dO X - M1 ∘ₗ sc X - (Kc).compl₁₂ (sc X) (DD X)) ?_ u w
  intro a b
  simp only [LinearMap.compr₂_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.compl₁₂_apply]
  have h := lift_cons (barLetterDeg X) (cobarAInfOps X) a b
  rw [← LinearMap.smul_apply, ← map_smul, sB_eq, ← Kc_E, Dl_Kc, map_add, Mb_T] at h
  change DD X _ = S (be X _) + (Kc (be X _) _ + Mb (be X) _) + Kc _ (DD X _) at h
  rw [h, be_S, be_K]
  cases b with
  | single v =>
    rw [← S_E, Dl_S, Pr_S, M1_S]
    simp only [map_zero, map_neg, LinearMap.neg_apply]; abel
  | cons v w =>
    have z : Mb (be X) ∘ₗ tm (Kc (E a)) LinearMap.id ∘ₗ tm (Kc (E v)) LinearMap.id = 0 := by
      apply lext; rintro ⟨p, q⟩
      simp only [LinearMap.comp_apply, tm_E, tm_T, Mb_T, be_K, Pr_K]; simp
    have z' := app_eq z (Dl (E w))
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at z'
    rw [← Kc_E, Pr_K, Dl_Kc, map_add, map_add, z', tm_T, Mb_T, be_K, Pr_S, M1_K]
    simp only [map_zero, map_neg, LinearMap.neg_apply, LinearMap.id_apply]; abel
theorem DD_M (u : FZ (CobarWord X)) (w : FZ (BW X)) :
    DD X (M1 u w) = M1 (dO X u) w + M1 (sc X u) (DD X w) := by
  refine nw_ind (f := DD X ∘ₗ M1 u) (g := M1 (dO X u) + M1 (sc X u) ∘ₗ DD X) ?_ ?_ w
  · intro a
    simp only [LinearMap.comp_apply, LinearMap.add_apply, M1_S, DD_S, dO_ap, map_add]
  · intro a w _
    simp only [LinearMap.comp_apply, LinearMap.add_apply, M1_K, DD_K, dO_ap, map_add, map_sub, sc_ap, M1_M1]
    abel
theorem DD_DD (w : FZ (BW X)) : DD X (DD X w) = 0 := by
  refine nw_ind (f := DD X ∘ₗ DD X) (g := 0) ?_ ?_ w
  · intro a; simp [DD_S, dO_dO]
  · intro a w h
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h ⊢
    simp only [DD_K, map_sub, DD_M, h, sc_sc, sc_dO, dO_dO, map_neg, map_zero, LinearMap.neg_apply,
      LinearMap.zero_apply]
    abel
theorem Pr_DD (w : FZ (BW X)) : Pr (DD X w) = be X w := by
  rw [DD, be, barCobarDiff, ← Pr_lift (barLetterDeg X) (cobarAInfOps X), LinearMap.comp_apply]

noncomputable def eta (X : ReducedSSet) : FZ (SSimp X) →ₗ[ℤ] FZ (BW X) := lin (barCobarUnit X)
noncomputable def C2 (X : ReducedSSet) (g : FZ (SSimp X) →ₗ[ℤ] FZ (BW X)) :
    FZ (SSimp X × SSimp X) →ₗ[ℤ] FZ (BW X) := lc (fun p => Kc (S (E p.1)) (g (E p.2)))
theorem C2_T (g : FZ (SSimp X) →ₗ[ℤ] FZ (BW X)) (a b : FZ (SSimp X)) :
    C2 X g (T a b) = Kc (S a) (g b) := by
  refine bext (f := (T).compr₂ (C2 X g)) (g := (Kc).compl₁₂ S g) ?_ a b
  intro a b; simp [bil_E, C2, lc_E]
noncomputable def au (X : ReducedSSet) (k : ℕ) : FZ (SSimp X) →ₗ[ℤ] FZ (BW X) := lin (barCobarUnitAux X k)
theorem au_succ (k : ℕ) (s : SSimp X) :
    au X (k + 1) (E s) = S (S (E s)) + C2 X (au X k) (aw X (E s)) := by
  rw [au, lin_E, barCobarUnitAux, toF, one_smul, S_E, S_E]
  congr 1
  rw [aw, lin_E]
  apply toF_fm
  rintro c ⟨a, b⟩
  rw [← bil_E Prod.mk a b, C2_T, au, lin_E]
  refine (toF_mp (c • Kc (S (E a))) _ ?_ _).trans rfl
  intro c' y
  simp [S_E, Kc_E, smul_smul, mul_comm]
theorem au_eq (k m : ℕ) (s : SSimp X) (h1 : s.1 ≤ k) (h2 : s.1 ≤ m) :
    au X k (E s) = au X m (E s) := by
  induction k generalizing m s with
  | zero =>
    obtain ⟨n, s⟩ := s
    obtain rfl : n = 0 := by simpa using h1
    exact (X.reduced0 s).elim
  | succ k ih =>
    cases m with
    | zero =>
      obtain ⟨n, s⟩ := s
      obtain rfl : n = 0 := by simpa using h2
      exact (X.reduced0 s).elim
    | succ m =>
      rw [au_succ, au_succ]
      congr 1
      rw [← sub_eq_zero, ← LinearMap.sub_apply]
      apply aw_supp
      intro a b hab ha hb
      rw [← bil_E Prod.mk a b, LinearMap.sub_apply, C2_T, C2_T, ih m b (by omega) (by omega), sub_self]
theorem eta_au (s : SSimp X) : eta X (E s) = au X s.1 (E s) := by
  rw [eta, au, lin_E, lin_E]; rfl
theorem eta_rec (s : SSimp X) : eta X (E s) = S (S (E s)) + C2 X (eta X) (aw X (E s)) := by
  rw [eta_au, au_eq s.1 (s.1 + 1) s (by omega) (by omega), au_succ]
  congr 1
  rw [← sub_eq_zero, ← LinearMap.sub_apply]
  apply aw_supp
  intro a b hab ha hb
  rw [← bil_E Prod.mk a b, LinearMap.sub_apply, C2_T, C2_T, eta_au, au_eq s.1 b.1 b (by omega) (by omega), sub_self]
theorem etaRec (x : FZ (SSimp X)) : eta X x = S (S x) + C2 X (eta X) (aw X x) :=
  app_eq (f := eta X) (g := S ∘ₗ S + C2 X (eta X) ∘ₗ aw X) (lext fun s => eta_rec s) x

theorem dim_ind {P : SSimp X → Prop} (h : ∀ s, (∀ t : SSimp X, t.1 < s.1 → P t) → P s) (s : SSimp X) : P s := by
  have : ∀ n, ∀ s : SSimp X, s.1 = n → P s := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih => intro s hs; exact h s (fun t ht => ih _ (hs ▸ ht) t rfl)
  exact this _ s rfl

theorem eta_coalg (x : FZ (SSimp X)) : Dl (eta X x) = tm (eta X) (eta X) (aw X x) := by
  refine app_eq (f := Dl ∘ₗ eta X) (g := tm (eta X) (eta X) ∘ₗ aw X) (lext ?_) x
  refine dim_ind ?_
  intro s ih
  simp only [LinearMap.comp_apply] at ih ⊢
  let J : FZ (SSimp X × (SSimp X × SSimp X)) →ₗ[ℤ] FZ (BW X × BW X) :=
    lc (fun t => T (Kc (S (E t.1)) (eta X (E t.2.1))) (eta X (E t.2.2)))
  have hJ : ∀ a z, J (T (E a) z) = tm (Kc (S (E a))) LinearMap.id (tm (eta X) (eta X) z) := by
    intro a z
    refine text (f := J ∘ₗ T (E a)) (g := tm (Kc (S (E a))) LinearMap.id ∘ₗ tm (eta X) (eta X)) ?_ z
    intro b c; simp only [LinearMap.comp_apply, tm_T, LinearMap.id_apply]
    simp [bil_E, J, lc_E]
  have hJ2 : ∀ (z : FZ (SSimp X × SSimp X)) c, J (asc (T z (E c))) = T (C2 X (eta X) z) (eta X (E c)) := by
    intro z c
    refine text (f := J ∘ₗ asc ∘ₗ (T).flip (E c)) (g := (T).flip (eta X (E c)) ∘ₗ C2 X (eta X)) ?_ z
    intro a b
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, asc_T, C2_T]
    simp [bil_E, J, lc_E]
  have hc := app_eq (aw_coassoc (X := X)) (E s)
  simp only [LinearMap.comp_apply] at hc
  have h1 : Dl (C2 X (eta X) (aw X (E s))) =
      tm (S ∘ₗ S) (eta X) (aw X (E s)) + J (tm LinearMap.id (aw X) (aw X (E s))) := by
    have := aw_supp s (Dl ∘ₗ C2 X (eta X) - tm (S ∘ₗ S) (eta X) - J ∘ₗ tm LinearMap.id (aw X)) (by
      intro a b hab ha hb
      rw [← bil_E Prod.mk a b]
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, C2_T, tm_T, LinearMap.id_apply, hJ]
      rw [Dl_Kc, ih b (by omega)]; abel)
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at this
    rw [← sub_eq_zero, ← this]; abel
  have h2 : tm (eta X) (eta X) (aw X (E s)) = tm (S ∘ₗ S) (eta X) (aw X (E s)) +
      J (asc (tm (aw X) LinearMap.id (aw X (E s)))) := by
    refine text (f := tm (eta X) (eta X)) (g := tm (S ∘ₗ S) (eta X) + J ∘ₗ asc ∘ₗ tm (aw X) LinearMap.id) ?_ _
    intro a b
    simp only [LinearMap.add_apply, LinearMap.comp_apply, tm_T, LinearMap.id_apply, hJ2]
    rw [etaRec (E a), map_add, LinearMap.add_apply]
  rw [etaRec, map_add, Dl_S, zero_add, h1, h2, hc]

noncomputable def sW (X : ReducedSSet) : FZ (BW X) →ₗ[ℤ] FZ (BW X) := sg (NEWord.deg (barLetterDeg X))
theorem sW_S (u : FZ (CobarWord X)) : sW X (S u) = - S (sc X u) := by
  refine app_eq (f := sW X ∘ₗ S) (g := - (S ∘ₗ sc X)) (lext fun a => ?_) u
  simp [S_E, sW, sg_E, NEWord.deg, barLetterDeg, sZ_add, sZ_one, sc]
theorem sW_K (u : FZ (CobarWord X)) (w : FZ (BW X)) : sW X (Kc u w) = - Kc (sc X u) (sW X w) := by
  refine bext (f := (Kc).compr₂ (sW X)) (g := - (Kc).compl₁₂ (sc X) (sW X)) ?_ u w
  intro a b
  simp [Kc_E, sW, sg_E, NEWord.deg, barLetterDeg, sZ_add, sZ_one, sc, smul_smul, mul_comm]
theorem sW_eta (x : FZ (SSimp X)) : sW X (eta X x) = eta X (sd X x) := by
  refine app_eq (f := sW X ∘ₗ eta X) (g := eta X ∘ₗ sd X) (lext ?_) x
  refine dim_ind ?_
  intro s ih
  simp only [LinearMap.comp_apply] at ih ⊢
  rw [etaRec (E s), etaRec, map_add, sW_S, sc_S, map_neg, neg_neg, aw_sd]
  congr 1
  have := aw_supp s (sW X ∘ₗ C2 X (eta X) - C2 X (eta X) ∘ₗ tm (sd X) (sd X)) (by
    intro a b hab ha hb
    rw [← bil_E Prod.mk a b]
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, C2_T, tm_T]
    rw [sW_K, sc_S, ih b (by omega)]; simp)
  exact sub_eq_zero.mp this

theorem Pr_eta (x : FZ (SSimp X)) : Pr (eta X x) = S x := by
  rw [etaRec, map_add, Pr_S]
  have : Pr ∘ₗ C2 X (eta X) = 0 := by
    apply lext; rintro ⟨a, b⟩; rw [← bil_E Prod.mk a b, LinearMap.comp_apply, C2_T, Pr_K]; rfl
  have := app_eq this (aw X x)
  rw [LinearMap.comp_apply] at this
  rw [this]; simp
theorem be_eta (x : FZ (SSimp X)) : be X (eta X x) = S (bd X x) := by
  have : be X ∘ₗ C2 X (eta X) = qq X := by
    apply lext; rintro ⟨a, b⟩
    rw [← bil_E Prod.mk a b, LinearMap.comp_apply, C2_T, be_K, Pr_eta, sc_S, qq_T, map_neg,
      LinearMap.neg_apply, neg_neg, ap_S]
  have := app_eq this (aw X x)
  rw [LinearMap.comp_apply] at this
  rw [etaRec, map_add, be_S, dO_S, this, ga_eq]; abel

theorem DD_coder (w : FZ (BW X)) : Dl (DD X w) = tm (DD X) LinearMap.id (Dl w) + tm (sW X) (DD X) (Dl w) :=
  lift_coderiv _ _ w
theorem eta_chain (x : FZ (SSimp X)) : DD X (eta X x) = eta X (bd X x) := by
  refine app_eq (f := DD X ∘ₗ eta X) (g := eta X ∘ₗ bd X) (lext ?_) x
  refine dim_ind ?_
  intro s ih
  simp only [LinearMap.comp_apply] at ih ⊢
  rw [← sub_eq_zero]
  apply ker_zero
  · have hl := app_eq (leib (X := X)) (E s)
    simp only [LinearMap.comp_apply, LinearMap.add_apply] at hl
    rw [map_sub, DD_coder, eta_coalg, eta_coalg, hl]
    have := aw_supp s ((tm (DD X) LinearMap.id + tm (sW X) (DD X)) ∘ₗ tm (eta X) (eta X) -
      tm (eta X) (eta X) ∘ₗ (tm (bd X) LinearMap.id + tm (sd X) (bd X))) (by
        intro a b hab ha hb
        rw [← bil_E Prod.mk a b]
        simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, tm_T, map_add,
          LinearMap.id_apply]
        rw [ih a (by omega), ih b (by omega), sW_eta]; abel)
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply] at this
    exact this
  · rw [map_sub, Pr_DD, be_eta, Pr_eta, sub_self]

noncomputable def ep (X : ReducedSSet) : FZ (BW X) →ₗ[ℤ] FZ (SSimp X) := lin (barCobarRetract X)
theorem ep_SS (x : FZ (SSimp X)) : ep X (S (S x)) = x := by
  refine app_eq (f := ep X ∘ₗ S ∘ₗ S) (g := LinearMap.id) (lext fun a => ?_) x
  simp [S_E, ep, lin_E, barCobarRetract, toF]
theorem ep_K (u : FZ (CobarWord X)) (w : FZ (BW X)) : ep X (Kc u w) = 0 := by
  refine bext (f := (Kc).compr₂ (ep X)) (g := 0) ?_ u w
  intro a b; simp [Kc_E, ep, lin_E, barCobarRetract, toF]
theorem ep_M (u : FZ (CobarWord X)) (w : FZ (BW X)) : ep X (M1 u w) = 0 := by
  refine bext (f := (M1).compr₂ (ep X)) (g := 0) ?_ u w
  intro a b
  cases b <;> cases a <;> simp [M1, bil_E, op1, ep, lin_E, barCobarRetract, toF, NEWord.append]
theorem ep_eta (x : FZ (SSimp X)) : ep X (eta X x) = x := by
  rw [etaRec, map_add, ep_SS]
  have : ep X ∘ₗ C2 X (eta X) = 0 := by
    apply lext; rintro ⟨a, b⟩; rw [← bil_E Prod.mk a b, LinearMap.comp_apply, C2_T, ep_K]; rfl
  have := app_eq this (aw X x)
  rw [LinearMap.comp_apply] at this
  rw [this]; simp

theorem bw_ind {M : Type} [AddCommGroup M] {f g : FZ (BW X) →ₗ[ℤ] M}
    (h1 : ∀ a, f (S (S (E a))) = g (S (S (E a))))
    (h2 : ∀ a r, f (Kc (S (E a)) (E r)) = g (Kc (S (E a)) (E r)))
    (h3 : ∀ a r, f (M1 (S (E a)) (E r)) = g (M1 (S (E a)) (E r))) (x : FZ (BW X)) : f x = g x := by
  refine app_eq (lext fun w => ?_) x
  cases w with
  | single u =>
    cases u with
    | single a => have := h1 a; simpa only [S_E] using this
    | cons a u => have := h3 a (NEWord.single u); simpa only [S_E, M1, bil_E, op1, NEWord.append] using this
  | cons u r =>
    cases u with
    | single a => have := h2 a r; simpa only [S_E, Kc_E] using this
    | cons a u => have := h3 a (NEWord.cons u r); simpa only [S_E, M1, bil_E, op1, NEWord.append] using this

theorem ep_S_K (x : FZ (SSimp X)) (v : FZ (CobarWord X)) : ep X (S (Kc x v)) = 0 := by
  rw [← ap_S, ← M1_S, ep_M]
theorem ep_S_qq (z : FZ (SSimp X × SSimp X)) : ep X (S (qq X z)) = 0 := by
  refine text (f := ep X ∘ₗ S ∘ₗ qq X) (g := 0) ?_ z
  intro a b; simp only [LinearMap.comp_apply, qq_T, ep_S_K]; rfl
theorem ep_DD (w : FZ (BW X)) : ep X (DD X w) = bd X (ep X w) := by
  refine bw_ind (f := ep X ∘ₗ DD X) (g := bd X ∘ₗ ep X) ?_ ?_ ?_ w
  · intro a; simp [DD_S, dO_S, ga_eq, ep_SS, ep_S_qq]
  · intro a r; simp [DD_K, ep_K, ep_M]
  · intro a r; simp [DD_M, ep_M]

noncomputable def hop :NEWord (CobarWord X) → FZ (BW X)
  | NEWord.single (NEWord.single _) => 0
  | NEWord.single (NEWord.cons a u) => Kc (S (sd X (E a))) (S (E u))
  | NEWord.cons (NEWord.single _) _ => 0
  | NEWord.cons (NEWord.cons a u) r => Kc (S (sd X (E a))) (Kc (E u) (E r))
noncomputable def hh (X : ReducedSSet) : FZ (BW X) →ₗ[ℤ] FZ (BW X) := lc hop
theorem hh_SS (x : FZ (SSimp X)) : hh X (S (S x)) = 0 := by
  refine app_eq (f := hh X ∘ₗ S ∘ₗ S) (g := 0) (lext fun a => ?_) x
  simp [S_E, hh, lc_E, hop]
theorem hh_K (x : FZ (SSimp X)) (w : FZ (BW X)) : hh X (Kc (S x) w) = 0 := by
  refine bext (f := (Kc ∘ₗ S).compr₂ (hh X)) (g := 0) ?_ x w
  intro a b; simp [S_E, Kc_E, hh, lc_E, hop]
theorem hh_M (x : FZ (SSimp X)) (w : FZ (BW X)) : hh X (M1 (S x) w) = Kc (S (sd X x)) w := by
  refine bext (f := (M1 ∘ₗ S).compr₂ (hh X)) (g := Kc ∘ₗ S ∘ₗ sd X) ?_ x w
  intro a b
  simp only [LinearMap.compr₂_apply, LinearMap.comp_apply]
  rw [S_E, M1, bil_E, hh, lc_E]
  cases b with
  | single v => rw [op1, NEWord.append, hop, S_E]
  | cons v r => rw [op1, NEWord.append, hop, Kc_E]
theorem ep_hh (w : FZ (BW X)) : ep X (hh X w) = 0 := by
  refine bw_ind (f := ep X ∘ₗ hh X) (g := 0) ?_ ?_ ?_ w
  · intro a; simp [hh_SS]
  · intro a r; simp [hh_K]
  · intro a r; simp [hh_M, ep_K]

def fst' : CobarWord X → ℕ
  | NEWord.single a => a.1
  | NEWord.cons a _ => a.1
def fd : BW X → ℕ
  | NEWord.single u => fst' u
  | NEWord.cons u _ => fst' u
noncomputable def Low (X : ReducedSSet) (k : ℕ) : Submodule ℤ (FZ (BW X)) :=
  Submodule.span ℤ {x | ∃ w : BW X, fd w < k ∧ x = E w}
theorem Low_K (a : SSimp X) (k : ℕ) (h : a.1 < k) (w : FZ (BW X)) : Kc (S (E a)) w ∈ Low X k := by
  induction w using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add f g hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg
  | single r c =>
    rw [single_E, map_smul, S_E, Kc_E]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨NEWord.cons (NEWord.single a) r, h, rfl⟩)
theorem Low_M (a : SSimp X) (k : ℕ) (h : a.1 < k) (w : FZ (BW X)) : M1 (S (E a)) w ∈ Low X k := by
  induction w using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add f g hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg
  | single r c =>
    rw [single_E, map_smul, S_E, M1, bil_E]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩)
    cases r <;> exact h
theorem Low_aw (s : SSimp X) (φ : FZ (SSimp X × SSimp X) →ₗ[ℤ] FZ (BW X))
    (h : ∀ a b : SSimp X, a.1 < s.1 → φ (T (E a) (E b)) ∈ Low X s.1) : φ (aw X (E s)) ∈ Low X s.1 := by
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, ← LinearMap.comp_apply]
  apply aw_supp
  intro a b hab ha hb
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← bil_E Prod.mk a b]
  exact h a b (by omega)

noncomputable def NN (X : ReducedSSet) : Module.End ℤ (FZ (BW X)) :=
  LinearMap.id - (DD X ∘ₗ hh X + hh X ∘ₗ DD X + eta X ∘ₗ ep X)
theorem NN_eq (w : FZ (BW X)) : NN X w = w - (DD X (hh X w) + hh X (DD X w) + eta X (ep X w)) := rfl
theorem sd_E (a : SSimp X) : sd X (E a) = signZ (ssimpDeg a) • E a := sg_E _ _

theorem NN_low (w : BW X) : NN X (E w) ∈ Low X (fd w) := by
  have c1 : ∀ a : SSimp X, NN X (S (S (E a))) ∈ Low X a.1 := by
    intro a
    have e : NN X (S (S (E a))) = (hh X ∘ₗ S ∘ₗ qq X - C2 X (eta X)) (aw X (E a)) := by
      rw [NN_eq, hh_SS, DD_S, dO_S, ga_eq, ep_SS, etaRec]
      simp only [map_sub, map_zero, hh_SS, LinearMap.sub_apply, LinearMap.comp_apply]; abel
    rw [e]
    apply Low_aw
    intro p q hp
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, qq_T, C2_T]
    rw [← ap_S, ← M1_S, hh_M, sd_sd]
    exact Submodule.sub_mem _ (Low_K _ _ hp _) (Low_K _ _ hp _)
  have c2 : ∀ (a : SSimp X) r, NN X (Kc (S (E a)) r) ∈ Low X a.1 := by
    intro a r
    have e : NN X (Kc (S (E a)) r) = (hh X ∘ₗ (Kc).flip r ∘ₗ qq X) (aw X (E a)) := by
      rw [NN_eq, hh_K, DD_K, dO_S, ga_eq, ep_K, sc_S]
      simp only [map_sub, map_neg, map_zero, hh_K, hh_M, sd_sd, LinearMap.sub_apply, LinearMap.neg_apply,
        LinearMap.comp_apply, LinearMap.flip_apply]; abel
    rw [e]
    apply Low_aw
    intro p q hp
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, qq_T]
    rw [← ap_S (sd X (E p)), ← M1_K, hh_M, sd_sd]
    exact Low_K _ _ hp _
  have c3 : ∀ (a : SSimp X) r, NN X (M1 (S (E a)) r) ∈ Low X a.1 := by
    intro a r
    have e : NN X (M1 (S (E a)) r) = (signZ (ssimpDeg a) • ((Kc).flip r ∘ₗ qq X) +
        hh X ∘ₗ (M1).flip r ∘ₗ qq X) (aw X (E a)) := by
      have e1 : signZ (ssimpDeg a) • Kc (qq X (aw X (E a))) r = Kc (qq X (aw X (sd X (E a)))) r := by
        rw [sd_E]; simp
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.flip_apply, e1]
      rw [NN_eq, hh_M, DD_K, dO_S, DD_M, dO_S, ga_eq, ga_eq, ep_M, sc_S, sc_S, sd_sd]
      simp only [map_sub, map_neg, map_add, map_zero, hh_K, hh_M, sd_bd, sd_sd, LinearMap.sub_apply, LinearMap.neg_apply]
      abel
    rw [e]
    apply Low_aw
    intro p q hp
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.flip_apply, qq_T]
    rw [← ap_S (sd X (E p)), ← M1_K, ← M1_M1, hh_M, sd_sd, sd_E]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Low_K _ _ hp _)
    rw [map_smul, map_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (Low_M _ _ hp _)
  cases w with
  | single u =>
    cases u with
    | single a => have := c1 a; simpa only [S_E, fd, fst'] using this
    | cons a u =>
      have := c3 a (E (NEWord.single u))
      simpa only [S_E, M1, bil_E, op1, NEWord.append, fd, fst'] using this
  | cons u r =>
    cases u with
    | single a => have := c2 a (E r); simpa only [S_E, Kc_E, fd, fst'] using this
    | cons a u =>
      have := c3 a (E (NEWord.cons u r))
      simpa only [S_E, M1, bil_E, op1, NEWord.append, fd, fst'] using this

theorem Low_mono {k m : ℕ} (h : k ≤ m) : Low X k ≤ Low X m := by
  apply Submodule.span_mono
  rintro x ⟨w, hw, rfl⟩; exact ⟨w, by omega, rfl⟩
theorem NN_step (k : ℕ) (x : FZ (BW X)) (h : x ∈ Low X (k + 1)) : NN X x ∈ Low X k := by
  have : Low X (k + 1) ≤ (Low X k).comap (NN X) := by
    apply Submodule.span_le.mpr
    rintro x ⟨w, hw, rfl⟩
    exact Low_mono (by omega) (NN_low w)
  exact this h
theorem NN_nil (k : ℕ) (x : FZ (BW X)) (h : x ∈ Low X k) : (NN X ^ k) x = 0 := by
  induction k generalizing x with
  | zero =>
    have : Low X 0 = ⊥ := by
      rw [Low, Submodule.span_eq_bot]; rintro x ⟨w, hw, _⟩; omega
    rw [this] at h; simpa using h
  | succ k ih => rw [pow_succ, Module.End.mul_apply]; exact ih _ (NN_step k x h)
theorem NN_loc (x : FZ (BW X)) : ∃ k, (NN X ^ k) x = 0 := by
  suffices h : ∃ k, x ∈ Low X k from h.imp (fun k hk => NN_nil k x hk)
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, Submodule.zero_mem _⟩
  | add f g hf hg =>
    obtain ⟨k, hk⟩ := hf
    obtain ⟨m, hm⟩ := hg
    exact ⟨max k m, Submodule.add_mem _ (Low_mono (le_max_left _ _) hk) (Low_mono (le_max_right _ _) hm)⟩
  | single w c =>
    refine ⟨fd w + 1, ?_⟩
    rw [single_E]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, by omega, rfl⟩)
theorem Phi_bij : Function.Bijective (1 - NN X : Module.End ℤ (FZ (BW X))) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨k, hk⟩ := NN_loc x
    have h1 : NN X x = x := by
      rw [LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hx; exact hx.symm
    have h2 : ∀ k, (NN X ^ k) x = x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, Module.End.mul_apply, h1, ih]
    rw [← h2 k, hk]
  · intro x
    obtain ⟨k, hk⟩ := NN_loc x
    refine ⟨(∑ i ∈ Finset.range k, NN X ^ i) x, ?_⟩
    rw [← Module.End.mul_apply, mul_neg_geom_sum, LinearMap.sub_apply, hk]; simp

theorem toF_surj {α : Type} (x : FZ α) : ∃ v, toF v = x := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨[], rfl⟩
  | add f g hf hg =>
    obtain ⟨v, rfl⟩ := hf
    obtain ⟨w, rfl⟩ := hg
    exact ⟨v ++ w, toF_append v w⟩
  | single a c => exact ⟨[(c, a)], by simp [toF, single_E]⟩
theorem lin_surj {α β : Type} (f : FZ α →ₗ[ℤ] FZ β) : ∃ g : LinMap α β, lin g = f := by
  choose g hg using fun a => toF_surj (f (E a))
  exact ⟨g, lext fun a => by rw [lin_E, hg]⟩

theorem homotopy : ∃ K : FZ (BW X) →ₗ[ℤ] FZ (BW X),
    eta X ∘ₗ ep X + (DD X ∘ₗ K + K ∘ₗ DD X) = LinearMap.id := by
  let e := LinearEquiv.ofBijective (1 - NN X : Module.End ℤ (FZ (BW X))) Phi_bij
  have he : ∀ x, e x = DD X (hh X x) + hh X (DD X x) + eta X (ep X x) := by
    intro x
    change x - NN X x = _
    rw [NN_eq]; abel
  have hD : ∀ x, e (DD X x) = DD X (e x) := by
    intro x
    rw [he, he, DD_DD, map_add, map_add, DD_DD, ep_DD, eta_chain, map_zero]; abel
  have hD' : ∀ x, e.symm (DD X x) = DD X (e.symm x) := by
    intro x
    rw [LinearEquiv.symm_apply_eq, hD, LinearEquiv.apply_symm_apply]
  have hp : ∀ x, ep X (e x) = ep X x := by
    intro x
    rw [he, map_add, map_add, ep_DD, ep_hh, ep_hh, ep_eta, map_zero]; abel
  have hp' : ∀ x, ep X (e.symm x) = ep X x := by
    intro x
    rw [← hp, LinearEquiv.apply_symm_apply]
  refine ⟨hh X ∘ₗ e.symm.toLinearMap, ?_⟩
  apply LinearMap.ext
  intro x
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply]
  rw [hD', ← hp' x]
  have := he (e.symm x)
  rw [LinearEquiv.apply_symm_apply] at this
  rw [add_comm, ← this]

theorem partII (X : ReducedSSet) :
      LinEq (linComp (sBoundary X) (sBoundary X)) linZero ∧
      LinEq (linComp assocProd (linComp (tensorLeft (awCoprod X)) (awCoprod X)))
            (linComp (tensorRightEven (awCoprod X)) (awCoprod X)) ∧
      LinEq (linComp (awCoprod X) (sBoundary X))
            (linAdd (linComp (tensorLeft (sBoundary X)) (awCoprod X))
                    (linComp (tensorRight ssimpDeg (sBoundary X)) (awCoprod X))) ∧
      IsAInfStasheff (barLetterDeg X) (cobarAInfOps X) ∧
      LinEq (linComp (barCobarDiff X) (barCobarUnit X))
            (linComp (barCobarUnit X) (sBoundary X)) ∧
      LinEq (linComp deconcat (barCobarUnit X))
            (linComp (tensorBoth (barCobarUnit X) (barCobarUnit X)) (awCoprod X)) ∧
      (∃ H : LinMap (NEWord (CobarWord X)) (NEWord (CobarWord X)),
        LinEq (linComp (barCobarRetract X) (barCobarUnit X)) linId ∧
        LinEq (linAdd (linComp (barCobarUnit X) (barCobarRetract X))
                      (linAdd (linComp (barCobarDiff X) H) (linComp H (barCobarDiff X))))
              linId) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [linEq_iff, lin_comp, lin_zero]; exact bd_bd
  · rw [linEq_iff, lin_comp, lin_comp, lin_comp, lin_asc, lin_tl, lin_tre]; exact aw_coassoc
  · rw [linEq_iff, lin_add, lin_comp, lin_comp, lin_comp, lin_tl, lin_tr]; exact leib
  · unfold IsAInfStasheff
    rw [linEq_iff, lin_comp, lin_zero]
    apply LinearMap.ext; intro x
    change be X (DD X x) = 0
    rw [← Pr_DD, DD_DD, map_zero]
  · rw [linEq_iff, lin_comp, lin_comp]
    apply LinearMap.ext; intro x; exact eta_chain x
  · rw [linEq_iff, lin_comp, lin_comp, lin_tb]
    apply LinearMap.ext; intro x; exact eta_coalg x
  · obtain ⟨K, hK⟩ := homotopy (X := X)
    obtain ⟨H, rfl⟩ := lin_surj K
    refine ⟨H, ?_, ?_⟩
    · rw [linEq_iff, lin_comp, lin_id]
      apply LinearMap.ext; intro x; exact ep_eta x
    · rw [linEq_iff, lin_add, lin_add, lin_comp, lin_comp, lin_comp, lin_id]; exact hK
end cobar

theorem partIII : (∀ y, evalZ (sBoundary sphere2SSet s2Cell2) y = 0) ∧
     (∀ p, evalZ (awCoprod sphere2SSet s2Cell2) p = 0) ∧
     evalZ (awCoprod s2ProdS2SSet s2ProdS2Cell4) (s2LeftCell2, s2RightCell2) = 1 ∧
     evalZ (barCobarUnit s2ProdS2SSet s2ProdS2Cell4)
       (NEWord.cons (NEWord.single s2LeftCell2)
         (NEWord.single (NEWord.single s2RightCell2))) = 1 := by
  refine ⟨?_, ?_, by decide +kernel, ?_⟩
  rotate_left 2
  · have h1 : awCoprod s2ProdS2SSet s2ProdS2Cell4 = [(1, (s2LeftCell2, s2RightCell2))] := by
      decide +kernel
    have h2 : awCoprod s2ProdS2SSet s2RightCell2 = [] := by decide +kernel
    change evalZ (barCobarUnitAux s2ProdS2SSet (2 + 1 + 1) s2ProdS2Cell4) _ = 1
    rw [barCobarUnitAux, h1]
    simp [barCobarUnitAux, h2, evalZ]
  · intro y
    have h : sBoundary sphere2SSet s2Cell2 = [] := by decide +kernel
    rw [h]; rfl
  · intro y
    have h : awCoprod sphere2SSet s2Cell2 = [] := by decide +kernel
    rw [h]; rfl
end Sol360628

theorem OMA.solution : type_of% @OMA.S_mo_360628.main := by
  exact ⟨fun α _ d => Sol360628.partI α d, fun X => Sol360628.partII X, Sol360628.partIII⟩
