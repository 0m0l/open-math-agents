import OMAStatements.S_mo_409525
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_409525

namespace OMA.P409525

section gen
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

theorem gext {α β : GroupAlg ℂ G} (h : ∀ x, α.coeff x = β.coeff x) : α = β := by
  cases α; cases β; congr; funext x; exact h x

theorem coeff_mul (α β : GroupAlg ℂ G) (x : G) :
    (α * β).coeff x = ∑ y : G, α.coeff y * β.coeff (y⁻¹ * x) := rfl

theorem coeff_add (α β : GroupAlg ℂ G) (x : G) : (α + β).coeff x = α.coeff x + β.coeff x := rfl

theorem coeff_zero (x : G) : (0 : GroupAlg ℂ G).coeff x = 0 := rfl

theorem coeff_smul (c : ℂ) (α : GroupAlg ℂ G) (x : G) : (c • α).coeff x = c * α.coeff x := rfl

def coeffHom (x : G) : GroupAlg ℂ G →+ ℂ where
  toFun α := α.coeff x
  map_zero' := rfl
  map_add' _ _ := rfl

theorem coeff_sum {ι : Type} (s : Finset ι) (f : ι → GroupAlg ℂ G) (x : G) :
    (∑ i ∈ s, f i).coeff x = ∑ i ∈ s, (f i).coeff x :=
  map_sum (coeffHom x) f s

theorem basis_mul (g : G) (α : GroupAlg ℂ G) (x : G) :
    (GroupAlg.basis g * α).coeff x = α.coeff (g⁻¹ * x) := by
  rw [coeff_mul]
  simp [GroupAlg.basis, ite_mul]

theorem mul_basis (g : G) (α : GroupAlg ℂ G) (x : G) :
    (α * GroupAlg.basis g).coeff x = α.coeff (x * g⁻¹) := by
  rw [coeff_mul]
  have : ∀ y : G, α.coeff y * (GroupAlg.basis g : GroupAlg ℂ G).coeff (y⁻¹ * x) =
      if y = x * g⁻¹ then α.coeff (x * g⁻¹) else 0 := by
    intro y
    simp only [GroupAlg.basis]
    by_cases hy : y = x * g⁻¹
    · subst hy; simp
    · have : y⁻¹ * x ≠ g := by
        intro h; apply hy; rw [← h]; group
      simp [hy, this]
  simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem smul_mul' (c : ℂ) (α β : GroupAlg ℂ G) : (c • α) * β = c • (α * β) := by
  apply gext; intro x
  simp only [coeff_mul, coeff_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_); ring

theorem mul_smul' (c : ℂ) (α β : GroupAlg ℂ G) : α * (c • β) = c • (α * β) := by
  apply gext; intro x
  simp only [coeff_mul, coeff_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_); ring

theorem basis_expand (β : GroupAlg ℂ G) : β = ∑ σ : G, β.coeff σ • GroupAlg.basis σ := by
  apply gext; intro x
  rw [coeff_sum]
  simp [coeff_smul, GroupAlg.basis]

instance modC : Module ℂ (GroupAlg ℂ G) where
  one_smul a := gext fun x => one_mul (a.coeff x)
  mul_smul a b c := gext fun x => mul_assoc a b (c.coeff x)
  smul_zero a := gext fun x => mul_zero a
  smul_add a b c := gext fun x => mul_add a (b.coeff x) (c.coeff x)
  add_smul a b c := gext fun x => add_mul a b (c.coeff x)
  zero_smul a := gext fun x => zero_mul (a.coeff x)

theorem basis_mul_basis (g h : G) :
    (GroupAlg.basis g * GroupAlg.basis h : GroupAlg ℂ G) = GroupAlg.basis (g * h) := by
  apply gext; intro x
  rw [basis_mul]
  simp only [GroupAlg.basis, inv_mul_eq_iff_eq_mul]

theorem classfun_of_central {f : GroupAlg ℂ G} (h : ∀ β, f * β = β * f) (a b : G) :
    f.coeff (a * b) = f.coeff (b * a) := by
  have := congrArg (fun β => GroupAlg.coeff β b) (h (GroupAlg.basis a⁻¹))
  simp only [mul_basis, basis_mul, inv_inv] at this
  exact this.symm

theorem central_of_classfun {f : GroupAlg ℂ G} (hf : ∀ a b, f.coeff (a * b) = f.coeff (b * a))
    (β : GroupAlg ℂ G) : f * β = β * f := by
  have hb : ∀ g : G, f * GroupAlg.basis g = GroupAlg.basis g * f := by
    intro g; apply gext; intro x
    rw [mul_basis, basis_mul]
    exact (hf g⁻¹ x).symm
  rw [basis_expand β, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_smul', smul_mul', hb]

def avgEl {H : Type} [Fintype H] (ι : H → G) (y : G) : GroupAlg ℂ G :=
  ⟨fun x => ∑ h : H, if ι h * y * (ι h)⁻¹ = x then (1 : ℂ) else 0⟩

theorem avg_expand {H : Type} [Fintype H] (ι : H → G) (z : GroupAlg ℂ G)
    (hz : ∀ h x, z.coeff (ι h * x * (ι h)⁻¹) = z.coeff x) :
    (Fintype.card H : ℂ) • z = ∑ y : G, z.coeff y • avgEl ι y := by
  apply gext; intro x
  rw [coeff_sum, coeff_smul]
  simp only [coeff_smul, avgEl, Finset.mul_sum]
  rw [Finset.sum_comm]
  have key : ∀ h : H, (∑ y : G, z.coeff y * if ι h * y * (ι h)⁻¹ = x then (1 : ℂ) else 0) =
      z.coeff x := by
    intro h
    have e : ∀ y, (ι h * y * (ι h)⁻¹ = x) ↔ y = (ι h)⁻¹ * x * ι h := by
      intro y; constructor
      · intro hy; rw [← hy]; group
      · intro hy; rw [hy]; group
    simp only [e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have := hz h ((ι h)⁻¹ * x * ι h)
    rw [← this]; congr 1; group
  rw [Finset.sum_congr rfl (fun h _ => key h)]
  simp [Finset.sum_const, Finset.card_univ]

theorem mul_span {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → GroupAlg ℂ G)
    (hP : ∀ p q, P p * P q = if p = q then P p else 0) (μ : ι → ℂ) (p : ι) :
    P p * ∑ q, μ q • P q = μ p • P p := by
  rw [Finset.mul_sum]
  simp only [mul_smul', hP]
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq; rw [if_neg (Ne.symm hq), smul_zero]
  · simp

theorem scal_of {H ι : Type} [Fintype H] [Nonempty H] [Fintype ι] [DecidableEq ι]
    (emb : H → G) (P : ι → GroupAlg ℂ G)
    (hP : ∀ p q, P p * P q = if p = q then P p else 0) (μ : G → ι → ℂ)
    (hA : ∀ y, avgEl emb y = ∑ q, μ y q • P q) (z : GroupAlg ℂ G)
    (hz : ∀ h x, z.coeff (emb h * x * (emb h)⁻¹) = z.coeff x) (p : ι) :
    ∃ c : ℂ, P p * z = c • P p := by
  have h1 := avg_expand emb z hz
  have hc : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨(Fintype.card H : ℂ)⁻¹ * ∑ y, z.coeff y * μ y p, ?_⟩
  have hz' : z = (Fintype.card H : ℂ)⁻¹ • ∑ y, z.coeff y • avgEl emb y := by
    rw [← h1, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [show P p * z = P p * ((Fintype.card H : ℂ)⁻¹ • ∑ y, z.coeff y • avgEl emb y) from
    congrArg _ hz', mul_smul', Finset.mul_sum]
  simp only [mul_smul', hA, mul_span P hP, smul_smul]
  rw [← Finset.sum_smul, smul_smul]

theorem prim_core {e e1 e2 : GroupAlg ℂ G} (he : e ≠ 0) (hee : e * e = e) (h1 : e1 * e1 = e1)
    (h12 : e1 * e2 = 0) (hs : e = e1 + e2) (hc : e1 * e = e * e1) (c : ℂ)
    (hsc : e * e1 = c • e) : e1 = 0 ∨ e2 = 0 := by
  have hA : e1 = c • e := by
    have : e1 * e = e1 := by rw [hs, mul_add, h1, h12, add_zero]
    rw [← this, hc, hsc]
  have hcc : c * c = c := by
    have h2 := h1
    rw [hA, smul_mul', mul_smul', hee, smul_smul] at h2
    obtain ⟨x, hx⟩ : ∃ x, e.coeff x ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact he (gext fun x => hcon x)
    have := congrArg (fun β => GroupAlg.coeff β x) h2
    simp only [coeff_smul] at this
    exact mul_right_cancel₀ hx this
  have : c = 0 ∨ c = 1 := by
    have : c * (c - 1) = 0 := by rw [mul_sub, hcc, mul_one, sub_self]
    rcases mul_eq_zero.mp this with h | h
    · left; exact h
    · right; exact sub_eq_zero.mp h
  rcases this with h | h
  · left; rw [hA, h, zero_smul]
  · right
    rw [h, one_smul] at hA
    rw [← hA] at hs
    have := hs
    rw [left_eq_add] at this
    exact this

theorem prim_sub {S : Subring (GroupAlg ℂ G)} (e : S) (he0 : (e : GroupAlg ℂ G) ≠ 0)
    (hci : IsCentralIdempotent e)
    (hsc : ∀ z : S, ∃ c : ℂ, (e : GroupAlg ℂ G) * z = c • (e : GroupAlg ℂ G)) :
    IsCentrallyPrimitive e := by
  refine ⟨fun h => he0 (by rw [h]; rfl), hci, ?_⟩
  intro e1 e2 h1 h2 h12 hs
  obtain ⟨c, hc⟩ := hsc e1
  have := prim_core he0 (congrArg Subtype.val hci.1) (congrArg Subtype.val h1.1)
    (congrArg Subtype.val h12) (congrArg Subtype.val hs) (congrArg Subtype.val (h1.2 e)) c hc
  rcases this with h | h
  · left; exact Subtype.ext h
  · right; exact Subtype.ext h

theorem prim_full (e : GroupAlg ℂ G) (he0 : e ≠ 0) (hci : IsCentralIdempotent e)
    (hsc : ∀ z : GroupAlg ℂ G, (∀ β, z * β = β * z) → ∃ c : ℂ, e * z = c • e) :
    IsCentrallyPrimitive e := by
  refine ⟨he0, hci, ?_⟩
  intro e1 e2 h1 h2 h12 hs
  obtain ⟨c, hc⟩ := hsc e1 h1.2
  exact prim_core he0 hci.1 h1.1 h12 hs (h1.2 e) c hc

end gen

variable {k n : ℕ}

theorem mem_inv_iff (α : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))) :
    α ∈ invSubalg k n ↔ ∀ (π : Equiv.Perm (Fin k)) (σ : Fin n → Equiv.Perm (Fin k)),
      α.coeff (diagConj π σ) = α.coeff σ := by
  constructor
  · intro h π σ
    have := congrArg (fun β => GroupAlg.coeff β σ) (h π⁻¹)
    simpa [conjAct] using this
  · intro h π
    apply gext; intro σ
    exact h π⁻¹ σ

theorem conj_eq (π : Equiv.Perm (Fin k)) (α : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))) :
    conjAct π α = diagEmbed π * α * diagEmbed π⁻¹ := by
  apply gext; intro x
  simp only [diagEmbed]
  rw [mul_basis, basis_mul]
  show α.coeff (diagConj π⁻¹ x) = _
  congr 1

theorem comm_iff (α : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))) :
    α ∈ invSubalg k n ↔ ∀ π : Equiv.Perm (Fin k), α * diagEmbed π = diagEmbed π * α := by
  rw [mem_inv_iff]
  constructor
  · intro h π
    apply gext; intro x
    simp only [diagEmbed]
    rw [mul_basis, basis_mul]
    rw [← h π⁻¹ (x * (fun _ => π)⁻¹)]
    congr 1; funext i; simp [diagConj, mul_assoc]
  · intro h π σ
    have := congrArg (fun β => GroupAlg.coeff β (diagConj π σ * (fun _ => π))) (h π)
    simp only [diagEmbed] at this
    rw [mul_basis, basis_mul] at this
    have e1 : diagConj π σ * (fun _ => π) * (fun _ => π)⁻¹ = diagConj π σ := by group
    have e2 : (fun _ : Fin n => π)⁻¹ * (diagConj π σ * fun _ => π) = σ := by
      funext i; simp [diagConj, mul_assoc]
    rw [e1, e2] at this
    exact this

theorem diagConj_mul (π ρ : Equiv.Perm (Fin k)) (σ : Fin n → Equiv.Perm (Fin k)) :
    diagConj π (diagConj ρ σ) = diagConj (π * ρ) σ := by
  funext i; simp [diagConj, mul_assoc]

theorem diagConj_one (σ : Fin n → Equiv.Perm (Fin k)) : diagConj 1 σ = σ := by
  funext i; simp [diagConj]

theorem mem_orbit (σ τ : Fin n → Equiv.Perm (Fin k)) :
    τ ∈ orbitFinset σ ↔ ∃ π, diagConj π σ = τ := by
  simp [orbitFinset]

theorem self_mem_orbit (σ : Fin n → Equiv.Perm (Fin k)) : σ ∈ orbitFinset σ :=
  (mem_orbit σ σ).mpr ⟨1, diagConj_one σ⟩

theorem orbit_eq {σ τ : Fin n → Equiv.Perm (Fin k)} (h : τ ∈ orbitFinset σ) :
    orbitFinset τ = orbitFinset σ := by
  obtain ⟨π, rfl⟩ := (mem_orbit σ τ).mp h
  ext ρ
  rw [mem_orbit, mem_orbit]
  constructor
  · rintro ⟨π', rfl⟩; exact ⟨π' * π, (diagConj_mul _ _ _)⟩
  · rintro ⟨π', rfl⟩; exact ⟨π' * π⁻¹, by rw [diagConj_mul]; simp⟩

theorem orbitSum_coeff (O : Finset (Fin n → Equiv.Perm (Fin k))) (σ : Fin n → Equiv.Perm (Fin k)) :
    (orbitSum O).coeff σ = if σ ∈ O then 1 else 0 := rfl

theorem sum_orbit_coeff (c : Finset (Fin n → Equiv.Perm (Fin k)) → ℂ)
    (σ : Fin n → Equiv.Perm (Fin k)) :
    (∑ O ∈ (Finset.univ : Finset (Fin n → Equiv.Perm (Fin k))).image orbitFinset,
      c O • orbitSum O).coeff σ = c (orbitFinset σ) := by
  rw [coeff_sum]
  simp only [coeff_smul, orbitSum_coeff]
  have : ∀ O ∈ (Finset.univ : Finset (Fin n → Equiv.Perm (Fin k))).image orbitFinset,
      c O * (if σ ∈ O then 1 else 0) = if orbitFinset σ = O then c O else 0 := by
    intro O hO
    obtain ⟨ρ, -, rfl⟩ := Finset.mem_image.mp hO
    by_cases h : σ ∈ orbitFinset ρ
    · rw [if_pos h, if_pos (orbit_eq h), mul_one]
    · rw [if_neg h, mul_zero, if_neg]
      intro he; apply h; rw [← he]; exact self_mem_orbit σ
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
  rw [if_pos (Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩)]

theorem part1 (k n : ℕ) :
      (∀ (c : ℂ) (α : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))),
        α ∈ invSubalg k n → c • α ∈ invSubalg k n) ∧
      (∀ (π : Equiv.Perm (Fin k)) (α : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))),
        conjAct π α = diagEmbed π * α * diagEmbed π⁻¹) ∧
      (∀ (α : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))),
        α ∈ invSubalg k n ↔ ∀ π : Equiv.Perm (Fin k), α * diagEmbed π = diagEmbed π * α) ∧
      (∀ (α : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))),
        α ∈ invSubalg k n ↔
          ∀ (π : Equiv.Perm (Fin k)) (σ : Fin n → Equiv.Perm (Fin k)),
            α.coeff (diagConj π σ) = α.coeff σ) ∧
      (let orbits : Finset (Finset (Fin n → Equiv.Perm (Fin k))) :=
        (Finset.univ : Finset (Fin n → Equiv.Perm (Fin k))).image orbitFinset
       ∀ (α : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))), α ∈ invSubalg k n →
        ∃! c : Finset (Fin n → Equiv.Perm (Fin k)) → ℂ,
          (∀ O ∉ orbits, c O = 0) ∧
          α = ∑ O ∈ orbits, c O • orbitSum O) := by
  refine ⟨?_, conj_eq, comm_iff, mem_inv_iff, ?_⟩
  · intro c α hα
    rw [mem_inv_iff] at hα ⊢
    intro π σ
    simp only [coeff_smul, hα]
  · intro orbits α hα
    rw [mem_inv_iff] at hα
    classical
    let c : Finset (Fin n → Equiv.Perm (Fin k)) → ℂ := fun O =>
      if h : ∃ σ, orbitFinset σ = O then α.coeff h.choose else 0
    have hc : ∀ σ, c (orbitFinset σ) = α.coeff σ := by
      intro σ
      have hex : ∃ ρ, orbitFinset ρ = orbitFinset σ := ⟨σ, rfl⟩
      simp only [c, dif_pos hex]
      have hmem : σ ∈ orbitFinset hex.choose := by rw [hex.choose_spec]; exact self_mem_orbit σ
      obtain ⟨π, hπ⟩ := (mem_orbit _ _).mp hmem
      exact (hα π _).symm.trans (congrArg α.coeff hπ)
    refine ⟨c, ⟨?_, ?_⟩, ?_⟩
    · intro O hO
      simp only [c]
      rw [dif_neg]
      rintro ⟨σ, rfl⟩
      exact hO (Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩)
    · apply gext; intro σ
      rw [sum_orbit_coeff, hc]
    · rintro c' ⟨hc'0, hc'⟩
      funext O
      by_cases hO : O ∈ orbits
      · obtain ⟨ρ, -, rfl⟩ := Finset.mem_image.mp hO
        have := congrArg (fun β => GroupAlg.coeff β ρ) hc'
        rw [sum_orbit_coeff] at this
        rw [← this, hc]
      · rw [hc'0 O hO]
        simp only [c]
        rw [dif_neg]
        rintro ⟨σ, rfl⟩
        exact hO (Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩)

theorem comm_n1 (k : ℕ) (α β : invSubalg k 1) : α * β = β * α := by
  apply Subtype.ext
  show (α : GroupAlg ℂ (Fin 1 → Equiv.Perm (Fin k))) * β = β * α
  have hα := (comm_iff (α : GroupAlg ℂ (Fin 1 → Equiv.Perm (Fin k)))).mp α.2
  rw [basis_expand (β : GroupAlg ℂ (Fin 1 → Equiv.Perm (Fin k))), Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [mul_smul', smul_mul']
  congr 1
  have : σ = fun _ => σ 0 := by funext i; rw [Subsingleton.elim i 0]
  rw [this]
  exact hα (σ 0)


theorem tensor_coeff (f : Fin n → GroupAlg ℂ (Equiv.Perm (Fin k))) (σ : Fin n → Equiv.Perm (Fin k)) :
    (tensorAlg f).coeff σ = ∏ i, (f i).coeff (σ i) := rfl

theorem tensor_mul (f g : Fin n → GroupAlg ℂ (Equiv.Perm (Fin k))) :
    tensorAlg f * tensorAlg g = tensorAlg (fun i => f i * g i) := by
  apply gext; intro x
  rw [coeff_mul]
  simp only [tensor_coeff, coeff_mul]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.prod_mul_distrib]; rfl

theorem tensor_one : tensorAlg (fun _ : Fin n => (1 : GroupAlg ℂ (Equiv.Perm (Fin k)))) = 1 := by
  apply gext; intro σ
  show (∏ i : Fin n, (if σ i = 1 then (1 : ℂ) else 0)) = if σ = 1 then 1 else 0
  by_cases h : σ = 1
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, σ i ≠ 1 := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem tensor_sum {m : ℕ} (e : Fin m → GroupAlg ℂ (Equiv.Perm (Fin k))) :
    ∑ idx : Fin n → Fin m, tensorAlg (fun r => e (idx r)) = tensorAlg (fun _ => ∑ i, e i) := by
  apply gext; intro σ
  rw [coeff_sum]
  simp only [tensor_coeff, coeff_sum]
  rw [Fintype.prod_sum]

theorem tensor_zero (f : Fin n → GroupAlg ℂ (Equiv.Perm (Fin k))) (r : Fin n) (h : f r = 0) :
    tensorAlg f = 0 := by
  apply gext; intro σ
  rw [tensor_coeff]
  exact Finset.prod_eq_zero (Finset.mem_univ r) (by rw [h]; rfl)

theorem tensor_central (f : Fin n → GroupAlg ℂ (Equiv.Perm (Fin k)))
    (hf : ∀ i β, f i * β = β * f i) (β : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))) :
    tensorAlg f * β = β * tensorAlg f := by
  apply central_of_classfun
  intro a b
  simp only [tensor_coeff]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact classfun_of_central (hf i) (a i) (b i)

def diagHom : GroupAlg ℂ (Equiv.Perm (Fin k)) →+ GroupAlg ℂ (Fin n → Equiv.Perm (Fin k)) where
  toFun := diagAlg
  map_zero' := by
    simp only [diagAlg, coeff_zero, zero_smul, Finset.sum_const_zero]
  map_add' a b := by
    simp only [diagAlg, coeff_add, add_smul, Finset.sum_add_distrib]

theorem diagAlg_sum {m : ℕ} (e : Fin m → GroupAlg ℂ (Equiv.Perm (Fin k))) :
    (∑ j, diagAlg (e j) : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))) = diagAlg (∑ j, e j) :=
  (map_sum (diagHom (k := k) (n := n)) e Finset.univ).symm

theorem diagEmbed_mul (π ρ : Equiv.Perm (Fin k)) :
    (diagEmbed π * diagEmbed ρ : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))) = diagEmbed (π * ρ) :=
  basis_mul_basis _ _

theorem diagAlg_mul (α β : GroupAlg ℂ (Equiv.Perm (Fin k))) :
    (diagAlg (α * β) : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))) = diagAlg α * diagAlg β := by
  have rhs : (diagAlg α * diagAlg β : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))) =
      ∑ y, ∑ ρ, (α.coeff y * β.coeff ρ) • diagEmbed (y * ρ) := by
    simp only [diagAlg, Finset.sum_mul, Finset.mul_sum, smul_mul', mul_smul', diagEmbed_mul,
      smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun ρ _ => by rw [mul_comm]
  rw [rhs]
  simp only [diagAlg, coeff_mul, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  exact Fintype.sum_equiv (Equiv.mulLeft y⁻¹) _ _ (fun x => by
    simp only [Equiv.coe_mulLeft, mul_inv_cancel_left])

theorem diagAlg_basis (π : Equiv.Perm (Fin k)) :
    (diagAlg (GroupAlg.basis π) : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))) = diagEmbed π := by
  simp only [diagAlg, GroupAlg.basis, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

theorem diagAlg_one :
    (diagAlg (1 : GroupAlg ℂ (Equiv.Perm (Fin k))) : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))) = 1 := by
  have := diagAlg_basis (n := n) (1 : Equiv.Perm (Fin k))
  exact this

theorem diag_comm_inv (β : GroupAlg ℂ (Equiv.Perm (Fin k)))
    (α : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))) (hα : α ∈ invSubalg k n) :
    α * diagAlg β = diagAlg β * α := by
  have h := (comm_iff α).mp hα
  simp only [diagAlg, Finset.mul_sum, Finset.sum_mul, mul_smul', smul_mul', h]

theorem diag_mem (β : GroupAlg ℂ (Equiv.Perm (Fin k))) (hβ : ∀ γ, β * γ = γ * β) :
    (diagAlg β : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))) ∈ invSubalg k n := by
  rw [comm_iff]
  intro π
  rw [← diagAlg_basis, ← diagAlg_mul, ← diagAlg_mul, hβ]

theorem tensor_mem (f : Fin n → GroupAlg ℂ (Equiv.Perm (Fin k)))
    (hf : ∀ i β, f i * β = β * f i) : tensorAlg f ∈ invSubalg k n := by
  rw [comm_iff]
  intro π
  exact tensor_central f hf _

theorem part2 (k n m : Nat) (e : Fin m → GroupAlg ℂ (Equiv.Perm (Fin k)))
    (hc : ∀ i, IsCentralIdempotent (e i)) (ho : ∀ i j, i ≠ j → e i * e j = 0)
    (hs : (∑ i : Fin m, e i) = 1) :
      ∃ P : (Fin n → Fin m) → Fin m → invSubalg k n,
        (∀ idx j, (P idx j : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))) =
          tensorAlg (fun r => e (idx r)) * diagAlg (e j)) ∧
        (∀ idx j, IsCentralIdempotent (P idx j)) ∧
        (∀ idx₁ j₁ idx₂ j₂, (idx₁, j₁) ≠ (idx₂, j₂) → P idx₁ j₁ * P idx₂ j₂ = 0) ∧
        (∑ idx : Fin n → Fin m, ∑ j : Fin m, P idx j) = 1 := by
  have hTc : ∀ (idx : Fin n → Fin m) β, tensorAlg (fun r => e (idx r)) * β =
      β * tensorAlg (fun r => e (idx r)) :=
    fun idx => tensor_central _ (fun i => (hc (idx i)).2)
  have hTi : ∀ idx : Fin n → Fin m, tensorAlg (fun r => e (idx r)) ∈ invSubalg k n :=
    fun idx => tensor_mem _ (fun i => (hc (idx i)).2)
  have hDi : ∀ j, (diagAlg (e j) : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))) ∈ invSubalg k n :=
    fun j => diag_mem _ (hc j).2
  have hTT : ∀ idx : Fin n → Fin m, tensorAlg (fun r => e (idx r)) *
      tensorAlg (fun r => e (idx r)) = tensorAlg (fun r => e (idx r)) := by
    intro idx; rw [tensor_mul]; congr 1; funext r; exact (hc (idx r)).1
  have hDD : ∀ j, (diagAlg (e j) : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))) * diagAlg (e j) =
      diagAlg (e j) := by
    intro j; rw [← diagAlg_mul, (hc j).1]
  have swap4 : ∀ (T D T' D' : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))), T' * D = D * T' →
      T * D * (T' * D') = (T * T') * (D * D') := by
    intro T D T' D' h
    rw [mul_assoc, ← mul_assoc D T' D', ← h, mul_assoc, ← mul_assoc]
  refine ⟨fun idx j => ⟨tensorAlg (fun r => e (idx r)) * diagAlg (e j),
    Subring.mul_mem _ (hTi idx) (hDi j)⟩, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro idx j
    constructor
    · apply Subtype.ext
      show tensorAlg (fun r => e (idx r)) * diagAlg (e j) *
        (tensorAlg (fun r => e (idx r)) * diagAlg (e j)) =
        tensorAlg (fun r => e (idx r)) * diagAlg (e j)
      rw [swap4 _ _ _ _ (hTc idx _), hTT, hDD]
    · intro a
      apply Subtype.ext
      show tensorAlg (fun r => e (idx r)) * diagAlg (e j) * (a : GroupAlg ℂ _) =
        (a : GroupAlg ℂ _) * (tensorAlg (fun r => e (idx r)) * diagAlg (e j))
      rw [mul_assoc, ← diag_comm_inv _ _ a.2, ← mul_assoc, hTc, mul_assoc]
  · intro idx₁ j₁ idx₂ j₂ hne
    apply Subtype.ext
    show tensorAlg (fun r => e (idx₁ r)) * diagAlg (e j₁) *
        (tensorAlg (fun r => e (idx₂ r)) * diagAlg (e j₂)) = 0
    rw [swap4 _ _ _ _ (hTc idx₂ _)]
    by_cases hidx : idx₁ = idx₂
    · subst hidx
      have hj : j₁ ≠ j₂ := fun h => hne (by rw [h])
      rw [← diagAlg_mul, ho _ _ hj,
        show (diagAlg (0 : GroupAlg ℂ (Equiv.Perm (Fin k))) : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k)))
          = 0 from map_zero (diagHom (k := k) (n := n)), mul_zero]
    · obtain ⟨r, hr⟩ := Function.ne_iff.mp hidx
      rw [tensor_mul, tensor_zero _ r (ho _ _ hr), zero_mul]
  · apply Subtype.ext
    simp only [AddSubmonoidClass.coe_finsetSum]
    show ∑ idx : Fin n → Fin m, ∑ j : Fin m, tensorAlg (fun r => e (idx r)) * diagAlg (e j) = 1
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    rw [tensor_sum, diagAlg_sum, hs, tensor_one, diagAlg_one, one_mul]


theorem mem_orbit_iff' (σ τ : Fin n → Equiv.Perm (Fin k)) :
    σ ∈ orbitFinset τ ↔ orbitFinset σ = orbitFinset τ :=
  ⟨orbit_eq, fun h => h ▸ self_mem_orbit σ⟩

theorem orbitSum_mem (τ : Fin n → Equiv.Perm (Fin k)) : orbitSum (orbitFinset τ) ∈ invSubalg k n := by
  rw [mem_inv_iff]
  intro π σ
  simp only [orbitSum_coeff]
  have : diagConj π σ ∈ orbitFinset τ ↔ σ ∈ orbitFinset τ := by
    rw [mem_orbit_iff', mem_orbit_iff' σ, orbit_eq ((mem_orbit σ _).mpr ⟨π, rfl⟩)]
  simp only [this]

theorem orbitSum_mul_coeff (O1 O2 : Finset (Fin n → Equiv.Perm (Fin k)))
    (x : Fin n → Equiv.Perm (Fin k)) :
    (orbitSum O1 * orbitSum O2).coeff x =
      ((Finset.univ.filter (fun y => y ∈ O1 ∧ y⁻¹ * x ∈ O2)).card : ℂ) := by
  rw [coeff_mul, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [orbitSum_coeff]
  split_ifs <;> simp_all

theorem noncomm33 : ∃ α β : invSubalg 3 3, α * β ≠ β * α := by
  refine ⟨⟨_, orbitSum_mem ![Equiv.swap 0 1, Equiv.swap 0 1, 1]⟩,
    ⟨_, orbitSum_mem ![1, Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1]⟩, ?_⟩
  intro h
  have h2 := congrArg (fun β : invSubalg 3 3 => (β : GroupAlg ℂ (Fin 3 → Equiv.Perm (Fin 3))).coeff
    ![Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 0 1 * Equiv.swap 1 2]) h
  simp only [Subring.coe_mul, orbitSum_mul_coeff, mem_orbit] at h2
  have c1 : (Finset.univ.filter (fun y : Fin 3 → Equiv.Perm (Fin 3) =>
    (∃ π, diagConj π ![Equiv.swap 0 1, Equiv.swap 0 1, 1] = y) ∧
    ∃ π, diagConj π ![1, Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1] =
      y⁻¹ * ![Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 0 1 * Equiv.swap 1 2])).card = 1 := by
    decide +kernel
  have c2 : (Finset.univ.filter (fun y : Fin 3 → Equiv.Perm (Fin 3) =>
    (∃ π, diagConj π ![1, Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1] = y) ∧
    ∃ π, diagConj π ![Equiv.swap 0 1, Equiv.swap 0 1, 1] =
      y⁻¹ * ![Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 0 1 * Equiv.swap 1 2])).card = 0 := by
    decide +kernel
  rw [c1, c2] at h2
  norm_num at h2

/-! Part 4 computations -/

def fixc (σ : Equiv.Perm (Fin 3)) : ℤ := ((Finset.univ.filter (fun x => σ x = x)).card : ℤ)

def Ez (c : Fin 3) (σ : Equiv.Perm (Fin 3)) : ℤ :=
  match c with
  | 0 => 1
  | 1 => if fixc σ = 1 then -1 else 1
  | 2 => 2 * (fixc σ - 1)

theorem sign_eq : ∀ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤˣ) : ℤ) = Ez 1 σ := by
  decide +kernel

theorem e0c (σ : Equiv.Perm (Fin 3)) : (eS3 0).coeff σ = ((Ez 0 σ : ℤ) : ℂ) / 6 := by
  show (1 : ℂ) / 6 = _
  simp [Ez]

theorem e1c (σ : Equiv.Perm (Fin 3)) : (eS3 1).coeff σ = ((Ez 1 σ : ℤ) : ℂ) / 6 := by
  show ((Equiv.Perm.sign σ : ℤˣ) : ℂ) / 6 = _
  rw [← sign_eq]

theorem e2c (σ : Equiv.Perm (Fin 3)) : (eS3 2).coeff σ = ((Ez 2 σ : ℤ) : ℂ) / 6 := by
  show (((Finset.univ : Finset (Fin 3)).filter (fun x => σ x = x)).card : ℂ) / 3 - 1 / 3 = _
  simp only [Ez, fixc]
  push_cast; ring

theorem eS3_coeff (i : Fin 3) (σ : Equiv.Perm (Fin 3)) :
    (eS3 i).coeff σ = ((Ez i σ : ℤ) : ℂ) / 6 := by
  fin_cases i
  · exact e0c σ
  · exact e1c σ
  · exact e2c σ

theorem ez_mul : ∀ (i j : Fin 3) (x : Equiv.Perm (Fin 3)),
    ∑ y : Equiv.Perm (Fin 3), Ez i y * Ez j (y⁻¹ * x) = if i = j then 6 * Ez i x else 0 := by
  decide +kernel

theorem ez_sum : ∀ x : Equiv.Perm (Fin 3), ∑ i : Fin 3, Ez i x = if x = 1 then 6 else 0 := by
  decide +kernel

theorem ez_class : ∀ (i : Fin 3) (a b : Equiv.Perm (Fin 3)), Ez i (a * b) = Ez i (b * a) := by
  decide +kernel

def wS : Fin 3 → ℤ := ![4, 4, 1]

theorem ez_span : ∀ y x : Equiv.Perm (Fin 3),
    4 * (∑ π : Equiv.Perm (Fin 3), if π * y * π⁻¹ = x then (1 : ℤ) else 0) =
      ∑ q : Fin 3, wS q * Ez q y⁻¹ * Ez q x := by
  decide +kernel

theorem eS3_mul (i j : Fin 3) : eS3 i * eS3 j = if i = j then eS3 i else 0 := by
  apply gext; intro x
  rw [coeff_mul]
  simp only [eS3_coeff]
  have h := congrArg (fun t : ℤ => (t : ℂ)) (ez_mul i j x)
  push_cast at h
  by_cases hij : i = j
  · rw [if_pos hij] at h ⊢
    rw [eS3_coeff]
    have : ∑ y : Equiv.Perm (Fin 3), ((Ez i y : ℂ) / 6) * ((Ez j (y⁻¹ * x) : ℂ) / 6) =
        (∑ y : Equiv.Perm (Fin 3), (Ez i y : ℂ) * (Ez j (y⁻¹ * x) : ℂ)) / 36 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun y _ => ?_; ring
    rw [this, h]; ring
  · rw [if_neg hij] at h ⊢
    have : ∑ y : Equiv.Perm (Fin 3), ((Ez i y : ℂ) / 6) * ((Ez j (y⁻¹ * x) : ℂ) / 6) =
        (∑ y : Equiv.Perm (Fin 3), (Ez i y : ℂ) * (Ez j (y⁻¹ * x) : ℂ)) / 36 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun y _ => ?_; ring
    rw [this, h]; simp [coeff_zero]

theorem eS3_central (i : Fin 3) (β : GroupAlg ℂ (Equiv.Perm (Fin 3))) : eS3 i * β = β * eS3 i := by
  apply central_of_classfun
  intro a b
  rw [eS3_coeff, eS3_coeff, ez_class]

theorem eS3_sum : (∑ i : Fin 3, eS3 i) = 1 := by
  apply gext; intro x
  rw [coeff_sum]
  simp only [eS3_coeff]
  rw [← Finset.sum_div]
  have h := congrArg (fun t : ℤ => (t : ℂ)) (ez_sum x)
  push_cast at h
  rw [h]
  show _ = if x = 1 then (1 : ℂ) else 0
  split_ifs <;> norm_num

theorem eS3_ci (i : Fin 3) : IsCentralIdempotent (eS3 i) :=
  ⟨by rw [eS3_mul, if_pos rfl], eS3_central i⟩

theorem eS3_ne (i : Fin 3) : eS3 i ≠ 0 := by
  intro h
  have := congrArg (fun β : GroupAlg ℂ (Equiv.Perm (Fin 3)) => β.coeff 1) h
  simp only [eS3_coeff, coeff_zero] at this
  have h2 : ∀ i, Ez i 1 ≠ 0 := by decide
  apply h2 i
  rcases div_eq_zero_iff.mp this with h | h
  · exact_mod_cast h
  · norm_num at h

theorem eS3_prim (i : Fin 3) : IsCentrallyPrimitive (eS3 i) := by
  refine prim_full _ (eS3_ne i) (eS3_ci i) ?_
  intro z hz
  refine scal_of (H := Equiv.Perm (Fin 3)) id eS3 eS3_mul
    (fun y q => ((wS q * Ez q y⁻¹ : ℤ) : ℂ) * (6 / 4)) ?_ z ?_ i
  · intro y
    apply gext; intro x
    rw [coeff_sum]
    simp only [coeff_smul, eS3_coeff, Fin.sum_univ_three]
    show (∑ h : Equiv.Perm (Fin 3), if h * y * h⁻¹ = x then (1 : ℂ) else 0) = _
    have h := congrArg (fun t : ℤ => (t : ℂ)) (ez_span y x)
    simp only [Fin.sum_univ_three] at h
    push_cast at h
    have e1 : (∑ h : Equiv.Perm (Fin 3), if h * y * h⁻¹ = x then (1 : ℂ) else 0) =
        ((∑ π : Equiv.Perm (Fin 3), if π * y * π⁻¹ = x then (1 : ℤ) else 0 : ℤ) : ℂ) := by
      push_cast; rfl
    rw [e1]
    push_cast
    linear_combination (1 / 4 : ℂ) * h
  · intro h x
    rw [classfun_of_central hz (id h * x) (id h)⁻¹]; congr 1; group

def Qp (a b c : Fin 3) (σ : Fin 2 → Equiv.Perm (Fin 3)) : ℤ :=
  ∑ π : Equiv.Perm (Fin 3), Ez a (σ 0 * π⁻¹) * Ez b (σ 1 * π⁻¹) * Ez c π

def wp (a b c : Fin 3) : ℤ := 48 / Qp a b c 1

def admP (a b c : Fin 3) : Prop :=
  (a = 0 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 1) ∨ (a = 0 ∧ b = 2 ∧ c = 2) ∨
  (a = 1 ∧ b = 0 ∧ c = 1) ∨ (a = 1 ∧ b = 1 ∧ c = 0) ∨ (a = 1 ∧ b = 2 ∧ c = 2) ∨
  (a = 2 ∧ b = 0 ∧ c = 2) ∨ (a = 2 ∧ b = 1 ∧ c = 2) ∨
  (a = 2 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 2 ∧ c = 1) ∨ (a = 2 ∧ b = 2 ∧ c = 2)

instance admDec (a b c : Fin 3) : Decidable (admP a b c) := by
  unfold admP; infer_instance

theorem qp_zero : ∀ a b c : Fin 3, ¬ admP a b c → ∀ σ0 σ1 : Equiv.Perm (Fin 3),
    Qp a b c ![σ0, σ1] = 0 := by
  decide +kernel

theorem qp_nz : ∀ a b c : Fin 3, admP a b c → Qp a b c 1 ≠ 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem qp_span : ∀ τ0 τ1 σ0 σ1 : Equiv.Perm (Fin 3), 48 * 36 * (∑ π : Equiv.Perm (Fin 3),
    if (fun _ : Fin 2 => π) * ![τ0, τ1] * (fun _ : Fin 2 => π)⁻¹ = ![σ0, σ1] then (1 : ℤ) else 0) =
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, wp a b c * Qp a b c (![τ0, τ1])⁻¹ * Qp a b c ![σ0, σ1] := by
  decide +kernel

theorem mul_diag_coeff (β : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k)))
    (α : GroupAlg ℂ (Equiv.Perm (Fin k))) (x : Fin n → Equiv.Perm (Fin k)) :
    (β * diagAlg α).coeff x = ∑ π, α.coeff π * β.coeff (x * (fun _ => π)⁻¹) := by
  simp only [diagAlg, Finset.mul_sum, coeff_sum, mul_smul', coeff_smul, diagEmbed, mul_basis]

theorem P3_coeff (a b c : Fin 3) (σ : Fin 2 → Equiv.Perm (Fin 3)) :
    (tensorAlg ![eS3 a, eS3 b] * diagAlg (eS3 c)).coeff σ = ((Qp a b c σ : ℤ) : ℂ) / 216 := by
  rw [mul_diag_coeff]
  simp only [tensor_coeff, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.mul_apply, Pi.inv_apply, eS3_coeff, Qp]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun π _ => ?_
  ring

theorem fin2_eta {α : Type} (τ : Fin 2 → α) : τ = ![τ 0, τ 1] := by
  funext r; fin_cases r <;> rfl

theorem part4 :
    ((∀ i : Fin 3, IsCentrallyPrimitive (eS3 i)) ∧
     (∀ i j : Fin 3, i ≠ j → eS3 i * eS3 j = 0) ∧
     (∑ i : Fin 3, eS3 i) = 1 ∧
     ∃ P3 : Fin 3 → Fin 3 → Fin 3 → invSubalg 3 2,
       (∀ a b c : Fin 3, (P3 a b c : GroupAlg ℂ (Fin 2 → Equiv.Perm (Fin 3))) =
         tensorAlg ![eS3 a, eS3 b] * diagAlg (eS3 c)) ∧
       (∀ a b c : Fin 3,
         let adm : Prop :=
           (a = 0 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 1) ∨ (a = 0 ∧ b = 2 ∧ c = 2) ∨
           (a = 1 ∧ b = 0 ∧ c = 1) ∨ (a = 1 ∧ b = 1 ∧ c = 0) ∨ (a = 1 ∧ b = 2 ∧ c = 2) ∨
           (a = 2 ∧ b = 0 ∧ c = 2) ∨ (a = 2 ∧ b = 1 ∧ c = 2) ∨
           (a = 2 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 2 ∧ c = 1) ∨ (a = 2 ∧ b = 2 ∧ c = 2)
         (adm → IsCentrallyPrimitive (P3 a b c)) ∧ (¬ adm → P3 a b c = 0)) ∧
       (∀ a₁ b₁ c₁ a₂ b₂ c₂ : Fin 3,
         (a₁, b₁, c₁) ≠ (a₂, b₂, c₂) → P3 a₁ b₁ c₁ * P3 a₂ b₂ c₂ = 0) ∧
       (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, P3 a b c) = 1) := by
  have hortho : ∀ i j : Fin 3, i ≠ j → eS3 i * eS3 j = 0 := by
    intro i j h; rw [eS3_mul, if_neg h]
  refine ⟨eS3_prim, hortho, eS3_sum, ?_⟩
  obtain ⟨P, hPdef, hPci, hPorth, hPsum⟩ := part2 3 2 3 eS3 eS3_ci hortho eS3_sum
  have hform : ∀ a b c : Fin 3, (P ![a, b] c : GroupAlg ℂ (Fin 2 → Equiv.Perm (Fin 3))) =
      tensorAlg ![eS3 a, eS3 b] * diagAlg (eS3 c) := by
    intro a b c
    rw [hPdef]
    congr 2
    funext r; fin_cases r <;> rfl
  have hco : ∀ a b c σ, (P ![a, b] c : GroupAlg ℂ (Fin 2 → Equiv.Perm (Fin 3))).coeff σ =
      ((Qp a b c σ : ℤ) : ℂ) / 216 := by
    intro a b c σ; rw [hform, P3_coeff]
  have horth3 : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : Fin 3,
      (a₁, b₁, c₁) ≠ (a₂, b₂, c₂) → P ![a₁, b₁] c₁ * P ![a₂, b₂] c₂ = 0 := by
    intro a₁ b₁ c₁ a₂ b₂ c₂ hne
    apply hPorth
    intro h
    apply hne
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have ha := congrFun h1 0
    have hb := congrFun h1 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha hb
    rw [ha, hb, h2]
  refine ⟨fun a b c => P ![a, b] c, hform, ?_, horth3, ?_⟩
  · intro a b c
    show (admP a b c → _) ∧ (¬ admP a b c → _)
    constructor
    · intro hadm
      apply prim_sub
      · intro h0
        have := congrArg (fun β : GroupAlg ℂ (Fin 2 → Equiv.Perm (Fin 3)) => β.coeff 1) h0
        simp only [hco, coeff_zero] at this
        apply qp_nz a b c hadm
        rcases div_eq_zero_iff.mp this with h | h
        · exact_mod_cast h
        · norm_num at h
      · exact hPci _ _
      · intro z
        let Pt : Fin 3 × Fin 3 × Fin 3 → GroupAlg ℂ (Fin 2 → Equiv.Perm (Fin 3)) :=
          fun q => (P ![q.1, q.2.1] q.2.2 : GroupAlg ℂ (Fin 2 → Equiv.Perm (Fin 3)))
        have hPt : ∀ p q, Pt p * Pt q = if p = q then Pt p else 0 := by
          intro p q
          by_cases hpq : p = q
          · rw [if_pos hpq, hpq]
            exact congrArg Subtype.val (hPci _ _).1
          · rw [if_neg hpq]
            have := horth3 p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 (by simpa using hpq)
            exact congrArg Subtype.val this
        have := scal_of (H := Equiv.Perm (Fin 3)) (fun π => (fun _ : Fin 2 => π)) Pt hPt
          (fun τ q => ((wp q.1 q.2.1 q.2.2 * Qp q.1 q.2.1 q.2.2 τ⁻¹ : ℤ) : ℂ) / 8) ?_
          (z : GroupAlg ℂ (Fin 2 → Equiv.Perm (Fin 3))) ?_ (a, b, c)
        · exact this
        · intro τ
          apply gext; intro σ
          rw [coeff_sum]
          simp only [coeff_smul, Pt, hco, Fintype.sum_prod_type]
          show (∑ h : Equiv.Perm (Fin 3), if (fun _ : Fin 2 => h) * τ * (fun _ : Fin 2 => h)⁻¹ = σ
            then (1 : ℂ) else 0) = _
          have hq := congrArg (fun t : ℤ => (t : ℂ)) (qp_span (τ 0) (τ 1) (σ 0) (σ 1))
          rw [← fin2_eta τ, ← fin2_eta σ] at hq
          push_cast at hq
          have hR : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
              ((wp a b c * Qp a b c τ⁻¹ : ℤ) : ℂ) / 8 * (((Qp a b c σ : ℤ) : ℂ) / 216)) =
              (1 / 1728) * ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
                ((wp a b c : ℤ) : ℂ) * ((Qp a b c τ⁻¹ : ℤ) : ℂ) * ((Qp a b c σ : ℤ) : ℂ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            push_cast; ring
          rw [hR, ← hq]
          ring
        · intro h x
          exact (mem_inv_iff _).mp z.2 h x
    · intro hn
      apply Subtype.ext
      apply gext; intro σ
      rw [hco, fin2_eta σ, qp_zero a b c hn]
      simp [coeff_zero]
  · rw [← hPsum]
    symm
    rw [Fintype.sum_equiv (finTwoArrowEquiv (Fin 3)) _ (fun p => ∑ j, P ![p.1, p.2] j)
      (fun idx => by show _ = ∑ j, P ![idx 0, idx 1] j; rw [← fin2_eta idx])]
    rw [Fintype.sum_prod_type]

theorem solution' : type_of% @OMA.S_mo_409525.main :=
  ⟨fun k n => part1 k n, fun k n m e hc ho hs => part2 k n m e hc ho hs,
    ⟨comm_n1, noncomm33⟩, part4⟩


end OMA.P409525

theorem OMA.solution : type_of% @OMA.S_mo_409525.main := OMA.P409525.solution'
