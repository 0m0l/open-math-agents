import OMAStatements.S_mo_325858

/-!
# Characterization of Groups Closed Under Line and Half-Line Supgroup Chains

We resolve MathOverflow question 325858 (posed by `ARG` in 2019, with clarification comments by
`YCor` and `ARG`) by proving that every group built from the trivial group by a finite chain of
line supgroup extensions (finite-index, infinite-line, or half-line Schreier coset graphs) is
polycyclic-by-finite. Equivalently, `InLineClass` coincides with `IsPolycyclicByFinite`, refuting
the existence of a non-polycyclic-by-finite group in `InLineClass`.

Along the way we establish:
* a subexponential commensurator normalization theorem for polycyclic-by-finite subgroups of
  finitely generated groups (via all-prime Graeffe root-squaring, Newton's identities, and
  trace-radical lattice stabilization);
* an elementary proof of Justin's linear-growth theorem (via Morse--Hedlund factor stabilization
  on shortlex-minimal geodesics and B. H. Neumann's coset-covering theorem);
* virtual-fiber rigidity for polycyclic-by-finite subgroups with linear-growth Schreier graphs
  and infinitely many double cosets (answering Question 1.7 of Azuelos, 2024, in the negative for
  all polycyclic-by-finite subgroups with linear coset growth);
* unconditional double-coset infinitude and virtual-fiber rigidity for all polycyclic-by-finite
  subgroups of infinite index whose Schreier graph admits a Lipschitz injection into `ℤ`,
  together with the exact characterization under unrestricted generating sets and sharpness
  witnesses for positive stabilizer Hirsch length, finite generation, and subexponential growth.
-/

namespace Mathoverflow325858

/-- The Schreier coset graph of `K ⧸ H` for a set `S ⊆ K`: vertices are left cosets, and two
distinct cosets are adjacent when one is the image of the other under some `s ∈ S`. -/
def schreierGraph {K : Type*} [Group K] (H : Subgroup K) (S : Set K) : SimpleGraph (K ⧸ H) :=
  SimpleGraph.fromRel fun x y => ∃ s ∈ S, y = s • x

/-- The infinite line: the graph on `ℤ` with `n ~ n + 1`. -/
def lineGraph : SimpleGraph ℤ := SimpleGraph.fromRel fun a b => b = a + 1

/-- The half-line: the graph on `ℕ` with `n ~ n + 1`. -/
def halfLineGraph : SimpleGraph ℕ := SimpleGraph.fromRel fun a b => b = a + 1

/-- For subgroups `H, K` of `Γ`, `K` is a line supgroup of `H`: `H < K`, both are finitely
generated, and for some finite generating set `S` of `K` the Schreier coset graph of
`K ⧸ H` is finite, an infinite line or a half-line. -/
def IsLineSupgroup {Γ : Type*} [Group Γ] (H K : Subgroup Γ) : Prop :=
  H < K ∧ Group.FG H ∧ Group.FG K ∧
    ∃ S : Set K, S.Finite ∧ Subgroup.closure S = ⊤ ∧
      (Finite (K ⧸ H.subgroupOf K) ∨
        Nonempty (schreierGraph (H.subgroupOf K) S ≃g lineGraph) ∨
        Nonempty (schreierGraph (H.subgroupOf K) S ≃g halfLineGraph))

/-- `Γ` is in the class: there is a finite chain `{1} = G₀ < G₁ < ⋯ < Gₙ = Γ` of subgroups of
`Γ` in which each `G_{i+1}` is a line supgroup of `G_i`. -/
def InLineClass (Γ : Type*) [Group Γ] : Prop :=
  ∃ n : ℕ, ∃ G : Fin (n + 1) → Subgroup Γ,
    G 0 = ⊥ ∧ G (Fin.last n) = ⊤ ∧ ∀ i : Fin n, IsLineSupgroup (G i.castSucc) (G i.succ)

/-- `Γ` is obtained from finite and cyclic groups by finitely many extensions: it has a subnormal
series `{1} = N₀ ⊲ N₁ ⊲ ⋯ ⊲ N_k = Γ` in which every factor `N_{i+1} / N_i` is finite or
cyclic. -/
def IsPolycyclicByFinite (Γ : Type*) [Group Γ] : Prop :=
  ∃ k : ℕ, ∃ N : Fin (k + 1) → Subgroup Γ,
    N 0 = ⊥ ∧ N (Fin.last k) = ⊤ ∧
    ∀ i : Fin k, N i.castSucc ≤ N i.succ ∧
      ((N i.castSucc).subgroupOf (N i.succ)).Normal ∧
      (Finite (N i.succ ⧸ (N i.castSucc).subgroupOf (N i.succ)) ∨
        ∃ g : N i.succ, ∀ x : N i.succ, ∃ m : ℤ,
          (QuotientGroup.mk (g ^ m) : N i.succ ⧸ (N i.castSucc).subgroupOf (N i.succ)) =
            QuotientGroup.mk x)

/-- Line supgroup relation allowing an arbitrary (not necessarily finite) generating set `S`. -/
def IsUnrestrictedLineSupgroup {Γ : Type*} [Group Γ] (H K : Subgroup Γ) : Prop :=
  H < K ∧ Group.FG H ∧ Group.FG K ∧
    ∃ S : Set K, Subgroup.closure S = ⊤ ∧
      (Finite (K ⧸ H.subgroupOf K) ∨
        Nonempty (schreierGraph (H.subgroupOf K) S ≃g lineGraph) ∨
        Nonempty (schreierGraph (H.subgroupOf K) S ≃g halfLineGraph))

/-- Finite chains of unrestricted line supgroups from `⊥` to `⊤`. -/
def InUnrestrictedLineClass (Γ : Type*) [Group Γ] : Prop :=
  ∃ n : ℕ, ∃ G : Fin (n + 1) → Subgroup Γ,
    G 0 = ⊥ ∧ G (Fin.last n) = ⊤ ∧
      ∀ i : Fin n, IsUnrestrictedLineSupgroup (G i.castSucc) (G i.succ)

/-- Two subgroups `H, L ≤ G` are commensurable if `H ⊓ L` has finite index in both `H` and `L`. -/
def IsCommensurable {G : Type*} [Group G] (H L : Subgroup G) : Prop :=
  Finite (H ⧸ (H ⊓ L).subgroupOf H) ∧ Finite (L ⧸ (H ⊓ L).subgroupOf L)

/-- A subgroup `H ≤ G` is commensurated in `G` if `H` is commensurable with every conjugate
`g H g⁻¹`. -/
def IsCommensurated {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  ∀ g : G, IsCommensurable H (H.map (MulAut.conj g).toMonoidHom)

/-- A subgroup `H ≤ G` is a virtual fiber subgroup if there exist finite-index subgroups
`K' ≤ G` and `H' ≤ H` with `H' ≤ K'`, `H'` normal in `K'`, and `K' ⧸ H'` infinite cyclic. -/
def IsVirtualFiber {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  ∃ K' H' : Subgroup G, H' ≤ H ∧ H' ≤ K' ∧
    Finite (G ⧸ K') ∧ Finite (H ⧸ H'.subgroupOf H) ∧
    ∃ _ : (H'.subgroupOf K').Normal,
      Nonempty ((K' ⧸ H'.subgroupOf K') ≃* Multiplicative ℤ)

/-- `G ⧸ H` has subexponential ball growth with respect to `T ⊆ G` if for every linear rate
`C ≥ 1` there is `n ≥ 1` such that every finite subset of the symmetrized `T`-ball of radius
`C * n` in `G ⧸ H` has cardinality strictly less than `2 ^ n`. -/
def HasSubexponentialCosetGrowth {G : Type*} [Group G] (H : Subgroup G) (T : Set G) : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ n : ℕ, 1 ≤ n ∧
    ∀ F : Finset (G ⧸ H),
      (∀ x ∈ F, ∃ w : List G, (∀ t ∈ w, t ∈ T ∨ t⁻¹ ∈ T) ∧
        w.length ≤ C * n ∧ x = QuotientGroup.mk w.prod) →
      F.card < 2 ^ n

/-- `G ⧸ H` has linear ball growth with respect to `T ⊆ G` if there is `M : ℕ` such that for all
`n ≥ 1`, every finite subset of the symmetrized `T`-ball of radius `n` in `G ⧸ H` has cardinality
at most `M * n`. -/
def HasLinearCosetGrowth {G : Type*} [Group G] (H : Subgroup G) (T : Set G) : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, 1 ≤ n →
    ∀ F : Finset (G ⧸ H),
      (∀ x ∈ F, ∃ w : List G, (∀ t ∈ w, t ∈ T ∨ t⁻¹ ∈ T) ∧
        w.length ≤ n ∧ x = QuotientGroup.mk w.prod) →
      F.card ≤ M * n

/-- `G ⧸ H` admits a Lipschitz embedding into `ℤ` with respect to `S ⊆ G` if there exist `c : ℕ`
and an injection `f : G ⧸ H → ℤ` displacing every coset by at most `c` under each `s ∈ S`. -/
def HasLipschitzZEmbedding {G : Type*} [Group G] (H : Subgroup G) (S : Set G) : Prop :=
  ∃ (c : ℕ) (f : G ⧸ H → ℤ), Function.Injective f ∧
    ∀ s ∈ S, ∀ x : G ⧸ H, |f (s • x) - f x| ≤ (c : ℤ)

/-- `H ≤ G` has infinitely many double cosets `H g H` in `G`, i.e. infinitely many left
`H`-orbits on `G ⧸ H`. -/
def HasInfiniteDoubleCosets {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  Infinite (MulAction.orbitRel.Quotient H (G ⧸ H))

/-- A polycyclic-by-finite group `Γ` has Hirsch length `h` if it admits a subnormal series from
`⊥` to `⊤` with finite or infinite-cyclic factors, of which precisely `h` are infinite. -/
def HasHirschLength (Γ : Type*) [Group Γ] (h : ℕ) : Prop :=
  ∃ (k : ℕ) (N : Fin (k + 1) → Subgroup Γ) (isInf : Finset (Fin k)),
    isInf.card = h ∧ N 0 = ⊥ ∧ N (Fin.last k) = ⊤ ∧
    ∀ i : Fin k, N i.castSucc ≤ N i.succ ∧
      ∃ _ : ((N i.castSucc).subgroupOf (N i.succ)).Normal,
        if i ∈ isInf then
          Nonempty ((N i.succ ⧸ (N i.castSucc).subgroupOf (N i.succ)) ≃* Multiplicative ℤ)
        else
          Finite (N i.succ ⧸ (N i.castSucc).subgroupOf (N i.succ))

open Additive Finset Function Matrix MulAut Multiplicative Polynomial QuotientGroup Subgroup
open Equiv (Perm addRight swap swap_apply_left swap_apply_right swap_apply_of_ne_of_ne
  symm_apply_apply apply_symm_apply coe_fn_mk)
open MulEquiv (ofBijective subgroupCongr)
open Quotient (liftOn' inductionOn' inductionOn₂' out out_eq mk'' sound' exact')

open scoped commutatorElement

noncomputable local instance (priority := 10) (p : Prop) : Decidable p := Classical.propDecidable p

private theorem qeq {G : Type*} [Group G] {N : Subgroup G} {a b : G} :
    (mk a : G ⧸ N) = mk b ↔ a⁻¹ * b ∈ N := QuotientGroup.eq

private theorem nm_map {A B : Type*} [Group A] [Group B] (e : A ≃* B)
    (N : Subgroup A) [hN : N.Normal] : (N.map e.toMonoidHom).Normal :=
  Subgroup.Normal.map hN e.toMonoidHom e.surjective

private theorem qo_m {G : Type*} [Group G] (H : Subgroup G) (x : G) :
    (out (mk x : G ⧸ H))⁻¹ * x ∈ H :=
  qeq.mp (out_eq (mk x : G ⧸ H))

private theorem lr_m {G : Type*} [Group G] {H : Subgroup G} {x y : G}
    (h : leftRel H x y) : x⁻¹ * y ∈ H :=
  leftRel_apply.mp h

private theorem lr_s {G : Type*} [Group G] {H K : Subgroup G} {x y : K}
    (h : leftRel (H.subgroupOf K) x y) : x.1⁻¹ * y.1 ∈ H :=
  show x⁻¹ * y ∈ H.subgroupOf K from leftRel_apply.mp h

private theorem i_fn {α : Type*} (hi : Infinite α) (hf : Finite α) : False := @not_finite α hi hf

private theorem nl_eqv {A B : Type*} [Group A] [Group B] (e : A ≃* B)
    [hA : Group.IsNilpotent A] : Group.IsNilpotent B := by
  rcases hA with ⟨c, hc⟩; refine ⟨c, ?_⟩
  have heq : ∀ i : ℕ,
      (Subgroup.upperCentralSeries A i).map e.toMonoidHom = Subgroup.upperCentralSeries B i := by
    intro i
    induction i with
    | zero =>
      rw [Subgroup.upperCentralSeries_zero, Subgroup.upperCentralSeries_zero, Subgroup.map_bot]
    | succ i ihi =>
      ext b
      rw [Subgroup.mem_map, Subgroup.mem_upperCentralSeries_succ_iff]; constructor
      · rintro ⟨a, ha, rfl⟩ y; rw [← ihi]
        have hay : a * e.symm y * a⁻¹ * (e.symm y)⁻¹ ∈ Subgroup.upperCentralSeries A i :=
          Subgroup.mem_upperCentralSeries_succ_iff.mp ha (e.symm y)
        refine ⟨a * e.symm y * a⁻¹ * (e.symm y)⁻¹, hay, ?_⟩
        change e (a * e.symm y * a⁻¹ * (e.symm y)⁻¹) = e a * y * (e a)⁻¹ * y⁻¹
        simp [map_mul, map_inv]
      · intro hb; refine ⟨e.symm b, Subgroup.mem_upperCentralSeries_succ_iff.mpr fun x => ?_,
          e.apply_symm_apply b⟩
        have h1 : b * e x * b⁻¹ * (e x)⁻¹ ∈
            (Subgroup.upperCentralSeries A i).map e.toMonoidHom := ihi.symm ▸ hb (e x)
        rcases h1 with ⟨u, hu, hue⟩
        have heq' : u = e.symm b * x * (e.symm b)⁻¹ * x⁻¹ := e.injective (by
          change e.toMonoidHom u = e (e.symm b * x * (e.symm b)⁻¹ * x⁻¹)
          rw [hue]; simp [map_mul, map_inv])
        change e.symm b * x * (e.symm b)⁻¹ * x⁻¹ ∈ Subgroup.upperCentralSeries A i; exact heq' ▸ hu
  rw [← heq c, hc]; ext b
  exact ⟨fun _ => trivial, fun _ => ⟨e.symm b, trivial, e.apply_symm_apply b⟩⟩

private theorem sup_dec {G : Type*} [Group G] {A B : Subgroup G}
    (hconj : ∀ a ∈ A, ∀ b ∈ B, b * a * b⁻¹ ∈ A) {g : G} (hg : g ∈ A ⊔ B) :
    ∃ a ∈ A, ∃ b ∈ B, g = a * b := by
  let P : Subgroup G :=
    { carrier := {x : G | ∃ a ∈ A, ∃ b ∈ B, x = a * b},
      one_mem' := ⟨1, A.one_mem, 1, B.one_mem, (one_mul 1).symm⟩,
      mul_mem' := fun {x y} ⟨a₁, ha₁, b₁, hb₁, h₁⟩ ⟨a₂, ha₂, b₂, hb₂, h₂⟩ =>
        ⟨a₁ * (b₁ * a₂ * b₁⁻¹), A.mul_mem ha₁ (hconj a₂ ha₂ b₁ hb₁),
          b₁ * b₂, B.mul_mem hb₁ hb₂, by rw [h₁, h₂]; group⟩,
      inv_mem' := fun {x} ⟨a, ha, b, hb, h⟩ =>
        ⟨b⁻¹ * a⁻¹ * (b⁻¹)⁻¹, hconj a⁻¹ (A.inv_mem ha) b⁻¹ (B.inv_mem hb),
          b⁻¹, B.inv_mem hb, by rw [h]; group⟩ }
  have hle : A ⊔ B ≤ P := sup_le (fun a ha => ⟨a, ha, 1, B.one_mem, (mul_one a).symm⟩)
    (fun b hb => ⟨1, A.one_mem, b, hb, (one_mul b).symm⟩)
  exact hle hg

private theorem f_twr {G : Type*} [Group G] {A B : Subgroup G} (_ : A ≤ B)
    [Finite (G ⧸ B)] [Finite (B ⧸ A.subgroupOf B)] : Finite (G ⧸ A) := by
  refine Finite.of_surjective (fun p : (G ⧸ B) × (B ⧸ A.subgroupOf B) =>
      (mk ((out p.1 : G) * (out p.2 : B).1) : G ⧸ A))
    (fun q => inductionOn' q fun x => ?_)
  have hr₁ : (out (mk x : G ⧸ B))⁻¹ * x ∈ B := qo_m B x
  let y : B := ⟨(out (mk x : G ⧸ B))⁻¹ * x, hr₁⟩
  have hr₂ : (out (mk y : B ⧸ A.subgroupOf B))⁻¹ * y ∈ A.subgroupOf B := qo_m (A.subgroupOf B) y
  refine ⟨(mk x, mk y), qeq.mpr ?_⟩
  have hr₂' : (out (mk y : B ⧸ A.subgroupOf B)).1⁻¹ * y.1 ∈ A := hr₂
  simpa [y, mul_assoc] using hr₂'

private theorem zass_swp {Γ : Type*} [Group Γ]
    {A₁ A₂ B₁ B₂ : Subgroup Γ} (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂)
    (hAN : (A₁.subgroupOf A₂).Normal) (hBN : (B₁.subgroupOf B₂).Normal)
    (hinf : Infinite ((A₁ ⊔ (A₂ ⊓ B₂) : Subgroup Γ) ⧸
      (A₁ ⊔ (A₂ ⊓ B₁)).subgroupOf (A₁ ⊔ (A₂ ⊓ B₂)))) :
    Infinite ((B₁ ⊔ (B₂ ⊓ A₂) : Subgroup Γ) ⧸ (B₁ ⊔ (B₂ ⊓ A₁)).subgroupOf (B₁ ⊔ (B₂ ⊓ A₂))) := by
  let U : Subgroup Γ := A₂ ⊓ B₂; let D : Subgroup Γ := (A₁ ⊓ B₂) ⊔ (A₂ ⊓ B₁)
  have hD₁ : D ≤ A₁ ⊔ (A₂ ⊓ B₁) := sup_le (le_trans inf_le_left le_sup_left) le_sup_right
  have hD₂ : D ≤ B₁ ⊔ (B₂ ⊓ A₁) :=
    sup_le (fun _ hg => mem_sup_right ⟨hg.2, hg.1⟩) (le_trans inf_le_right le_sup_left)
  have hsurj₁ : Surjective (fun q : U ⧸ D.subgroupOf U => liftOn' q
          (fun u => (mk ⟨u.1, mem_sup_right u.2⟩ :
            (A₁ ⊔ U : Subgroup Γ) ⧸ (A₁ ⊔ (A₂ ⊓ B₁)).subgroupOf (A₁ ⊔ U)))
          (fun _ _ hu => qeq.mpr (hD₁ (lr_s (H := D) (K := U) hu)))) := by
    intro q; refine inductionOn' q fun x => ?_
    rcases sup_dec (A := A₁) (B := U) (fun a ha u hu => hAN.conj_mem ⟨a, hA ha⟩ ha ⟨u, hu.1⟩) x.2
      with ⟨a, ha, u, hu, hxu⟩
    refine ⟨mk ⟨u, hu⟩, qeq.mpr ?_⟩
    change u⁻¹ * x.1 ∈ A₁ ⊔ (A₂ ⊓ B₁)
    have hc : u⁻¹ * a * (u⁻¹)⁻¹ ∈ A₁ := hAN.conj_mem ⟨a, hA ha⟩ ha ⟨u⁻¹, A₂.inv_mem hu.1⟩
    have hv : u⁻¹ * x.1 = u⁻¹ * a * (u⁻¹)⁻¹ := by rw [hxu]; group
    rw [hv]; exact mem_sup_left hc
  have _ : Infinite (U ⧸ D.subgroupOf U) := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    exact i_fn hinf (Finite.of_surjective _ hsurj₁)
  refine Infinite.of_injective (fun q : U ⧸ D.subgroupOf U => liftOn' q
        (fun u => (mk ⟨u.1, mem_sup_right ⟨u.2.2, u.2.1⟩⟩ :
          (B₁ ⊔ (B₂ ⊓ A₂) : Subgroup Γ) ⧸ (B₁ ⊔ (B₂ ⊓ A₁)).subgroupOf (B₁ ⊔ (B₂ ⊓ A₂))))
        (fun _ _ hu => qeq.mpr (hD₂ (lr_s (H := D) (K := U) hu)))) ?_
  intro q₁ q₂ hq; refine inductionOn₂' q₁ q₂ (fun u₁ u₂ hu => ?_) hq
  have hm : u₁.1⁻¹ * u₂.1 ∈ B₁ ⊔ (B₂ ⊓ A₁) :=
    show (⟨u₁.1, _⟩ : (B₁ ⊔ (B₂ ⊓ A₂) : Subgroup Γ))⁻¹ * ⟨u₂.1, _⟩ ∈ _ from qeq.mp hu
  rcases sup_dec (A := B₁) (B := B₂ ⊓ A₁) (fun b hb c hc => hBN.conj_mem ⟨b, hB hb⟩ hb ⟨c, hc.1⟩) hm
    with ⟨b, hb, c, hc, hbc⟩
  have huA : u₁.1⁻¹ * u₂.1 ∈ A₂ := (U.mul_mem (U.inv_mem u₁.2) u₂.2).1; have hbA : b ∈ A₂ := by
    have hv : b = (u₁.1⁻¹ * u₂.1) * c⁻¹ := by rw [hbc]; group
    rw [hv]; exact A₂.mul_mem huA (A₂.inv_mem (hA hc.2))
  apply qeq.mpr
  change u₁.1⁻¹ * u₂.1 ∈ D; rw [hbc]
  exact D.mul_mem (mem_sup_right ⟨hbA, hb⟩) (mem_sup_left ⟨hc.2, hc.1⟩)

private def IsZCyc (Q : Type*) [Group Q] : Prop := ∃ g : Q, ∀ x : Q, ∃ m : ℤ, g ^ m = x

private theorem zcyc_iff (Q : Type*) [Group Q] (hQ : IsZCyc Q) :
    Finite Q ∨ Nonempty (Q ≃* Multiplicative ℤ) := by
  rcases hQ with ⟨g, hg⟩; let φ : Multiplicative ℤ →* Q :=
    { toFun := fun m => g ^ toAdd m,
      map_one' := zpow_zero g, map_mul' := fun a b => _root_.zpow_add g (toAdd a) (toAdd b) }
  have hsurj : Surjective φ := fun x => by rcases hg x with ⟨m, hm⟩; exact ⟨ofAdd m, hm⟩
  by_cases hinj : Injective φ
  · exact Or.inr ⟨(ofBijective φ ⟨hinj, hsurj⟩).symm⟩
  · left
    have hex : ∃ n : ℕ, 0 < n ∧ g ^ (n : ℤ) = 1 := by
      unfold Injective at hinj
      simp only [not_forall] at hinj; rcases hinj with ⟨a, b, hab, hne⟩
      have hne' : toAdd a ≠ toAdd b := fun h => hne (toAdd.injective h)
      have hpow : g ^ (toAdd a - toAdd b) = 1 := by rw [_root_.zpow_sub, mul_inv_eq_one]; exact hab
      refine ⟨(toAdd a - toAdd b).natAbs, Int.natAbs_pos.mpr (sub_ne_zero.mpr hne'), ?_⟩
      rcases Int.natAbs_eq (toAdd a - toAdd b) with h | h
      · rw [← h]; exact hpow
      · have h' : ((toAdd a - toAdd b).natAbs : ℤ) = -(toAdd a - toAdd b) := by omega
        rw [h', _root_.zpow_neg, hpow, inv_one]
    rcases hex with ⟨n, hn, hgn⟩
    have hn0 : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hn)
    have hsurjFin : Surjective (fun r : Fin n => g ^ (r.1 : ℤ)) := fun x => by
      rcases hg x with ⟨m, hm⟩; have hmod0 : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m hn0
      have hmodlt : m % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos m (by omega)
      refine ⟨⟨(m % (n : ℤ)).toNat, by omega⟩, ?_⟩
      dsimp only
      have hcast : (((m % (n : ℤ)).toNat : ℕ) : ℤ) = m % (n : ℤ) := Int.toNat_of_nonneg hmod0
      rw [hcast, ← hm]
      have hdiv : m = (n : ℤ) * (m / (n : ℤ)) + m % (n : ℤ) := (Int.mul_ediv_add_emod m n).symm
      conv_rhs => rw [hdiv, _root_.zpow_add, _root_.zpow_mul, hgn, _root_.one_zpow, one_mul]
    exact Finite.of_surjective _ hsurjFin

private theorem sub_int (L : Subgroup (Multiplicative ℤ)) :
    L = ⊥ ∨ (Finite (Multiplicative ℤ ⧸ L) ∧ Nonempty (L ≃* Multiplicative ℤ)) := by
  by_cases hL : L = ⊥
  · exact Or.inl hL
  · right
    have hex : ∃ n : ℕ, 0 < n ∧ ofAdd (n : ℤ) ∈ L := by
      have hex' : ∃ x ∈ L, x ≠ 1 := by
        by_contra hall; apply hL
        ext x
        simp only [mem_bot]; refine ⟨fun hx => ?_, fun hx => hx.symm ▸ L.one_mem⟩
        by_contra hne; exact hall ⟨x, hx, hne⟩
      rcases hex' with ⟨x, hx, hne⟩; have hza : toAdd x ≠ 0 := fun h => hne (toAdd.injective h)
      refine ⟨(toAdd x).natAbs, Int.natAbs_pos.mpr hza, ?_⟩
      rcases Int.natAbs_eq (toAdd x) with h | h
      · rw [← h, ofAdd_toAdd]; exact hx
      · have h' : ((toAdd x).natAbs : ℤ) = -toAdd x := by omega
        rw [h', ofAdd_neg, ofAdd_toAdd]; exact L.inv_mem hx
    let d : ℕ := @Nat.find _ (Classical.decPred _) hex
    have hd_spec : 0 < d ∧ ofAdd (d : ℤ) ∈ L := @Nat.find_spec _ (Classical.decPred _) hex
    have hd_pos : 0 < d := hd_spec.1; have hd_mem : ofAdd (d : ℤ) ∈ L := hd_spec.2
    have hd0 : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
    have hd_dvd : ∀ x ∈ L, (d : ℤ) ∣ toAdd x := fun x hx => by
      let r : ℤ := toAdd x % (d : ℤ); have hr0 : 0 ≤ r := Int.emod_nonneg _ hd0
      have hrlt : r < (d : ℤ) := Int.emod_lt_of_pos _ (by omega); have hr_mem : ofAdd r ∈ L := by
        have hq : r = toAdd x - (d : ℤ) * (toAdd x / (d : ℤ)) := by
          have hdiv := Int.mul_ediv_add_emod (toAdd x) (d : ℤ)
          change (d : ℤ) * (toAdd x / (d : ℤ)) + r = toAdd x at hdiv; omega
        rw [hq, ofAdd_sub, ofAdd_toAdd]; refine L.mul_mem hx (L.inv_mem ?_)
        have hpow : ofAdd ((d : ℤ) * (toAdd x / (d : ℤ))) =
            (ofAdd (d : ℤ)) ^ (toAdd x / (d : ℤ)) := by
          rw [← ofAdd_zsmul, smul_eq_mul, mul_comm]
        rw [hpow]; exact L.zpow_mem hd_mem _
      by_cases hrz : r = 0
      · exact Int.dvd_of_emod_eq_zero hrz
      · have hlt : r.toNat < d := by omega
        have hpos : 0 < r.toNat := by omega
        have hcast : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr0
        have hmin := @Nat.find_min _ (Classical.decPred _) hex _ hlt
        exact False.elim (hmin ⟨hpos, hcast.symm ▸ hr_mem⟩)
    refine ⟨?_, ?_⟩
    · have hsurj : Surjective (fun r : Fin d => (mk (ofAdd (r.1 : ℤ)) : Multiplicative ℤ ⧸ L)) := by
        intro q; refine inductionOn' q fun x => ?_
        let r : ℤ := toAdd x % (d : ℤ); have hr0 : 0 ≤ r := Int.emod_nonneg _ hd0
        have hrlt : r < (d : ℤ) := Int.emod_lt_of_pos _ (by omega); refine ⟨⟨r.toNat, by omega⟩, ?_⟩
        dsimp only; have hcast : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr0; rw [hcast]
        change mk (ofAdd r) = mk x; rw [QuotientGroup.eq]; change (ofAdd r)⁻¹ * x ∈ L
        have heq : (ofAdd r)⁻¹ * x = (ofAdd (d : ℤ)) ^ (toAdd x / (d : ℤ)) := by
          apply toAdd.injective
          simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_zpow, smul_eq_mul]
          have hdiv := Int.mul_ediv_add_emod (toAdd x) (d : ℤ)
          change (d : ℤ) * (toAdd x / (d : ℤ)) + r = toAdd x at hdiv; linarith
        rw [heq]; exact L.zpow_mem hd_mem _
      exact Finite.of_surjective _ hsurj
    · refine ⟨{
        toFun := fun x => ofAdd (toAdd x.1 / (d : ℤ))
        invFun := fun m => ⟨(ofAdd (d : ℤ)) ^ toAdd m, L.zpow_mem hd_mem _⟩
        left_inv := fun x => by
          rcases hd_dvd x.1 x.2 with ⟨k, hk⟩; apply Subtype.ext
          apply toAdd.injective
          change (toAdd x.1 / (d : ℤ)) * (d : ℤ) = toAdd x.1
          rw [hk, Int.mul_ediv_cancel_left _ hd0, mul_comm]
        right_inv := fun m => by
          apply toAdd.injective
          change (toAdd m * (d : ℤ)) / (d : ℤ) = toAdd m; rw [Int.mul_ediv_cancel _ hd0]
        map_mul' := fun x y => by
          rcases hd_dvd x.1 x.2 with ⟨kx, hkx⟩; rcases hd_dvd y.1 y.2 with ⟨ky, hky⟩
          apply toAdd.injective
          change (toAdd x.1 + toAdd y.1) / (d : ℤ) = toAdd x.1 / (d : ℤ) + toAdd y.1 / (d : ℤ)
          rw [hkx, hky, ← mul_add, Int.mul_ediv_cancel_left _ hd0,
            Int.mul_ediv_cancel_left _ hd0, Int.mul_ediv_cancel_left _ hd0] }⟩

private theorem int_tf {x : Multiplicative ℤ} {n : ℕ} (hn : 0 < n) (hx : x ^ n = 1) : x = 1 := by
  apply toAdd.injective
  have h : (n : ℤ) * toAdd x = 0 := by have h1 := congrArg toAdd hx; simpa using h1
  rcases mul_eq_zero.mp h with h0 | h0
  · omega
  · exact h0

private theorem quot_int (N : Subgroup (Multiplicative ℤ)) [N.Normal] :
    Finite (Multiplicative ℤ ⧸ N) ∨ Nonempty ((Multiplicative ℤ ⧸ N) ≃* Multiplicative ℤ) := by
  rcases sub_int N with rfl | ⟨hfin, _⟩
  · exact Or.inr ⟨QuotientGroup.quotientBot⟩
  · exact Or.inl hfin

private theorem hl_pbf {Γ : Type*} [Group Γ]
    (hΓ : IsPolycyclicByFinite Γ) : ∃ h : ℕ, HasHirschLength Γ h := by
  rcases hΓ with ⟨k, N, h0, hlast, hstep⟩
  have hfac : ∀ i : Fin k, let _ : ((N i.castSucc).subgroupOf (N i.succ)).Normal := (hstep i).2.1
      Finite (N i.succ ⧸ (N i.castSucc).subgroupOf (N i.succ)) ∨
        Nonempty ((N i.succ ⧸ (N i.castSucc).subgroupOf (N i.succ)) ≃* Multiplicative ℤ) := by
    intro i; let _ : ((N i.castSucc).subgroupOf (N i.succ)).Normal := (hstep i).2.1
    rcases (hstep i).2.2 with hfin | ⟨g, hg⟩
    · exact Or.inl hfin
    · refine zcyc_iff _ ⟨mk g, fun q => ?_⟩
      refine inductionOn' q fun x => ?_
      rcases hg x with ⟨m, hm⟩; exact ⟨m, by rw [← mk_zpow, hm]⟩
  let isInf : Finset (Fin k) := univ.filter fun i =>
    let _ : ((N i.castSucc).subgroupOf (N i.succ)).Normal := (hstep i).2.1
    Nonempty ((N i.succ ⧸ (N i.castSucc).subgroupOf (N i.succ)) ≃* Multiplicative ℤ)
  refine ⟨isInf.card, k, N, isInf, rfl, h0, hlast, fun i => ?_⟩
  let hn : ((N i.castSucc).subgroupOf (N i.succ)).Normal := (hstep i).2.1
  refine ⟨(hstep i).1, hn, ?_⟩
  by_cases hi : i ∈ isInf
  · rw [if_pos hi]; exact (mem_filter.mp hi).2
  · rw [if_neg hi]; rcases hfac i with hfin | hinf
    · exact hfin
    · exact False.elim (hi (mem_filter.mpr ⟨mem_univ i, hinf⟩))

private theorem pbf_of_hl {Γ : Type*} [Group Γ] {h : ℕ}
    (hΓ : HasHirschLength Γ h) : IsPolycyclicByFinite Γ := by
  rcases hΓ with ⟨k, N, isInf, _, h0, hlast, hstep⟩; refine ⟨k, N, h0, hlast, fun i => ?_⟩
  rcases hstep i with ⟨hle, hn, hfi⟩; refine ⟨hle, hn, ?_⟩
  by_cases hi : i ∈ isInf
  · rw [if_pos hi] at hfi; rcases hfi with ⟨e⟩; right
    rcases mk_surjective (e.symm (ofAdd 1)) with ⟨g, hg⟩
    refine ⟨g, fun x => ⟨toAdd (e (mk x)), ?_⟩⟩
    rw [mk_zpow, hg, ← map_zpow]; apply e.injective
    rw [e.apply_symm_apply]; apply toAdd.injective
    simp
  · rw [if_neg hi] at hfi; exact Or.inl hfi

private theorem pbf_fin (Γ : Type*) [Group Γ] [Finite Γ] : HasHirschLength Γ 0 := by
  refine ⟨1, ![⊥, ⊤], ∅, rfl, rfl, rfl, fun i => ?_⟩
  have hi : i = 0 := Fin.eq_zero i; subst hi
  have hn : ((⊥ : Subgroup Γ).subgroupOf ⊤).Normal := Subgroup.normal_subgroupOf
  exact ⟨bot_le, hn, Quotient.finite _⟩

private theorem hl_int : HasHirschLength (Multiplicative ℤ) 1 := by
  refine ⟨1, ![⊥, ⊤], {0}, rfl, rfl, rfl, fun i => ?_⟩
  have hi : i = 0 := Fin.eq_zero i; subst hi
  have hnorm : ((⊥ : Subgroup (Multiplicative ℤ)).subgroupOf ⊤).Normal := Subgroup.normal_subgroupOf
  refine ⟨bot_le, hnorm, ?_⟩
  rw [if_pos (mem_singleton_self _)]
  have hbot : (⊥ : Subgroup (Multiplicative ℤ)).subgroupOf ⊤ = ⊥ := by ext x; simp
  refine ⟨(QuotientGroup.congr (⊥ : Subgroup (⊤ : Subgroup (Multiplicative ℤ)))
    ((⊥ : Subgroup (Multiplicative ℤ)).subgroupOf ⊤) (MulEquiv.refl _)
    (by simp [hbot])).symm.trans (QuotientGroup.quotientBot.trans topEquiv)⟩

private theorem hl_cg {Γ Δ : Type*} [Group Γ] [Group Δ] (e : Γ ≃* Δ) {h : ℕ}
    (hΓ : HasHirschLength Γ h) : HasHirschLength Δ h := by
  rcases hΓ with ⟨k, N, isInf, hcard, h0, hlast, hstep⟩
  refine ⟨k, fun j => (N j).map e.toMonoidHom, isInf, hcard, ?_, ?_, fun i => ?_⟩
  · change (N 0).map e.toMonoidHom = ⊥; rw [h0, Subgroup.map_bot]
  · change (N (Fin.last k)).map e.toMonoidHom = ⊤; rw [hlast]; ext y
    exact ⟨fun _ => mem_top y, fun _ => ⟨e.symm y, mem_top _, e.apply_symm_apply y⟩⟩
  · rcases hstep i with ⟨hle₀, hn1, hfi⟩
    have hle : (N i.castSucc).map e.toMonoidHom ≤ (N i.succ).map e.toMonoidHom := map_mono hle₀
    let f : N i.succ ≃* (N i.succ).map e.toMonoidHom := e.subgroupMap (N i.succ)
    have hmap : ((N i.castSucc).subgroupOf (N i.succ)).map f.toMonoidHom =
        ((N i.castSucc).map e.toMonoidHom).subgroupOf ((N i.succ).map e.toMonoidHom) := by
      ext y
      simp only [Subgroup.mem_map, mem_subgroupOf]; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x.1, hx, rfl⟩
      · rintro ⟨g, hg, hge⟩; have hgs : g ∈ N i.succ := hle₀ hg
        refine ⟨⟨g, hgs⟩, hg, Subtype.ext hge⟩
    have hn2 : (((N i.castSucc).map e.toMonoidHom).subgroupOf
        ((N i.succ).map e.toMonoidHom)).Normal := by
      rw [← hmap]; exact nm_map f _
    let qe : (N i.succ ⧸ (N i.castSucc).subgroupOf (N i.succ)) ≃* ((N i.succ).map e.toMonoidHom ⧸
          ((N i.castSucc).map e.toMonoidHom).subgroupOf ((N i.succ).map e.toMonoidHom)) :=
      QuotientGroup.congr _ _ f hmap
    refine ⟨hle, hn2, ?_⟩
    by_cases hi : i ∈ isInf
    · rw [if_pos hi] at hfi ⊢; rcases hfi with ⟨ei⟩; exact ⟨qe.symm.trans ei⟩
    · rw [if_neg hi] at hfi ⊢; exact Finite.of_equiv _ qe.toEquiv

private theorem pbf_cg {Γ Δ : Type*} [Group Γ] [Group Δ] (e : Γ ≃* Δ)
    (hΓ : IsPolycyclicByFinite Γ) : IsPolycyclicByFinite Δ := by
  rcases hl_pbf hΓ with ⟨h, hh⟩; exact pbf_of_hl (hl_cg e hh)

private theorem hl_sub {Γ : Type*} [Group Γ] {h : ℕ} (hΓ : HasHirschLength Γ h) (L : Subgroup Γ) :
    ∃ h' : ℕ, h' ≤ h ∧ HasHirschLength L h' ∧ (h' = h → Finite (Γ ⧸ L)) := by
  rcases hΓ with ⟨k, N, isInf, hcard, h0, hlast, hstep⟩
  let M : Fin (k + 1) → Subgroup L := fun j => (N j).subgroupOf L
  have hMnorm : ∀ i : Fin k, ((M i.castSucc).subgroupOf (M i.succ)).Normal := fun i =>
    ⟨fun x hx g => (hstep i).2.fst.conj_mem ⟨x.1.1, x.2⟩ hx ⟨g.1.1, g.2⟩⟩
  have hMstep : ∀ i : Fin k, M i.castSucc ≤ M i.succ ∧ (let _ := hMnorm i
       Finite (M i.succ ⧸ (M i.castSucc).subgroupOf (M i.succ)) ∨ (i ∈ isInf ∧
          Nonempty ((M i.succ ⧸ (M i.castSucc).subgroupOf (M i.succ)) ≃* Multiplicative ℤ) ∧
          Finite (N i.succ ⧸ (N i.castSucc ⊔ (N i.succ ⊓ L)).subgroupOf (N i.succ)))) := by
    intro i; rcases hstep i with ⟨hle₀, hnA, hfi⟩
    have hle : M i.castSucc ≤ M i.succ := fun _ hx => hle₀ hx
    let _ : ((M i.castSucc).subgroupOf (M i.succ)).Normal := hMnorm i
    let φ : (M i.succ ⧸ (M i.castSucc).subgroupOf (M i.succ)) →*
        (N i.succ ⧸ (N i.castSucc).subgroupOf (N i.succ)) :=
      lift _ ((mk' _).comp
          { toFun := fun x => ⟨x.1.1, x.2⟩
            map_one' := rfl, map_mul' := fun _ _ => rfl })
        (fun _ hx => (eq_one_iff _).mpr hx)
    have hφinj : Injective φ := by
      intro q₁ q₂ hq; refine inductionOn₂' q₁ q₂ (fun x y hxy => ?_) hq
      have hxy' : (mk (⟨x.1.1, x.2⟩ : N i.succ) : N i.succ ⧸ (N i.castSucc).subgroupOf (N i.succ)) =
          mk ⟨y.1.1, y.2⟩ := hxy
      have hm : (⟨x.1.1, x.2⟩ : N i.succ)⁻¹ * ⟨y.1.1, y.2⟩ ∈
          (N i.castSucc).subgroupOf (N i.succ) := qeq.mp hxy'
      exact qeq.mpr hm
    refine ⟨hle, ?_⟩
    by_cases hi : i ∈ isInf
    · rw [if_pos hi] at hfi; rcases hfi with ⟨e⟩; let ψ := e.toMonoidHom.comp φ
      have hψinj : Injective ψ := e.injective.comp hφinj
      rcases sub_int ψ.range with hbot | ⟨hfinQ, ⟨eR⟩⟩
      · left
        have _ : Subsingleton (M i.succ ⧸ (M i.castSucc).subgroupOf (M i.succ)) :=
          ⟨fun a b => hψinj (by
            have ha : ψ a = 1 := mem_bot.mp (hbot ▸ ⟨a, rfl⟩)
            have hb : ψ b = 1 := mem_bot.mp (hbot ▸ ⟨b, rfl⟩); rw [ha, hb])⟩
        exact Finite.of_subsingleton
      · right
        let Ksub : Subgroup (N i.succ) := (N i.castSucc ⊔ (N i.succ ⊓ L)).subgroupOf (N i.succ)
        have hsurj : Surjective (fun q : Multiplicative ℤ ⧸ ψ.range => liftOn' q
                (fun z => (mk (out (e.symm z)) : N i.succ ⧸ Ksub))
                (fun z₁ z₂ hz => by
                  rcases lr_m hz with ⟨u, hu⟩; refine inductionOn' u (fun m hm => ?_) hu
                  apply qeq.mpr
                  let a₁ : N i.succ := out (e.symm z₁); let a₂ : N i.succ := out (e.symm z₂)
                  have ha₁ : (mk a₁ :
                      N i.succ ⧸ (N i.castSucc).subgroupOf (N i.succ)) = e.symm z₁ :=
                    out_eq (e.symm z₁)
                  have ha₂ : (mk a₂ :
                      N i.succ ⧸ (N i.castSucc).subgroupOf (N i.succ)) = e.symm z₂ :=
                    out_eq (e.symm z₂)
                  have heq : (mk (a₁⁻¹ * a₂) : N i.succ ⧸ (N i.castSucc).subgroupOf (N i.succ)) =
                      mk (⟨m.1.1, m.2⟩ : N i.succ) := e.injective (by
                    rw [mk_mul, mk_inv, ha₁, ha₂,
                      map_mul, map_inv, e.apply_symm_apply, e.apply_symm_apply, ← hm]
                    rfl)
                  have hrel : (⟨m.1.1, m.2⟩ : N i.succ)⁻¹ * (a₁⁻¹ * a₂) ∈
                      (N i.castSucc).subgroupOf (N i.succ) := qeq.mp heq.symm
                  have hv : a₁.1⁻¹ * a₂.1 = m.1.1 * (m.1.1⁻¹ * (a₁.1⁻¹ * a₂.1)) := by group
                  change a₁.1⁻¹ * a₂.1 ∈ N i.castSucc ⊔ (N i.succ ⊓ L); rw [hv]
                  exact (N i.castSucc ⊔ (N i.succ ⊓ L)).mul_mem
                    (mem_sup_right ⟨m.2, m.1.2⟩) (mem_sup_left hrel))) := by
          intro q; refine inductionOn' q fun x => ?_
          refine ⟨mk (e (mk x)), ?_⟩
          dsimp only [Quotient.liftOn'_mk'']; rw [e.symm_apply_apply]
          have hout : (mk (out (mk x : N i.succ ⧸ (N i.castSucc).subgroupOf (N i.succ))) :
              N i.succ ⧸ (N i.castSucc).subgroupOf (N i.succ)) = mk x :=
            out_eq _
          have hrel : _ ∈ (N i.castSucc).subgroupOf (N i.succ) := qeq.mp hout
          exact qeq.mpr (mem_sup_left hrel)
        exact ⟨hi, ⟨(ofBijective ψ.rangeRestrict
          ⟨fun _ _ h => hψinj (congrArg Subtype.val h), ψ.rangeRestrict_surjective⟩).trans eR⟩,
          Finite.of_surjective _ hsurj⟩
    · rw [if_neg hi] at hfi; exact Or.inl (Finite.of_injective φ hφinj)
  let isInf' : Finset (Fin k) := isInf.filter fun i => let _ := hMnorm i
    Nonempty ((M i.succ ⧸ (M i.castSucc).subgroupOf (M i.succ)) ≃* Multiplicative ℤ)
  have hle_card : isInf'.card ≤ h := hcard ▸ card_filter_le _ _
  refine ⟨isInf'.card, hle_card, ⟨k, M, isInf', rfl, ?_, ?_, fun i => ?_⟩, fun heq => ?_⟩
  · ext x; simp [M, h0]
  · ext x; simp [M, hlast]
  · let _ := hMnorm i; refine ⟨(hMstep i).1, hMnorm i, ?_⟩
    by_cases hi : i ∈ isInf'
    · rw [if_pos hi]; exact (mem_filter.mp hi).2
    · rw [if_neg hi]; rcases (hMstep i).2 with hfin | ⟨h1, h2, _⟩
      · exact hfin
      · exact False.elim (hi (mem_filter.mpr ⟨h1, h2⟩))
  · have hset : isInf' = isInf := Finset.eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    have hstF : ∀ j : Fin (k + 1), Finite (N j ⧸ L.subgroupOf (N j)) := by
      intro j; refine Fin.induction ?_ (fun i ih => ?_) j
      · have _ : Subsingleton (N 0) := ⟨fun a b => Subtype.ext (by
            have ha : a.1 = 1 := mem_bot.mp (h0 ▸ a.2); have hb : b.1 = 1 := mem_bot.mp (h0 ▸ b.2)
            rw [ha, hb])⟩
        exact Quotient.finite _
      · rcases hstep i with ⟨hle₀, hnA, hfi⟩
        let Bsub : Subgroup (N i.succ) := (N i.castSucc ⊔ (N i.succ ⊓ L)).subgroupOf (N i.succ)
        have hQfin : Finite (N i.succ ⧸ Bsub) := by
          by_cases hi : i ∈ isInf
          · have hi' : i ∈ isInf' := hset.symm ▸ hi; let _ := hMnorm i
            rcases (hMstep i).2 with hfin | ⟨_, _, hqf⟩
            · rcases (mem_filter.mp hi').2 with ⟨eM⟩
              have hfZ : Finite (Multiplicative ℤ) := Finite.of_equiv _ eM.toEquiv
              exact False.elim (not_finite (Multiplicative ℤ))
            · exact hqf
          · rw [if_neg hi] at hfi
            refine Finite.of_surjective (fun q : N i.succ ⧸ (N i.castSucc).subgroupOf (N i.succ) =>
                liftOn' q (fun x => (mk x : N i.succ ⧸ Bsub))
                  (fun _ _ hxy => qeq.mpr (mem_sup_left (lr_s hxy))))
              (fun q => inductionOn' q fun x => ⟨mk x, rfl⟩)
        have hBfin : Finite (Bsub ⧸ (L.subgroupOf (N i.succ)).subgroupOf Bsub) := by
          have hconj : ∀ a ∈ N i.castSucc, ∀ b ∈ N i.succ ⊓ L, b * a * b⁻¹ ∈ N i.castSucc :=
            fun a ha b hb => hnA.conj_mem ⟨a, hle₀ ha⟩ ha ⟨b, hb.1⟩
          refine Finite.of_surjective (fun q : N i.castSucc ⧸ L.subgroupOf (N i.castSucc) =>
              liftOn' q (fun a => (mk ⟨⟨a.1, hle₀ a.2⟩, mem_sup_left a.2⟩ :
                  Bsub ⧸ (L.subgroupOf (N i.succ)).subgroupOf Bsub))
                (fun _ _ hxy => qeq.mpr (lr_s (H := L) (K := N i.castSucc) hxy)))
            (fun q => inductionOn' q fun x => by
              rcases sup_dec hconj x.2 with ⟨a, ha, b, hb, hab⟩; refine ⟨mk ⟨a, ha⟩, qeq.mpr ?_⟩
              change a⁻¹ * x.1.1 ∈ L; have hab' : x.1.1 = a * b := hab
              have hv : a⁻¹ * x.1.1 = b := by rw [hab']; group
              rw [hv]; exact hb.2)
        exact f_twr (B := Bsub) (fun x hx => mem_sup_right ⟨x.2, hx⟩)
    have _ := hstF (Fin.last k)
    exact Finite.of_surjective (fun q : N (Fin.last k) ⧸ L.subgroupOf (N (Fin.last k)) =>
        liftOn' q (fun x => (mk x.1 : Γ ⧸ L)) (fun _ _ hxy => qeq.mpr (lr_s hxy)))
      (fun q => inductionOn' q fun g => ⟨mk ⟨g, hlast.symm ▸ mem_top g⟩, rfl⟩)

private theorem pbf_sub {Γ : Type*} [Group Γ]
    (hΓ : IsPolycyclicByFinite Γ) (L : Subgroup Γ) : IsPolycyclicByFinite L := by
  rcases hl_pbf hΓ with ⟨h, hh⟩; rcases hl_sub hh L with ⟨_, _, hL, _⟩; exact pbf_of_hl hL

private theorem subq_int {Γ : Type*} [Group Γ]
    {B₁ B₂ C₁ C₂ : Subgroup Γ} (hB : B₁ ≤ B₂) [hBN : (B₁.subgroupOf B₂).Normal]
    (hinf : Infinite ((B₁ ⊔ (B₂ ⊓ C₂) : Subgroup Γ) ⧸ (B₁ ⊔ (B₂ ⊓ C₁)).subgroupOf (B₁ ⊔ (B₂ ⊓ C₂))))
    (hfac : Finite (B₂ ⧸ B₁.subgroupOf B₂) ∨
      Nonempty ((B₂ ⧸ B₁.subgroupOf B₂) ≃* Multiplicative ℤ)) :
    Nonempty ((B₂ ⧸ B₁.subgroupOf B₂) ≃* Multiplicative ℤ) ∧
      Finite (B₂ ⧸ (B₁ ⊔ (B₂ ⊓ C₂)).subgroupOf B₂) ∧
      Infinite (B₂ ⧸ (B₁ ⊔ (B₂ ⊓ C₁)).subgroupOf B₂) := by
  let _ := hBN; let Q := B₂ ⧸ B₁.subgroupOf B₂; let π := mk' (B₁.subgroupOf B₂)
  have hle₁ : B₁ ⊔ (B₂ ⊓ C₁) ≤ B₂ := sup_le hB inf_le_left
  have hle₂ : B₁ ⊔ (B₂ ⊓ C₂) ≤ B₂ := sup_le hB inf_le_left
  let S₁ : Subgroup Q := ((B₁ ⊔ (B₂ ⊓ C₁)).subgroupOf B₂).map π
  let S₂ : Subgroup Q := ((B₁ ⊔ (B₂ ⊓ C₂)).subgroupOf B₂).map π
  have hinjS : Injective (fun q : (B₁ ⊔ (B₂ ⊓ C₂) : Subgroup Γ) ⧸
          (B₁ ⊔ (B₂ ⊓ C₁)).subgroupOf (B₁ ⊔ (B₂ ⊓ C₂)) =>
        liftOn' q
          (fun x => (mk ⟨π ⟨x.1, hle₂ x.2⟩, ⟨⟨x.1, hle₂ x.2⟩, x.2, rfl⟩⟩ : S₂ ⧸ S₁.subgroupOf S₂))
          (fun x y hxy => by
            have hm : x.1⁻¹ * y.1 ∈ B₁ ⊔ (B₂ ⊓ C₁) := lr_s hxy
            exact qeq.mpr ⟨⟨x.1⁻¹ * y.1, hle₁ hm⟩, hm, rfl⟩)) := by
    intro q₁ q₂ hq; refine inductionOn₂' q₁ q₂ (fun x y hxy => ?_) hq
    have hm : π ⟨x.1⁻¹ * y.1, hle₂ (Subgroup.mul_mem _ (Subgroup.inv_mem _ x.2) y.2)⟩ ∈ S₁ :=
      qeq.mp hxy
    rcases hm with ⟨z, hz, hzeq⟩
    have hzeq' : (mk z : Q) = mk ⟨x.1⁻¹ * y.1,
      hle₂ (Subgroup.mul_mem _ (Subgroup.inv_mem _ x.2) y.2)⟩ := hzeq
    have hr : z.1⁻¹ * (x.1⁻¹ * y.1) ∈ B₁ := show z⁻¹ * _ ∈ B₁.subgroupOf B₂ from qeq.mp hzeq'
    apply qeq.mpr
    change x.1⁻¹ * y.1 ∈ B₁ ⊔ (B₂ ⊓ C₁)
    have hv : x.1⁻¹ * y.1 = z.1 * (z.1⁻¹ * (x.1⁻¹ * y.1)) := by group
    rw [hv]; exact (B₁ ⊔ (B₂ ⊓ C₁)).mul_mem hz (mem_sup_left hr)
  have hinfS : Infinite (S₂ ⧸ S₁.subgroupOf S₂) := Infinite.of_injective _ hinjS
  cases hfac with
  | inl hfinQ =>
    exact False.elim (i_fn hinfS (Quotient.finite _))
  | inr heQ =>
    rcases heQ with ⟨eQ⟩; have hS₂ne : S₂.map eQ.toMonoidHom ≠ ⊥ := by
      intro hbot; have _ : Subsingleton S₂ := ⟨fun a b => Subtype.ext (eQ.injective (by
        have ha : eQ a.1 = 1 := mem_bot.mp (hbot ▸ ⟨a.1, a.2, rfl⟩)
        have hb : eQ b.1 = 1 := mem_bot.mp (hbot ▸ ⟨b.1, b.2, rfl⟩); rw [ha, hb]))⟩
      exact i_fn hinfS (Quotient.finite _)
    have hS₁bot : S₁.map eQ.toMonoidHom = ⊥ := by
      rcases sub_int (S₁.map eQ.toMonoidHom) with hbot | ⟨_, _⟩
      · exact hbot
      · exfalso
        refine i_fn hinfS (Finite.of_injective (fun q : S₂ ⧸ S₁.subgroupOf S₂ => liftOn' q
              (fun x => (mk (eQ x.1) : Multiplicative ℤ ⧸ S₁.map eQ.toMonoidHom))
              (fun x y hxy => qeq.mpr ⟨x.1⁻¹ * y.1, lr_s hxy, by simp [map_mul, map_inv]⟩)) ?_)
        intro q₁ q₂ hq; refine inductionOn₂' q₁ q₂ (fun x y hxy => ?_) hq
        rcases qeq.mp hxy with ⟨w, hw, hweq⟩
        have hw' : w = x.1⁻¹ * y.1 := eQ.injective (by simpa [map_mul, map_inv] using hweq)
        exact qeq.mpr (show x.1⁻¹ * y.1 ∈ S₁ from hw' ▸ hw)
    rcases sub_int (S₂.map eQ.toMonoidHom) with hbot | ⟨_, _⟩
    · exact False.elim (hS₂ne hbot)
    · refine ⟨⟨eQ⟩, ?_, ?_⟩
      · refine Finite.of_surjective (fun q : Multiplicative ℤ ⧸ S₂.map eQ.toMonoidHom => liftOn' q
              (fun z => (mk (out (eQ.symm z)) : B₂ ⧸ (B₁ ⊔ (B₂ ⊓ C₂)).subgroupOf B₂))
              (fun z₁ z₂ hz => by
                rcases lr_m (H := S₂.map eQ.toMonoidHom) hz with ⟨_, ⟨m, hm, rfl⟩, hw⟩
                let a₁ : B₂ := out (eQ.symm z₁); let a₂ : B₂ := out (eQ.symm z₂)
                have ha₁ : π a₁ = eQ.symm z₁ := out_eq (eQ.symm z₁)
                have ha₂ : π a₂ = eQ.symm z₂ := out_eq (eQ.symm z₂)
                have hw' : eQ (π m) = z₁⁻¹ * z₂ := hw
                have hπ : π (a₁⁻¹ * a₂) = π m := eQ.injective (by
                  rw [map_mul, map_inv, ha₁, ha₂, map_mul, map_inv,
                    eQ.apply_symm_apply, eQ.apply_symm_apply, hw'])
                have hr : m.1⁻¹ * (a₁.1⁻¹ * a₂.1) ∈ B₁ :=
                  show m⁻¹ * (a₁⁻¹ * a₂) ∈ B₁.subgroupOf B₂ from qeq.mp hπ.symm
                apply qeq.mpr
                change a₁.1⁻¹ * a₂.1 ∈ B₁ ⊔ (B₂ ⊓ C₂)
                have hv : a₁.1⁻¹ * a₂.1 = m.1 * (m.1⁻¹ * (a₁.1⁻¹ * a₂.1)) := by group
                rw [hv]; exact (B₁ ⊔ (B₂ ⊓ C₂)).mul_mem hm (mem_sup_left hr)))
          (fun q => inductionOn' q fun x => by
            refine ⟨mk (eQ (π x)), ?_⟩
            dsimp only [Quotient.liftOn'_mk'']; rw [eQ.symm_apply_apply]
            have ho : (out (π x))⁻¹ * x ∈ B₁.subgroupOf B₂ := qo_m _ x
            exact qeq.mpr (mem_sup_left ho))
      · refine Infinite.of_surjective (fun q : B₂ ⧸ (B₁ ⊔ (B₂ ⊓ C₁)).subgroupOf B₂ =>
            liftOn' q (fun x => eQ (π x)) (fun x y hxy => by
                have hm : eQ (π (x⁻¹ * y)) ∈ S₁.map eQ.toMonoidHom :=
                  ⟨π (x⁻¹ * y), ⟨x⁻¹ * y, lr_s (H := B₁ ⊔ (B₂ ⊓ C₁)) (K := B₂) hxy, rfl⟩, rfl⟩
                have h0 : eQ (π (x⁻¹ * y)) = 1 := mem_bot.mp (hS₁bot ▸ hm)
                have h1 : (eQ (π x))⁻¹ * eQ (π y) = 1 := by simpa [map_mul, map_inv] using h0
                exact inv_mul_eq_one.mp h1))
          (fun z => by
            rcases mk_surjective (eQ.symm z) with ⟨x, hx⟩; refine ⟨mk x, ?_⟩
            dsimp only [Quotient.liftOn'_mk'']; change eQ (mk x) = z; rw [hx, eQ.apply_symm_apply])

private theorem hl_uq {Γ : Type*} [Group Γ] {h₁ h₂ : ℕ}
    (hΓ₁ : HasHirschLength Γ h₁) (hΓ₂ : HasHirschLength Γ h₂) : h₁ = h₂ := by
  have hle : ∀ {a b : ℕ}, HasHirschLength Γ a → HasHirschLength Γ b → a ≤ b := by
    intro a b ha hb; rcases ha with ⟨k, N, isInfA, hcardA, h0A, hlastA, hstepA⟩
    rcases hb with ⟨l, M, isInfB, hcardB, h0B, hlastB, hstepB⟩
    let isPair : Finset (Fin k × Fin l) := univ.filter fun p =>
      Infinite ((N p.1.castSucc ⊔ (N p.1.succ ⊓ M p.2.succ) : Subgroup Γ) ⧸
        (N p.1.castSucc ⊔ (N p.1.succ ⊓ M p.2.castSucc)).subgroupOf
          (N p.1.castSucc ⊔ (N p.1.succ ⊓ M p.2.succ)))
    have hrow : ∀ i : Fin k, i ∈ isInfA → ∃ j : Fin l, (i, j) ∈ isPair := by
      intro i hi; by_contra hnone; rcases hstepA i with ⟨hleA, hnA, hfiA⟩
      let P : Fin (l + 1) → Subgroup (N i.succ) := fun t =>
        (N i.castSucc ⊔ (N i.succ ⊓ M t)).subgroupOf (N i.succ)
      let K₀ : Subgroup (N i.succ) := (N i.castSucc).subgroupOf (N i.succ)
      have hfin_t : ∀ t : Fin (l + 1), Finite (P t ⧸ K₀.subgroupOf (P t)) := by
        intro t; refine Fin.induction ?_ (fun j ih => ?_) t
        · refine Finite.of_surjective (fun _ : Unit => (mk 1 : P 0 ⧸ _))
            (fun q => inductionOn' q fun x => ⟨(), qeq.mpr ?_⟩)
          have heq : P 0 = K₀ := by ext y; simp [P, K₀, h0B]
          have hx : x.1 ∈ K₀ := heq ▸ x.2; have hx' : x.1.1 ∈ N i.castSucc := hx
          change (1 : Γ)⁻¹ * x.1.1 ∈ N i.castSucc; simpa using hx'
        · have hnot : (i, j) ∉ isPair := fun hm => hnone ⟨j, hm⟩
          let A := N i.castSucc ⊔ (N i.succ ⊓ M j.castSucc)
          let B := N i.castSucc ⊔ (N i.succ ⊓ M j.succ); have _ : Finite (B ⧸ A.subgroupOf B) := by
            simp only [isPair, mem_filter, mem_univ, true_and, not_infinite_iff_finite] at hnot
            exact hnot
          have hAle : P j.castSucc ≤ P j.succ := fun _ hy =>
            sup_le_sup_left (inf_le_inf_left _ (hstepB j).1) _ hy
          let A' : Subgroup (P j.succ) := (P j.castSucc).subgroupOf (P j.succ)
          have _ : Finite (P j.succ ⧸ A') := Finite.of_surjective (fun q : B ⧸ A.subgroupOf B =>
                liftOn' q
                  (fun x => (mk ⟨⟨x.1, (sup_le hleA inf_le_left) x.2⟩, x.2⟩ : P j.succ ⧸ A'))
                  (fun _ _ hxy => qeq.mpr (lr_s hxy)))
              (fun q => inductionOn' q fun x => ⟨mk ⟨x.1.1, x.2⟩, rfl⟩)
          have _ : Finite (A' ⧸ (K₀.subgroupOf (P j.succ)).subgroupOf A') := Finite.of_surjective
              (fun q : P j.castSucc ⧸ K₀.subgroupOf (P j.castSucc) => liftOn' q
                  (fun x => (mk ⟨⟨x.1, hAle x.2⟩, x.2⟩ : A' ⧸ _))
                  (fun _ _ hxy => qeq.mpr (lr_s (H := K₀) (K := P j.castSucc) hxy)))
              (fun q => inductionOn' q fun x => ⟨mk ⟨x.1.1, x.2⟩, rfl⟩)
          exact f_twr (B := A') (fun _ hx => mem_sup_left hx)
      have _ := hfin_t (Fin.last l); have _ : Finite (N i.succ ⧸ K₀) := Finite.of_surjective
          (fun q : P (Fin.last l) ⧸ K₀.subgroupOf (P (Fin.last l)) =>
            liftOn' q (fun x => (mk x.1 : N i.succ ⧸ K₀)) (fun _ _ hxy => qeq.mpr (lr_s hxy)))
          (fun q => inductionOn' q fun x => ⟨mk ⟨x, mem_sup_right
              ⟨x.2, hlastB.symm ▸ mem_top x.1⟩⟩, rfl⟩)
      rw [if_pos hi] at hfiA; rcases hfiA with ⟨e⟩
      have _ : Finite (Multiplicative ℤ) := Finite.of_equiv _ e.toEquiv
      exact not_finite (Multiplicative ℤ)
    have hmono : ∀ t₁ t₂ : Fin (k + 1), t₁ ≤ t₂ → N t₁ ≤ N t₂ := by
      rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ hle'; change v₁ ≤ v₂ at hle'
      induction v₂ with
      | zero =>
        have hv : v₁ = 0 := by omega
        subst hv; exact le_rfl
      | succ w ih =>
        by_cases heq : v₁ = w + 1
        · subst heq; exact le_rfl
        · exact le_trans (ih (by omega) (by omega)) (hstepA ⟨w, by omega⟩).1
    have hcol : ∀ p ∈ isPair, p.2 ∈ isInfB ∧ ∀ i' : Fin k, (i', p.2) ∈ isPair → i' = p.1 := by
      rintro ⟨i, j⟩ hp; rcases hstepB j with ⟨hleB, hnB, hfiB⟩
      have hfacB : Finite (M j.succ ⧸ (M j.castSucc).subgroupOf (M j.succ)) ∨
          Nonempty ((M j.succ ⧸ (M j.castSucc).subgroupOf (M j.succ)) ≃* Multiplicative ℤ) := by
        by_cases hj : j ∈ isInfB
        · rw [if_pos hj] at hfiB; exact Or.inr hfiB
        · rw [if_neg hj] at hfiB; exact Or.inl hfiB
      have hdich := fun i₀ (h₀ : (i₀, j) ∈ isPair) => subq_int hleB
          (zass_swp (hstepA i₀).1 hleB (hstepA i₀).2.fst hnB (mem_filter.mp h₀).2) hfacB
      rcases hdich i hp with ⟨⟨eQ⟩, _, hinf_i⟩; have hjB : j ∈ isInfB := by
        by_contra hnj; rw [if_neg hnj] at hfiB
        have _ : Finite (Multiplicative ℤ) := Finite.of_equiv _ eQ.toEquiv
        exact not_finite (Multiplicative ℤ)
      refine ⟨hjB, fun i' hi' => ?_⟩
      rcases hdich i' hi' with ⟨_, _, hinf_i'⟩; by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hleS : M j.castSucc ⊔ (M j.succ ⊓ N i'.succ) ≤
            M j.castSucc ⊔ (M j.succ ⊓ N i.castSucc) :=
          sup_le_sup_left (inf_le_inf_left _ (hmono i'.succ i.castSucc (Nat.succ_le_of_lt hlt))) _
        exact i_fn hinf_i (Finite.of_surjective
          (fun q : M j.succ ⧸ (M j.castSucc ⊔ (M j.succ ⊓ N i'.succ)).subgroupOf (M j.succ) =>
            liftOn' q (fun x => (mk x : M j.succ ⧸ _))
              (fun _ _ hxy => qeq.mpr (hleS (lr_s (K := M j.succ) hxy))))
          (fun q => inductionOn' q fun x => ⟨mk x, rfl⟩))
      · have hleS : M j.castSucc ⊔ (M j.succ ⊓ N i.succ) ≤
            M j.castSucc ⊔ (M j.succ ⊓ N i'.castSucc) :=
          sup_le_sup_left (inf_le_inf_left _ (hmono i.succ i'.castSucc (Nat.succ_le_of_lt hgt))) _
        exact i_fn hinf_i' (Finite.of_surjective
          (fun q : M j.succ ⧸ (M j.castSucc ⊔ (M j.succ ⊓ N i.succ)).subgroupOf (M j.succ) =>
            liftOn' q (fun x => (mk x : M j.succ ⧸ _))
              (fun _ _ hxy => qeq.mpr (hleS (lr_s (K := M j.succ) hxy))))
          (fun q => inductionOn' q fun x => ⟨mk x, rfl⟩))
    rcases Finset.eq_empty_or_nonempty isInfA with hempty | ⟨i₀, hi₀⟩
    · rw [← hcardA, hempty, card_empty]; exact Nat.zero_le _
    · let j₀ : Fin l := (hrow i₀ hi₀).choose
      let pick : Fin k → Fin l := fun i => if hi : i ∈ isInfA then (hrow i hi).choose else j₀
      rw [← hcardA, ← hcardB]; refine Finset.card_le_card_of_injOn pick (fun i hi => by
          have hp : pick i = (hrow i hi).choose := dif_pos hi
          rw [hp]; exact (hcol _ (hrow i hi).choose_spec).1)
        (fun i₁ h₁ i₂ h₂ heq => by
          have hp₁ : pick i₁ = (hrow i₁ h₁).choose := dif_pos h₁
          have hp₂ : pick i₂ = (hrow i₂ h₂).choose := dif_pos h₂
          have hjeq : (hrow i₂ h₂).choose = (hrow i₁ h₁).choose :=
            (hp₂.symm.trans heq.symm).trans hp₁
          have hm₂ : (i₂, (hrow i₁ h₁).choose) ∈ isPair := hjeq ▸ (hrow i₂ h₂).choose_spec
          exact ((hcol _ (hrow i₁ h₁).choose_spec).2 i₂ hm₂).symm)
  exact le_antisymm (hle hΓ₁ hΓ₂) (hle hΓ₂ hΓ₁)

private theorem hl_ext {Γ : Type*} [Group Γ] (M : Subgroup Γ) [hMN : M.Normal]
    {h₁ h₂ : ℕ} (hM : HasHirschLength M h₁) (hQ : HasHirschLength (Γ ⧸ M) h₂) :
    HasHirschLength Γ (h₁ + h₂) := by
  rcases hM with ⟨k₁, N₁, isInf₁, hcard₁, h0₁, hlast₁, hstep₁⟩
  rcases hQ with ⟨k₂, N₂, isInf₂, hcard₂, h0₂, hlast₂, hstep₂⟩; let π := mk' M
  let N : Fin (k₁ + k₂ + 1) → Subgroup Γ := fun j => if hj : j.1 ≤ k₁ then
      (N₁ ⟨j.1, Nat.lt_succ_of_le hj⟩).map M.subtype
    else
      (N₂ ⟨j.1 - k₁, by omega⟩).comap π
  let isInf : Finset (Fin (k₁ + k₂)) := univ.filter fun i =>
      if hi : i.1 < k₁ then (⟨i.1, hi⟩ : Fin k₁) ∈ isInf₁
      else (⟨i.1 - k₁, by omega⟩ : Fin k₂) ∈ isInf₂
  have hcard : isInf.card = h₁ + h₂ := by
    let e : Fin k₁ ⊕ Fin k₂ ≃ Fin (k₁ + k₂) := finSumFinEquiv
    have hbij : isInf = (isInf₁.map ⟨fun i => e (Sum.inl i), fun _ _ h =>
        Sum.inl.inj (e.injective h)⟩) ∪
        (isInf₂.map ⟨fun i => e (Sum.inr i), fun _ _ h => Sum.inr.inj (e.injective h)⟩) := by
      ext i
      simp only [isInf, mem_filter, mem_univ, true_and, mem_union, Finset.mem_map]
      by_cases hi : i.1 < k₁
      · rw [dif_pos hi]; constructor
        · intro hm; exact Or.inl ⟨⟨i.1, hi⟩, hm, Fin.ext rfl⟩
        · rintro (⟨a, ha, ha'⟩ | ⟨b, _, hb⟩)
          · have hae : a = ⟨i.1, hi⟩ := Fin.ext (show a.1 = i.1 from congrArg Fin.val ha')
            exact hae ▸ ha
          · have hbv : k₁ + b.1 = i.1 := congrArg Fin.val hb; omega
      · rw [dif_neg hi]; constructor
        · intro hm; exact Or.inr ⟨⟨i.1 - k₁,
              by omega⟩, hm, Fin.ext (by
            change k₁ + (i.1 - k₁) = i.1; omega)⟩
        · rintro (⟨a, _, ha⟩ | ⟨b, hb, hb'⟩)
          · have hav : a.1 = i.1 := congrArg Fin.val ha; omega
          · have h1 : k₁ + b.1 = i.1 := congrArg Fin.val hb'
            have hbv : b = ⟨i.1 - k₁, by omega⟩ := Fin.ext (by change b.1 = i.1 - k₁; omega)
            exact hbv ▸ hb
    rw [hbij, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map, hcard₁, hcard₂]
    rw [Finset.disjoint_left]; intro x hx₁ hx₂; rcases Finset.mem_map.mp hx₁ with ⟨a, _, ha⟩
    rcases Finset.mem_map.mp hx₂ with ⟨b, _, hb⟩
    have heq : e (Sum.inl a) = e (Sum.inr b) := ha.trans hb.symm
    exact False.elim (Sum.inl_ne_inr (e.injective heq))
  have hboundary : (N₁ (Fin.last k₁)).map M.subtype = (N₂ 0).comap π := by
    rw [hlast₁, h0₂]; ext g
    simp [π]
  refine ⟨k₁ + k₂, N, isInf, hcard, ?_, ?_, fun i => ?_⟩
  · simp [N, h0₁]
  · have hlastN : N (Fin.last (k₁ + k₂)) = (N₂ (Fin.last k₂)).comap π := by
      by_cases hk₂ : k₂ = 0
      · subst hk₂; simp only [N, Fin.val_last, add_zero, le_refl, ↓reduceDIte]; exact hboundary
      · change (if hj : k₁ + k₂ ≤ k₁ then _ else _) = _; have hnl : ¬ (k₁ + k₂ ≤ k₁) := by omega
        rw [dif_neg hnl]; congr 2; ext; simp
    rw [hlastN, hlast₂]; rfl
  · by_cases hi : i.1 < k₁
    · let i₁ : Fin k₁ := ⟨i.1, hi⟩; have hcs : N i.castSucc = (N₁ i₁.castSucc).map M.subtype := by
        dsimp only [N]; rw [dif_pos (show i.castSucc.1 ≤ k₁ from Nat.le_of_lt hi)]; rfl
      have hsc : N i.succ = (N₁ i₁.succ).map M.subtype := by
        dsimp only [N]; rw [dif_pos (show i.succ.1 ≤ k₁ from hi)]; rfl
      rw [hcs, hsc]; have hle : (N₁ i₁.castSucc).map M.subtype ≤ (N₁ i₁.succ).map M.subtype :=
        map_mono (hstep₁ i₁).1
      let f : N₁ i₁.succ ≃* (N₁ i₁.succ).map M.subtype :=
        equivMapOfInjective (N₁ i₁.succ) M.subtype Subtype.val_injective
      have hmap : ((N₁ i₁.castSucc).subgroupOf (N₁ i₁.succ)).map f.toMonoidHom =
          ((N₁ i₁.castSucc).map M.subtype).subgroupOf ((N₁ i₁.succ).map M.subtype) := by
        ext y
        simp only [Subgroup.mem_map, mem_subgroupOf]; constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨x.1, hx, rfl⟩
        · rintro ⟨m, hm, hme⟩; refine ⟨⟨m, (hstep₁ i₁).1 hm⟩, hm, Subtype.ext hme⟩
      let _ : ((N₁ i₁.castSucc).subgroupOf (N₁ i₁.succ)).Normal := (hstep₁ i₁).2.fst
      have hn : (((N₁ i₁.castSucc).map M.subtype).subgroupOf
          ((N₁ i₁.succ).map M.subtype)).Normal := by
        rw [← hmap]; exact nm_map f _
      let qe := QuotientGroup.congr _ _ f hmap
      have hmem : i ∈ isInf ↔ i₁ ∈ isInf₁ := by simp [isInf, dif_pos hi, i₁]
      refine ⟨hle, hn, ?_⟩
      have hfi := (hstep₁ i₁).2.snd; by_cases hm : i₁ ∈ isInf₁
      · rw [if_pos (hmem.mpr hm)]; rw [if_pos hm] at hfi
        rcases hfi with ⟨ei⟩; exact ⟨qe.symm.trans ei⟩
      · rw [if_neg (mt hmem.mp hm)]; rw [if_neg hm] at hfi; exact Finite.of_equiv _ qe.toEquiv
    · let i₂ : Fin k₂ := ⟨i.1 - k₁, by omega⟩
      have hcs : N i.castSucc = (N₂ i₂.castSucc).comap π := by
        by_cases heq : i.1 = k₁
        · dsimp only [N]; have hle1 : i.castSucc.1 ≤ k₁ := by change i.1 ≤ k₁; omega
          rw [dif_pos hle1]
          have hlast_eq : (⟨i.castSucc.1, Nat.lt_succ_of_le hle1⟩ : Fin (k₁ + 1)) =
              Fin.last k₁ := Fin.ext heq
          have h0_eq : i₂.castSucc = 0 := Fin.ext (by change i.1 - k₁ = 0; omega)
          rw [hlast_eq, h0_eq, hboundary]
        · dsimp only [N]; have hnl : ¬ (i.castSucc.1 ≤ k₁) := by change ¬ (i.1 ≤ k₁); omega
          rw [dif_neg hnl]; rfl
      have hsc : N i.succ = (N₂ i₂.succ).comap π := by
        dsimp only [N]; have hnl : ¬ (i.succ.1 ≤ k₁) := by change ¬ (i.1 + 1 ≤ k₁); omega
        rw [dif_neg hnl]; congr 2; ext; change i.1 + 1 - k₁ = i.1 - k₁ + 1; omega
      rw [hcs, hsc]; have hle : (N₂ i₂.castSucc).comap π ≤ (N₂ i₂.succ).comap π :=
        Subgroup.comap_mono (hstep₂ i₂).1
      let _ : ((N₂ i₂.castSucc).subgroupOf (N₂ i₂.succ)).Normal := (hstep₂ i₂).2.fst
      let ψ : (N₂ i₂.succ).comap π →* (N₂ i₂.succ ⧸ (N₂ i₂.castSucc).subgroupOf (N₂ i₂.succ)) :=
        (mk' _).comp
          { toFun := fun x => ⟨π x.1, x.2⟩
            map_one' := Subtype.ext (map_one π)
            map_mul' := fun a b => Subtype.ext (map_mul π a.1 b.1) }
      have hker : ψ.ker = ((N₂ i₂.castSucc).comap π).subgroupOf ((N₂ i₂.succ).comap π) := by
        ext x
        change mk (⟨π x.1, x.2⟩ : N₂ i₂.succ) = 1 ↔ π x.1 ∈ N₂ i₂.castSucc; rw [eq_one_iff]; rfl
      have hsurj : Surjective ψ := by
        intro q; refine inductionOn' q fun y => ?_
        rcases mk_surjective y.1 with ⟨g, hg⟩; have hπg : π g = y.1 := hg
        refine ⟨⟨g, by change π g ∈ N₂ i₂.succ; rw [hπg]; exact y.2⟩, ?_⟩
        change mk ⟨π g, _⟩ = mk y; congr 1; exact Subtype.ext hπg
      have hn : (((N₂ i₂.castSucc).comap π).subgroupOf ((N₂ i₂.succ).comap π)).Normal := by
        rw [← hker]; exact MonoidHom.normal_ker ψ
      let qe : ((N₂ i₂.succ).comap π ⧸
          ((N₂ i₂.castSucc).comap π).subgroupOf ((N₂ i₂.succ).comap π)) ≃*
          (N₂ i₂.succ ⧸ (N₂ i₂.castSucc).subgroupOf (N₂ i₂.succ)) :=
        (QuotientGroup.congr _ ψ.ker (MulEquiv.refl _) (by simp [hker])).trans
          (QuotientGroup.quotientKerEquivOfSurjective ψ hsurj)
      have hmem : i ∈ isInf ↔ i₂ ∈ isInf₂ := by simp [isInf, dif_neg hi, i₂]
      refine ⟨hle, hn, ?_⟩
      have hfi := (hstep₂ i₂).2.snd; by_cases hm : i₂ ∈ isInf₂
      · rw [if_pos (hmem.mpr hm)]; rw [if_pos hm] at hfi; rcases hfi with ⟨ei⟩; exact ⟨qe.trans ei⟩
      · rw [if_neg (mt hmem.mp hm)]; rw [if_neg hm] at hfi; exact Finite.of_equiv _ qe.symm.toEquiv

private theorem pbf_qt {Γ : Type*} [Group Γ]
    (hΓ : IsPolycyclicByFinite Γ) (M : Subgroup Γ) [M.Normal] :
    IsPolycyclicByFinite (Γ ⧸ M) := by
  rcases hΓ with ⟨k, N, h0, hlast, hstep⟩; let π := mk' M
  refine ⟨k, fun j => (N j).map π, ?_, ?_, fun i => ?_⟩
  · change (N 0).map π = ⊥; rw [h0, Subgroup.map_bot]
  · change (N (Fin.last k)).map π = ⊤; rw [hlast]; ext q
    refine ⟨fun _ => mem_top q, fun _ => ?_⟩
    rcases mk_surjective q with ⟨g, rfl⟩; exact ⟨g, mem_top g, rfl⟩
  · have hle : (N i.castSucc).map π ≤ (N i.succ).map π := map_mono (hstep i).1
    let _ : ((N i.castSucc).subgroupOf (N i.succ)).Normal := (hstep i).2.1
    have hn : (((N i.castSucc).map π).subgroupOf ((N i.succ).map π)).Normal := by
      refine ⟨fun x hx g => ?_⟩
      rcases x.2 with ⟨a, ha, hax⟩; rcases hx with ⟨a₀, ha₀, ha₀x⟩; rcases g.2 with ⟨b, hb, hbg⟩
      have hconj : b * a₀ * b⁻¹ ∈ N i.castSucc :=
        (hstep i).2.1.conj_mem ⟨a₀, (hstep i).1 ha₀⟩ ha₀ ⟨b, hb⟩
      refine ⟨b * a₀ * b⁻¹, hconj, ?_⟩
      simp only [map_mul, map_inv, hbg, ha₀x]
      rfl
    let θ : (N i.succ ⧸ (N i.castSucc).subgroupOf (N i.succ)) →*
        ((N i.succ).map π ⧸ ((N i.castSucc).map π).subgroupOf ((N i.succ).map π)) :=
      lift _ ((mk' _).comp
          { toFun := fun x => ⟨π x.1, ⟨x.1, x.2, rfl⟩⟩
            map_one' := Subtype.ext (map_one π)
            map_mul' := fun a b => Subtype.ext (map_mul π a.1 b.1) })
        (fun x hx => (eq_one_iff _).mpr ⟨x.1, hx, rfl⟩)
    have hθsurj : Surjective θ := by
      intro q; refine inductionOn' q fun y => ?_
      rcases y.2 with ⟨a, ha, hay⟩; refine ⟨mk ⟨a, ha⟩, ?_⟩
      change mk ⟨π a, ⟨a, ha, rfl⟩⟩ = mk y; congr 1; exact Subtype.ext hay
    refine ⟨hle, hn, ?_⟩
    rcases (hstep i).2.2 with hfin | ⟨g, hg⟩
    · exact Or.inl (Finite.of_surjective θ hθsurj)
    · right
      refine ⟨⟨π g.1, ⟨g.1, g.2, rfl⟩⟩, fun y => ?_⟩
      rcases y.2 with ⟨x, hx, hxy⟩; rcases hg ⟨x, hx⟩ with ⟨m, hm⟩; refine ⟨m, ?_⟩
      have h1 := congrArg θ hm; rw [mk_zpow, map_zpow] at h1
      have hθg : θ (mk g) = mk ⟨π g.1, ⟨g.1, g.2, rfl⟩⟩ := rfl
      have hθx : θ (mk ⟨x, hx⟩) = mk y := by
        change mk ⟨π x, ⟨x, hx, rfl⟩⟩ = mk y; congr 1; exact Subtype.ext hxy
      rw [hθg, hθx, ← mk_zpow] at h1; exact h1

private theorem hl_add {Γ : Type*} [Group Γ] (M : Subgroup Γ) [M.Normal]
    {h h₁ h₂ : ℕ} (hΓ : HasHirschLength Γ h) (hM : HasHirschLength M h₁)
    (hQ : HasHirschLength (Γ ⧸ M) h₂) : h = h₁ + h₂ :=
  hl_uq hΓ (hl_ext M hM hQ)

private theorem f_ncr {Γ : Type*} [Group Γ] (H : Subgroup Γ)
    [Finite (Γ ⧸ H)] : Finite (Γ ⧸ H.normalCore) := by
  let act : Γ →* Perm (Γ ⧸ H) := MulAction.toPermHom Γ (Γ ⧸ H)
  have hker : act.ker ≤ H.normalCore := by
    intro g hg x; have h1 : g • (mk x⁻¹ : Γ ⧸ H) = mk x⁻¹ := Equiv.ext_iff.mp hg (mk x⁻¹)
    have h2 : x * g * x⁻¹ ∈ H := by
      have h3 : (x⁻¹)⁻¹ * (g * x⁻¹) ∈ H := qeq.mp h1.symm; simpa [mul_assoc] using h3
    exact h2
  have hinj : Injective (lift H.normalCore act fun g hg => by
      ext q
      refine inductionOn' q fun x => ?_
      change mk (g * x) = mk x; apply qeq.mpr
      have hmem : x⁻¹ * g * (x⁻¹)⁻¹ ∈ H := hg x⁻¹
      have heq : (g * x)⁻¹ * x = (x⁻¹ * g * (x⁻¹)⁻¹)⁻¹ := by group
      rw [heq]; exact H.inv_mem hmem) := by
    intro q₁ q₂ hq; refine inductionOn₂' q₁ q₂ (fun a b hab => ?_) hq
    apply qeq.mpr
    apply hker
    change act (a⁻¹ * b) = 1; rw [map_mul, map_inv, inv_mul_eq_one]; exact hab
  exact Finite.of_injective _ hinj

private theorem hl_fin {Γ : Type*} [Group Γ] (H : Subgroup Γ)
    [Finite (Γ ⧸ H)] {h : ℕ} (hH : HasHirschLength H h) : HasHirschLength Γ h := by
  have hfinC : Finite (Γ ⧸ H.normalCore) := f_ncr H
  have hle : H.normalCore ≤ H := normalCore_le H
  have hfinHC : Finite (H ⧸ H.normalCore.subgroupOf H) := by
    have hinj : Injective (fun q : H ⧸ H.normalCore.subgroupOf H =>
          liftOn' q (fun x => (mk x.1 : Γ ⧸ H.normalCore))
            (fun _ _ hxy => qeq.mpr (lr_s (H := H.normalCore) (K := H) hxy))) := by
      intro q₁ q₂ hq; refine inductionOn₂' q₁ q₂ (fun x y hxy => ?_) hq
      have hm : x.1⁻¹ * y.1 ∈ H.normalCore :=
        qeq.mp (show (mk x.1 : Γ ⧸ H.normalCore) = mk y.1 from hxy)
      exact qeq.mpr hm
    exact Finite.of_injective _ hinj
  rcases hl_pbf (pbf_sub (pbf_of_hl hH) (H.normalCore.subgroupOf H)) with ⟨hc, hHc⟩
  have hHQ : HasHirschLength (H ⧸ H.normalCore.subgroupOf H) 0 := pbf_fin _
  have heq : h = hc := by have h1 := hl_add (H.normalCore.subgroupOf H) hH hHc hHQ; omega
  subst heq; have hC : HasHirschLength H.normalCore h := hl_cg
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun y => ⟨⟨y.1, hle y.2⟩, y.2⟩, left_inv := fun _ => rfl
        right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl } hHc
  simpa using hl_ext H.normalCore hC (pbf_fin _)

private theorem hl_zero {Γ : Type*} [Group Γ] {h : ℕ}
    (hΓ : HasHirschLength Γ h) : h = 0 ↔ Finite Γ := by
  constructor
  · rintro rfl; have hbot : Finite (Γ ⧸ (⊥ : Subgroup Γ)) := by
      rcases hl_sub hΓ ⊥ with ⟨h', hh', _, hfin⟩; exact hfin (by omega)
    exact Finite.of_equiv _ QuotientGroup.quotientBot.toEquiv
  · intro hfin
    exact hl_uq hΓ (pbf_fin Γ)

private theorem fin_hl {Γ : Type*} [Group Γ] {h hL : ℕ}
    (hΓ : HasHirschLength Γ h) (L : Subgroup Γ) (hLh : HasHirschLength L hL) :
    Finite (Γ ⧸ L) ↔ hL = h := by
  constructor
  · intro hfin
    exact (hl_uq hΓ (hl_fin L hLh)).symm
  · intro heq; rcases hl_sub hΓ L with ⟨h', _, hL', hfin⟩; exact hfin ((hl_uq hL' hLh).trans heq)

private theorem comm_lfin {G : Type*} [Group G] (H : Subgroup G)
    (hH : IsPolycyclicByFinite H) (g : G)
    (hfin : Finite (H ⧸ (H ⊓ H.map (conj g).toMonoidHom).subgroupOf H)) :
    IsCommensurable H (H.map (conj g).toMonoidHom) := by
  refine ⟨hfin, ?_⟩
  let Hg := H.map (conj g).toMonoidHom; let I := H ⊓ Hg; rcases hl_pbf hH with ⟨h, hh⟩
  rcases hl_pbf (pbf_sub hH (I.subgroupOf H)) with ⟨hI, hhI⟩
  have heq : hI = h := (fin_hl hh (I.subgroupOf H) hhI).mp hfin
  let eHg : H ≃* Hg := (conj g).subgroupMap H; have hhHg : HasHirschLength Hg h := hl_cg eHg hh
  have eI : I.subgroupOf H ≃* I.subgroupOf Hg :=
    { toFun := fun x => ⟨⟨x.1.1, x.2.2⟩, x.2⟩,
      invFun := fun y => ⟨⟨y.1.1, y.2.1⟩, y.2⟩, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl }
  exact (fin_hl hhHg (I.subgroupOf Hg) (hl_cg eI hhI)).mpr heq

private theorem fg_of_ext {Γ : Type*} [Group Γ] (M : Subgroup Γ) [M.Normal]
    (hM : Group.FG M) (hQ : Group.FG (Γ ⧸ M)) : Group.FG Γ := by
  rcases Group.fg_iff.mp hM with ⟨SM, hSM_cl, hSM_fin⟩
  rcases Group.fg_iff.mp hQ with ⟨SQ, hSQ_cl, hSQ_fin⟩; let lift : Γ ⧸ M → Γ := out
  let S : Set Γ := M.subtype '' SM ∪ lift '' SQ
  refine Group.fg_iff.mpr ⟨S, ?_, (hSM_fin.image _).union (hSQ_fin.image _)⟩
  rw [eq_top_iff]; intro g _; have hMle : M ≤ closure S := by
    intro m hm; have hm' : (⟨m, hm⟩ : M) ∈ closure SM := hSM_cl.symm ▸ mem_top _
    refine closure_induction (p := fun x _ => x.1 ∈ closure S)
      (fun x hx => subset_closure (Or.inl ⟨x, hx, rfl⟩))
      (Subgroup.one_mem _)
      (fun _ _ _ _ h₁ h₂ => Subgroup.mul_mem _ h₁ h₂)
      (fun _ _ h₁ => Subgroup.inv_mem _ h₁) hm'
  have hq : (mk g : Γ ⧸ M) ∈ (closure S).map (mk' M) := by
    have hq' : (mk g : Γ ⧸ M) ∈ closure SQ := hSQ_cl.symm ▸ mem_top _
    refine closure_induction (p := fun q _ => q ∈ (closure S).map (mk' M))
      (fun q hq => ⟨lift q, subset_closure (Or.inr ⟨q, hq, rfl⟩), out_eq q⟩)
      (Subgroup.one_mem _)
      (fun _ _ _ _ h₁ h₂ => Subgroup.mul_mem _ h₁ h₂)
      (fun _ _ h₁ => Subgroup.inv_mem _ h₁) hq'
  rcases hq with ⟨s, hs, hsg⟩; have hm : s⁻¹ * g ∈ M := qeq.mp hsg
  have hgv : g = s * (s⁻¹ * g) := by group
  rw [hgv]; exact Subgroup.mul_mem _ hs (hMle hm)

private theorem pbf_fg {Γ : Type*} [Group Γ] (hΓ : IsPolycyclicByFinite Γ) : Group.FG Γ := by
  rcases hΓ with ⟨k, N, h0, hlast, hstep⟩; have hfg : ∀ j : Fin (k + 1), Group.FG (N j) := by
    intro j; refine Fin.induction ?_ (fun i ih => ?_) j
    · refine Group.fg_iff.mpr ⟨∅, ?_, Set.finite_empty⟩
      rw [eq_top_iff]; intro x _; have hx : x = 1 := Subtype.ext (mem_bot.mp (h0 ▸ x.2))
      rw [hx]; exact Subgroup.one_mem _
    · let _ : ((N i.castSucc).subgroupOf (N i.succ)).Normal := (hstep i).2.1
      have hM : Group.FG ((N i.castSucc).subgroupOf (N i.succ)) := by
        let e : N i.castSucc ≃* (N i.castSucc).subgroupOf (N i.succ) :=
          { toFun := fun x => ⟨⟨x.1, (hstep i).1 x.2⟩, x.2⟩
            invFun := fun y => ⟨y.1.1, y.2⟩, left_inv := fun _ => rfl
            right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl }
        rcases Group.fg_iff.mp ih with ⟨S, hcl, hfin⟩
        refine Group.fg_iff.mpr ⟨e '' S, ?_, hfin.image e⟩
        rw [eq_top_iff]; intro y _; have hy : e.symm y ∈ closure S := hcl.symm ▸ mem_top _
        have h1 : e (e.symm y) ∈ closure (e '' S) :=
          closure_induction (p := fun x _ => e x ∈ closure (e '' S))
            (fun x hx => subset_closure ⟨x, hx, rfl⟩)
            (by rw [map_one]; exact Subgroup.one_mem _)
            (fun a b _ _ ha hb => by rw [map_mul]; exact Subgroup.mul_mem _ ha hb)
            (fun a _ ha => by rw [map_inv]; exact Subgroup.inv_mem _ ha) hy
        simpa using h1
      have hQ : Group.FG (N i.succ ⧸ (N i.castSucc).subgroupOf (N i.succ)) := by
        rcases (hstep i).2.2 with hfin | ⟨g, hg⟩
        · exact Group.fg_iff.mpr ⟨Set.univ, Subgroup.closure_univ, Set.toFinite _⟩
        · refine Group.fg_iff.mpr ⟨{mk g}, ?_, Set.finite_singleton _⟩
          rw [eq_top_iff]; intro q _; refine inductionOn' q fun x => ?_
          rcases hg x with ⟨m, hm⟩; change mk x ∈ _; rw [← hm, mk_zpow]
          exact Subgroup.zpow_mem _ (subset_closure (Set.mem_singleton _)) m
      exact fg_of_ext _ hM hQ
  rcases Group.fg_iff.mp (hfg (Fin.last k)) with ⟨S, hcl, hfin⟩
  refine Group.fg_iff.mpr ⟨Subtype.val '' S, ?_, hfin.image _⟩
  rw [eq_top_iff]; intro g _
  have hg : (⟨g, hlast.symm ▸ mem_top g⟩ : N (Fin.last k)) ∈ closure S := hcl.symm ▸ mem_top _
  exact closure_induction (p := fun x _ => x.1 ∈ closure (Subtype.val '' S))
    (fun x hx => subset_closure ⟨x, hx, rfl⟩)
    (Subgroup.one_mem _)
    (fun _ _ _ _ ha hb => Subgroup.mul_mem _ ha hb)
    (fun _ _ ha => Subgroup.inv_mem _ ha) hg

private theorem pbf_sfg {Γ : Type*} [Group Γ]
    (hΓ : IsPolycyclicByFinite Γ) (L : Subgroup Γ) : Group.FG L :=
  pbf_fg (pbf_sub hΓ L)

private def PlZ (P : Type*) [Group P] : Prop := ∃ (k : ℕ) (N : Fin (k + 1) → Subgroup P),
    N 0 = ⊥ ∧ N (Fin.last k) = ⊤ ∧
    ∀ i : Fin k, N i.castSucc ≤ N i.succ ∧ ∃ _ : ((N i.castSucc).subgroupOf (N i.succ)).Normal,
        Subsingleton (N i.succ ⧸ (N i.castSucc).subgroupOf (N i.succ)) ∨
          Nonempty ((N i.succ ⧸ (N i.castSucc).subgroupOf (N i.succ)) ≃* Multiplicative ℤ)

private theorem pZ_sub {P : Type*} [Group P] (hP : PlZ P) (L : Subgroup P) : PlZ L := by
  rcases hP with ⟨k, N, h0, hlast, hstep⟩
  refine ⟨k, fun j => (N j).subgroupOf L, ?_, ?_, fun i => ?_⟩
  · ext x; simp [h0]
  · ext x; simp [hlast]
  · let hnA : ((N i.castSucc).subgroupOf (N i.succ)).Normal := (hstep i).2.fst
    have hn : (((N i.castSucc).subgroupOf L).subgroupOf ((N i.succ).subgroupOf L)).Normal :=
      ⟨fun x hx g => hnA.conj_mem ⟨x.1.1, x.2⟩ hx ⟨g.1.1, g.2⟩⟩
    let φ : ((N i.succ).subgroupOf L ⧸
        ((N i.castSucc).subgroupOf L).subgroupOf ((N i.succ).subgroupOf L)) →*
        (N i.succ ⧸ (N i.castSucc).subgroupOf (N i.succ)) :=
      lift _ ((mk' _).comp
          { toFun := fun x => ⟨x.1.1, x.2⟩
            map_one' := rfl, map_mul' := fun _ _ => rfl })
        (fun x hx => (eq_one_iff _).mpr hx)
    have hinj : Injective φ := by
      intro q₁ q₂ hq; refine inductionOn₂' q₁ q₂ (fun x y hxy => ?_) hq
      have hm : (⟨x.1.1, x.2⟩ : N i.succ)⁻¹ * ⟨y.1.1, y.2⟩ ∈
          (N i.castSucc).subgroupOf (N i.succ) := qeq.mp hxy
      exact qeq.mpr hm
    refine ⟨fun x hx => (hstep i).1 hx, hn, ?_⟩
    cases (hstep i).2.snd with
    | inl hsub => exact Or.inl (Injective.subsingleton hinj)
    | inr he =>
      rcases he with ⟨e⟩; let ψ := e.toMonoidHom.comp φ
      have hψinj : Injective ψ := e.injective.comp hinj
      rcases sub_int ψ.range with hbot | ⟨_, ⟨eR⟩⟩
      · exact Or.inl ⟨fun a b => hψinj (by
          have ha : ψ a = 1 := mem_bot.mp (hbot ▸ ⟨a, rfl⟩)
          have hb : ψ b = 1 := mem_bot.mp (hbot ▸ ⟨b, rfl⟩); rw [ha, hb])⟩
      · exact Or.inr ⟨(ofBijective ψ.rangeRestrict
          ⟨fun a b h => hψinj (congrArg Subtype.val h), ψ.rangeRestrict_surjective⟩).trans eR⟩

private theorem pZ_eqv {P Q : Type*} [Group P] [Group Q] (e : P ≃* Q) (hP : PlZ P) :
    PlZ Q := by
  rcases hP with ⟨k, N, h0, hlast, hstep⟩
  refine ⟨k, fun j => (N j).map e.toMonoidHom,
      by change (N 0).map _ = ⊥; rw [h0, Subgroup.map_bot],
      by change (N (Fin.last k)).map _ = ⊤; rw [hlast]; ext y; exact ⟨fun _ => trivial,
      fun _ => ⟨e.symm y, trivial, e.apply_symm_apply y⟩⟩, fun i => ?_⟩
  let f : N i.succ ≃* (N i.succ).map e.toMonoidHom := e.subgroupMap (N i.succ)
  have hmap : ((N i.castSucc).subgroupOf (N i.succ)).map f.toMonoidHom =
      ((N i.castSucc).map e.toMonoidHom).subgroupOf ((N i.succ).map e.toMonoidHom) := by
    ext y; simp only [Subgroup.mem_map, mem_subgroupOf]
    exact ⟨fun ⟨x, hx, hxy⟩ => ⟨x.1, hx, hxy ▸ rfl⟩,
      fun ⟨g, hg, hge⟩ => ⟨⟨g, (hstep i).1 hg⟩, hg, Subtype.ext hge⟩⟩
  let _ : ((N i.castSucc).subgroupOf (N i.succ)).Normal := (hstep i).2.fst
  have hn : (((N i.castSucc).map e.toMonoidHom).subgroupOf
      ((N i.succ).map e.toMonoidHom)).Normal := by
    rw [← hmap]; exact nm_map f _
  let qe := QuotientGroup.congr _ _ f hmap; refine ⟨map_mono (hstep i).1, hn, ?_⟩
  rcases hstep i with ⟨hle₀, hn₁, hfi⟩
  cases hfi with
  | inl hsub => exact Or.inl qe.symm.toEquiv.subsingleton
  | inr hei => rcases hei with ⟨ei⟩; exact Or.inr ⟨qe.symm.trans ei⟩

private theorem pZ_tf {P : Type*} [Group P] (hP : PlZ P) {x : P} {n : ℕ}
    (hn : 0 < n) (hx : x ^ n = 1) : x = 1 := by
  rcases hP with ⟨k, N, h0, hlast, hstep⟩
  have htf : ∀ (j : Fin (k + 1)) (y : N j), y ^ n = 1 → y = 1 := by
    intro j; refine Fin.induction ?_ (fun i ih y hy => ?_) j
    · intro y _; exact Subtype.ext (mem_bot.mp (h0 ▸ y.2))
    · rcases hstep i with ⟨_, hnA, hfi⟩
      have hq : (mk y : N i.succ ⧸ (N i.castSucc).subgroupOf (N i.succ)) ^ n = 1 :=
        by rw [← mk_pow, hy, mk_one]
      have hmem : y.1 ∈ N i.castSucc := by
        cases hfi with
        | inl hsub =>
          have h1 : (mk y : N i.succ ⧸ (N i.castSucc).subgroupOf (N i.succ)) = 1 :=
            @Subsingleton.elim _ hsub _ _
          exact (eq_one_iff y).mp h1
        | inr hei =>
          rcases hei with ⟨ei⟩
          have h1 : (mk y : N i.succ ⧸ (N i.castSucc).subgroupOf (N i.succ)) = 1 := ei.injective (by
              rw [map_one]; exact int_tf hn (by rw [← map_pow, hq, map_one]))
          exact (eq_one_iff y).mp h1
      have hyp : (⟨y.1, hmem⟩ : N i.castSucc) ^ n = 1 :=
        Subtype.ext (show y.1 ^ n = 1 from congrArg Subtype.val hy)
      have hy0 : (⟨y.1, hmem⟩ : N i.castSucc) = 1 := ih ⟨y.1, hmem⟩ hyp
      exact Subtype.ext (show y.1 = 1 from congrArg Subtype.val hy0)
  have h1 := htf (Fin.last k) ⟨x, hlast.symm ▸ mem_top x⟩ (Subtype.ext hx)
  exact congrArg Subtype.val h1

private theorem sv_eqv {A B : Type*} [Group A] [Group B] (e : A ≃* B) :
    Group.IsSolvable A → Group.IsSolvable B := fun ⟨d, hd⟩ => ⟨d, by
  have hm : ∀ m, (derivedSeries _ m).map e.toMonoidHom = derivedSeries _ m := fun m => by
    induction m with
    | zero => exact eq_top_iff.mpr fun x _ => ⟨e.symm x, trivial, e.apply_symm_apply x⟩
    | succ m ih => rw [derivedSeries_succ, derivedSeries_succ, ← ih]; exact map_commutator _ _ _
  rw [← hm d, hd, Subgroup.map_bot]⟩

private theorem pZ_solv {P : Type*} [Group P] (hP : PlZ P) : Group.IsSolvable P := by
  rcases hP with ⟨k, N, h0, hlast, hstep⟩
  refine sv_eqv ((subgroupCongr hlast).trans topEquiv)
    (Fin.induction (motive := fun j => Group.IsSolvable (N j)) ?_ (fun i ih => ?_) (Fin.last k))
  · have _ : Subsingleton (N 0) := ⟨fun a b => Subtype.ext
      ((mem_bot.mp (h0 ▸ a.2)).trans (mem_bot.mp (h0 ▸ b.2)).symm)⟩
    exact ⟨0, Subsingleton.elim _ _⟩
  · rcases hstep i with ⟨hle, hMN, hfi⟩; let _ := hMN
    have _ : Group.IsSolvable ((N i.castSucc).subgroupOf (N i.succ)) := sv_eqv
      { toFun := fun x => ⟨⟨x.1, hle x.2⟩, x.2⟩, invFun := fun y => ⟨y.1.1, y.2⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl } ih
    have _ : Group.IsSolvable (N i.succ ⧸ (N i.castSucc).subgroupOf (N i.succ)) :=
      hfi.elim (fun _ => ⟨0, Subsingleton.elim _ _⟩) fun ⟨ei⟩ =>
        sv_eqv ei.symm inferInstance
    exact Group.isSolvable_of_ker_le_range ((N i.castSucc).subgroupOf (N i.succ)).subtype
      (mk' _) fun x hx => ⟨⟨x, (eq_one_iff x).mp hx⟩, rfl⟩

private theorem pZ_ext {Γ : Type*} [Group Γ] (M : Subgroup Γ) [M.Normal]
    (hM : PlZ M) (hQ : Nonempty ((Γ ⧸ M) ≃* Multiplicative ℤ)) : PlZ Γ := by
  rcases hM with ⟨k, N₁, h0, hlast, hstep⟩; rcases hQ with ⟨eQ⟩
  let N : Fin (k + 1 + 1) → Subgroup Γ := fun j =>
    if hj : j.1 ≤ k then (N₁ ⟨j.1, Nat.lt_succ_of_le hj⟩).map M.subtype else ⊤
  refine ⟨k + 1, N, by simp [N, h0], ?_, fun i => ?_⟩
  · change (if hj : k + 1 ≤ k then _ else _) = ⊤; rw [dif_neg (by omega)]
  · by_cases hi : i.1 < k
    · let i₁ : Fin k := ⟨i.1, hi⟩; have hcs : N i.castSucc = (N₁ i₁.castSucc).map M.subtype := by
        dsimp only [N]; rw [dif_pos (show i.castSucc.1 ≤ k from Nat.le_of_lt hi)]; rfl
      have hsc : N i.succ = (N₁ i₁.succ).map M.subtype := by
        dsimp only [N]; rw [dif_pos (show i.succ.1 ≤ k from hi)]; rfl
      rw [hcs, hsc]; let f : N₁ i₁.succ ≃* (N₁ i₁.succ).map M.subtype :=
        equivMapOfInjective (N₁ i₁.succ) M.subtype Subtype.val_injective
      have hmap : ((N₁ i₁.castSucc).subgroupOf (N₁ i₁.succ)).map f.toMonoidHom =
          ((N₁ i₁.castSucc).map M.subtype).subgroupOf ((N₁ i₁.succ).map M.subtype) := by
        ext y; simp only [Subgroup.mem_map, mem_subgroupOf]
        exact ⟨fun ⟨x, hx, hxy⟩ => ⟨x.1, hx, hxy ▸ rfl⟩,
          fun ⟨m, hm, hme⟩ => ⟨⟨m, (hstep i₁).1 hm⟩, hm, Subtype.ext hme⟩⟩
      let _ : ((N₁ i₁.castSucc).subgroupOf (N₁ i₁.succ)).Normal := (hstep i₁).2.fst
      have hn : (((N₁ i₁.castSucc).map M.subtype).subgroupOf
          ((N₁ i₁.succ).map M.subtype)).Normal := by
        rw [← hmap]; exact nm_map f _
      let qe := QuotientGroup.congr _ _ f hmap; refine ⟨map_mono (hstep i₁).1, hn, ?_⟩
      cases (hstep i₁).2.snd with
      | inl hsub => exact Or.inl qe.symm.toEquiv.subsingleton
      | inr hei => rcases hei with ⟨ei⟩; exact Or.inr ⟨qe.symm.trans ei⟩
    · have hik : i.1 = k := by omega
      have hcs : N i.castSucc = M := by
        dsimp only [N]; have hle1 : i.castSucc.1 ≤ k := by change i.1 ≤ k; omega
        rw [dif_pos hle1]
        have he : (⟨i.castSucc.1, Nat.lt_succ_of_le hle1⟩ : Fin (k + 1)) = Fin.last k := Fin.ext hik
        rw [he, hlast]; ext g; simp
      have hsc : N i.succ = ⊤ := by
        dsimp only [N]; have hnl : ¬ (i.succ.1 ≤ k) := by change ¬ (i.1 + 1 ≤ k); omega
        rw [dif_neg hnl]
      rw [hcs, hsc]; have hn : (M.subgroupOf ⊤).Normal := Subgroup.normal_subgroupOf
      have hmap : (M.subgroupOf ⊤).map topEquiv.toMonoidHom = M := by
        ext g; exact ⟨fun ⟨x, hx, hgx⟩ => hgx ▸ hx, fun hg => ⟨⟨g, trivial⟩, hg, rfl⟩⟩
      exact ⟨le_top, hn, Or.inr ⟨(QuotientGroup.congr _ _ topEquiv hmap).trans eQ⟩⟩

private theorem fin_inf {Γ : Type*} [Group Γ] (A B : Subgroup Γ)
    [Finite (Γ ⧸ A)] [Finite (Γ ⧸ B)] : Finite (Γ ⧸ (A ⊓ B : Subgroup Γ)) := by
  have hinj : Injective (fun q : Γ ⧸ (A ⊓ B : Subgroup Γ) => (liftOn' q (fun g => (mk g : Γ ⧸ A))
          (fun _ _ h => qeq.mpr (lr_m h).1),
         liftOn' q (fun g => (mk g : Γ ⧸ B)) (fun _ _ h => qeq.mpr (lr_m h).2))) := by
    intro q₁ q₂ hq; refine inductionOn₂' q₁ q₂ (fun a b hab => ?_) hq
    exact qeq.mpr ⟨qeq.mp (congrArg Prod.fst hab), qeq.mp (congrArg Prod.snd hab)⟩
  exact Finite.of_injective _ hinj

private theorem fin_iInf {Γ : Type*} [Group Γ] {ι : Type*} [Finite ι]
    (A : ι → Subgroup Γ) (hA : ∀ i, Finite (Γ ⧸ A i)) : Finite (Γ ⧸ ⨅ i, A i) := by
  have hinj : Injective (fun (q : Γ ⧸ ⨅ i, A i) (i : ι) => liftOn' q (fun g => (mk g : Γ ⧸ A i))
          (fun _ _ h => qeq.mpr (mem_iInf.mp (lr_m h) i))) := by
    intro q₁ q₂ hq; refine inductionOn₂' q₁ q₂ (fun a b hab => ?_) hq
    apply qeq.mpr
    rw [mem_iInf]; intro i; exact qeq.mp (congrFun hab i)
  exact Finite.of_injective _ hinj

private theorem ch_core {M : Type*} [Group M] (hfg : Group.FG M) {P : Subgroup M}
    [P.Normal] (hPf : Finite (M ⧸ P)) :
    ∃ C : Subgroup M, C ≤ P ∧ (∀ α : M ≃* M, C.map α.toMonoidHom = C) ∧ Finite (M ⧸ C) := by
  let _ := hPf; rcases Group.fg_iff.mp hfg with ⟨S, hScl, hSfin⟩; let _ : Finite S := hSfin
  have _ : Finite (M →* M ⧸ P) := Finite.of_injective (fun (φ : M →* M ⧸ P) (s : S) => φ s.1)
    fun φ₁ φ₂ h => MonoidHom.ext fun x => closure_induction
      (p := fun y _ => φ₁ y = φ₂ y) (fun s hs => congrFun h ⟨s, hs⟩)
      (by rw [map_one, map_one]) (fun _ _ _ _ e₁ e₂ => by rw [map_mul, map_mul, e₁, e₂])
      (fun _ _ e => by rw [map_inv, map_inv, e]) (hScl ▸ mem_top x)
  let C : Subgroup M := ⨅ φ : M →* M ⧸ P, φ.ker; have hCf : Finite (M ⧸ C) := fin_iInf _ fun φ =>
    Finite.of_injective (kerLift φ) (kerLift_injective φ)
  have hCle : C ≤ P := fun x hx => (eq_one_iff x).mp (mem_iInf.mp hx (mk' P))
  refine ⟨C, hCle, fun α => le_antisymm ?_ ?_, hCf⟩
  · rintro _ ⟨x, hx, rfl⟩; exact mem_iInf.mpr fun φ => mem_iInf.mp hx (φ.comp α.toMonoidHom)
  · intro y hy; refine ⟨α.symm y, mem_iInf.mpr fun φ => ?_, α.apply_symm_apply y⟩
    change (φ.comp α.symm.toMonoidHom) y = 1; exact mem_iInf.mp hy _

private theorem pZ_core {Γ : Type*} [Group Γ] (hΓ : IsPolycyclicByFinite Γ) :
    ∃ P : Subgroup Γ, P.Normal ∧ Finite (Γ ⧸ P) ∧ PlZ P := by
  rcases hl_pbf hΓ with ⟨_, k, N, isInf, _, h0, hlast, hstep⟩
  have hcore : ∀ j : Fin (k + 1), ∃ P : Subgroup (N j), P.Normal ∧ Finite (N j ⧸ P) ∧ PlZ P :=
    Fin.induction (motive := fun j => ∃ P : Subgroup (N j), P.Normal ∧ Finite (N j ⧸ P) ∧ PlZ P)
      (by
        have _ : Subsingleton (N 0) := ⟨fun a b => Subtype.ext
          ((mem_bot.mp (h0 ▸ a.2)).trans (mem_bot.mp (h0 ▸ b.2)).symm)⟩
        exact ⟨⊥, inferInstance, Quotient.finite _,
          ⟨0, ![⊥], rfl, eq_top_iff.mpr fun x _ => mem_bot.mpr (Subsingleton.elim x 1),
            fun x => Fin.elim0 x⟩⟩)
      (fun i ⟨P, hPN, hPf, hPZ⟩ => by
        let _ := hPN; let _ := hPf; rcases hstep i with ⟨hle, hMN, hfac⟩; let _ := hMN
        let M : Subgroup (N i.succ) := (N i.castSucc).subgroupOf (N i.succ)
        let eM : N i.castSucc ≃* M :=
          { toFun := fun x => ⟨⟨x.1, hle x.2⟩, x.2⟩, invFun := fun y => ⟨y.1.1, y.2⟩,
            left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl }
        let PM : Subgroup M := P.map eM.toMonoidHom; have _ : PM.Normal := nm_map eM P
        have hPMf : Finite (M ⧸ PM) := Finite.of_surjective
          (fun q : N i.castSucc ⧸ P => liftOn' q (fun x => mk (eM x))
            fun a b h => qeq.mpr ⟨a⁻¹ * b, lr_m h, by simp⟩)
          fun q => inductionOn' q fun y => ⟨mk (eM.symm y), by
            change mk (eM (eM.symm y)) = _; rw [eM.apply_symm_apply]⟩
        have hPMZ : PlZ PM := pZ_eqv (eM.subgroupMap P) hPZ
        have hMft : ∀ {A : Subgroup M}, Finite (M ⧸ A) →
            Finite (M ⧸ (A.map M.subtype).subgroupOf M) := fun {A} hf => by
          let _ := hf; exact Finite.of_surjective (fun q : M ⧸ A => liftOn' q mk
            fun a b h => qeq.mpr ⟨a⁻¹ * b, lr_m h, rfl⟩)
            fun q => inductionOn' q fun x => ⟨mk x, rfl⟩
        by_cases hi : i ∈ isInf
        · rw [if_pos hi] at hfac; rcases hfac with ⟨eQ⟩
          have hMfg : Group.FG M := pbf_sfg (pbf_sub hΓ (N i.succ)) M
          rcases ch_core hMfg hPMf with ⟨C, hCle, hCchar, hCf⟩; have hCZ : PlZ C := pZ_eqv
            { toFun := fun x => ⟨x.1.1, x.2⟩, invFun := fun y => ⟨⟨y.1, hCle y.2⟩, y.2⟩,
              left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl }
            (pZ_sub hPMZ (C.subgroupOf PM))
          let CG : Subgroup (N i.succ) := C.map M.subtype
          have hCGN : CG.Normal := ⟨fun _ h g => by
            rcases h with ⟨c, hc, rfl⟩
            let α : M ≃* M :=
              { toFun := fun m => ⟨g * m.1 * g⁻¹, hMN.conj_mem m.1 m.2 g⟩,
                invFun := fun m => ⟨g⁻¹ * m.1 * g, by simpa using hMN.conj_mem m.1 m.2 g⁻¹⟩,
                left_inv := fun m => Subtype.ext (by group),
                right_inv := fun m => Subtype.ext (by group),
                map_mul' := fun a b => Subtype.ext (by
                  change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
            have hα : α c ∈ C := hCchar α ▸ ⟨c, hc, rfl⟩; exact ⟨α c, hα, rfl⟩⟩
          let _ := hCGN; let MC : Subgroup (N i.succ ⧸ CG) := M.map (mk' CG)
          have hMCf : Finite MC := by
            let _ := hMft hCf
            exact Finite.of_surjective (fun q : M ⧸ CG.subgroupOf M => liftOn' q
              (fun m => (⟨mk m.1, ⟨m.1, m.2, rfl⟩⟩ : MC))
              fun a b h => Subtype.ext (qeq.mpr (lr_s h)))
              fun ⟨_, m, hm, rfl⟩ => ⟨mk ⟨m, hm⟩, rfl⟩
          let _ := hMCf
          let _ : Fintype (Perm MC) := Fintype.ofFinite _
          rcases mk_surjective (eQ.symm (ofAdd 1)) with ⟨t, ht⟩
          let ht_act : N i.succ ⧸ CG →* Perm MC :=
            { toFun := fun q =>
                { toFun := fun x => ⟨q * x.1 * q⁻¹, by
                    rcases mk_surjective q with ⟨g, rfl⟩; rcases x.2 with ⟨m, hm, hmx⟩
                    rw [← hmx]; exact ⟨g * m * g⁻¹, hMN.conj_mem m hm g, rfl⟩⟩,
                  invFun := fun x => ⟨q⁻¹ * x.1 * q, by
                    rcases mk_surjective q with ⟨g, rfl⟩; rcases x.2 with ⟨m, hm, hmx⟩
                    rw [← hmx]; exact ⟨g⁻¹ * m * g, by simpa using hMN.conj_mem m hm g⁻¹, rfl⟩⟩,
                  left_inv := fun x => Subtype.ext (by group),
                  right_inv := fun x => Subtype.ext (by group) },
              map_one' := Equiv.ext fun x => Subtype.ext (by simp),
              map_mul' := fun a b => Equiv.ext fun x => Subtype.ext (by
                change a * b * x.1 * (a * b)⁻¹ = a * (b * x.1 * b⁻¹) * a⁻¹; group) }
          let d : ℕ := Fintype.card (Perm MC); have hd_pos : 0 < d := Fintype.card_pos
          have hcent : ∀ x : MC, (mk (t ^ d) : N i.succ ⧸ CG) * x.1 =
              x.1 * mk (t ^ d) := fun x => by
            have h1 : ht_act (mk t) ^ d = 1 := pow_card_eq_one; rw [← map_pow, ← mk_pow] at h1
            have h2 : (mk (t ^ d) : N i.succ ⧸ CG) * x.1 * (mk (t ^ d))⁻¹ = x.1 :=
              congrArg Subtype.val (Equiv.congr_fun h1 x)
            conv_rhs => rw [← h2]
            group
          let R : Subgroup (N i.succ) := (zpowers (mk (t ^ d) : N i.succ ⧸ CG)).comap (mk' CG)
          have hRN : R.Normal := ⟨fun r hr g => by
            rcases mem_zpowers_iff.mp hr with ⟨z, hz⟩
            have hgd : ∃ w : ℤ, (t ^ w)⁻¹ * g ∈ M := ⟨toAdd (eQ (mk g)), qeq.mp (eQ.injective (by
                rw [mk_zpow, ht, map_zpow, eQ.apply_symm_apply]
                exact toAdd.injective (mul_one _)))⟩
            rcases hgd with ⟨w, hw⟩
            have hgm : (mk g : N i.succ ⧸ CG) = mk (t ^ w) * mk ((t ^ w)⁻¹ * g) := by
              rw [← mk_mul]; congr 1; group
            have hcm : (mk (t ^ d) : N i.succ ⧸ CG) * mk ((t ^ w)⁻¹ * g) =
                mk ((t ^ w)⁻¹ * g) * mk (t ^ d) :=
              hcent ⟨_, _, hw, rfl⟩
            have hct : (mk (t ^ d) : N i.succ ⧸ CG) * mk (t ^ w) = mk (t ^ w) * mk (t ^ d) := by
              rw [← mk_mul, ← mk_mul, ← zpow_natCast,
                ← _root_.zpow_add, ← _root_.zpow_add, add_comm]
            have hcg : (mk g : N i.succ ⧸ CG) * mk (t ^ d) = mk (t ^ d) * mk g := by
              rw [hgm, mul_assoc, ← hcm, ← mul_assoc, ← hct, mul_assoc]
            have hcz : ∀ u : ℤ, (mk g : N i.succ ⧸ CG) * (mk (t ^ d)) ^ u =
                (mk (t ^ d)) ^ u * mk g := fun u => by
              induction u using Int.induction_on with
              | zero => simp
              | succ n ih =>
                rw [_root_.zpow_add, zpow_one, ← mul_assoc, ih, mul_assoc, hcg, ← mul_assoc]
              | pred n ih =>
                let qg : N i.succ ⧸ CG := mk g; let qt : N i.succ ⧸ CG := mk (t ^ d)
                have hci : qg * qt⁻¹ = qt⁻¹ * qg := by
                  have hc : qg * qt = qt * qg := hcg
                  calc qg * qt⁻¹ = qt⁻¹ * (qt * qg) * qt⁻¹ := by group
                    _ = qt⁻¹ * qg := by rw [← hc]; group
                rw [sub_eq_add_neg, _root_.zpow_add, _root_.zpow_neg_one, ← mul_assoc, ih,
                  mul_assoc, hci,
                  ← mul_assoc]
            refine mem_zpowers_iff.mpr ⟨z, ?_⟩
            have hzr : (mk r : N i.succ ⧸ CG) = (mk (t ^ d)) ^ z := hz.symm
            change (mk (t ^ d) : N i.succ ⧸ CG) ^ z = mk (g * r * g⁻¹)
            rw [mk_mul, mk_mul, mk_inv, hzr, hcz z]; group⟩
          have hRf : Finite (N i.succ ⧸ R) := Finite.of_surjective (fun p : Fin d × MC => mk
              (t ^ p.1.1 * out p.2.1)) fun q => inductionOn' q fun g => by
              let w : ℤ := toAdd (eQ (mk g))
              have hwm : (t ^ w)⁻¹ * g ∈ M := qeq.mp (eQ.injective (by
                rw [mk_zpow, ht, map_zpow, eQ.apply_symm_apply]; exact toAdd.injective (mul_one _)))
              have hrem_nn : 0 ≤ w % (d : ℤ) := Int.emod_nonneg w (by omega)
              let rem : Fin d := ⟨(w % (d : ℤ)).toNat, by
                have := Int.emod_lt_of_pos w (by omega : (0 : ℤ) < d); omega⟩
              let qz : ℤ := w / (d : ℤ); have hw_eq : w = (rem.1 : ℤ) + (d : ℤ) * qz := by
                have hr : (rem.1 : ℤ) = w % (d : ℤ) := Int.toNat_of_nonneg hrem_nn
                rw [hr]; linarith [Int.mul_ediv_add_emod w (d : ℤ)]
              let mc : MC := ⟨mk ((t ^ w)⁻¹ * g), _, hwm, rfl⟩
              refine ⟨(rem, mc), qeq.mpr (mem_zpowers_iff.mpr ⟨qz, ?_⟩)⟩
              have hout : (mk (out mc.1) : N i.succ ⧸ CG) = mk ((t ^ w)⁻¹ * g) := out_eq mc.1
              have hg_split : (mk g : N i.succ ⧸ CG) =
                  mk (t ^ rem.1) * (mk (t ^ d)) ^ qz * mc.1 := by
                change _ = _ * _ * mk ((t ^ w)⁻¹ * g); rw [← mk_zpow, ← mk_mul, ← mk_mul]
                congr 1; rw [← zpow_natCast t d, ← _root_.zpow_mul, ← zpow_natCast t rem.1,
                  ← _root_.zpow_add,
                  ← hw_eq]; group
              have hc1 : (mk (t ^ d) : N i.succ ⧸ CG) ^ qz * mc.1 = mc.1 * (mk (t ^ d)) ^ qz := by
                induction qz using Int.induction_on with
                | zero => simp
                | succ n ih =>
                  rw [_root_.zpow_add, zpow_one, mul_assoc, hcent mc, ← mul_assoc, ih, mul_assoc]
                | pred n ih =>
                  let qt : N i.succ ⧸ CG := mk (t ^ d)
                  have hci : qt⁻¹ * mc.1 = mc.1 * qt⁻¹ := by
                    have hc : qt * mc.1 = mc.1 * qt := hcent mc
                    calc qt⁻¹ * mc.1 = qt⁻¹ * (mc.1 * qt) * qt⁻¹ := by group
                      _ = mc.1 * qt⁻¹ := by rw [← hc]; group
                  rw [sub_eq_add_neg, _root_.zpow_add, _root_.zpow_neg_one, mul_assoc, hci,
                    ← mul_assoc, ih,
                    mul_assoc]
              change _ = mk ((t ^ rem.1 * out mc.1)⁻¹ * g); rw [mk_mul, mk_inv, mk_mul, hout,
                show mk ((t ^ w)⁻¹ * g) = mc.1 from rfl, hg_split, mul_assoc, hc1]
              group
          have hCGR : CG ≤ R := fun c hc => mem_zpowers_iff.mpr ⟨0, by simp [(eq_one_iff c).mpr hc]⟩
          have _ : (CG.subgroupOf R).Normal := ⟨fun x hx r => hCGN.conj_mem x.1 hx r.1⟩
          have hCGZ : PlZ (CG.subgroupOf R) := pZ_eqv
            ((equivMapOfInjective C M.subtype Subtype.val_injective).trans
              { toFun := fun x => ⟨⟨x.1, hCGR x.2⟩, x.2⟩, invFun := fun y => ⟨y.1.1, y.2⟩,
                left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl })
            hCZ
          have htdR : t ^ d ∈ R := mem_zpowers_iff.mpr ⟨1, zpow_one _⟩
          let fRQ : Multiplicative ℤ →* R ⧸ CG.subgroupOf R :=
            { toFun := fun u => mk (⟨t ^ d, htdR⟩ ^ toAdd u)
              map_one' := by simp
              map_mul' := fun a b => by rw [toAdd_mul, _root_.zpow_add, mk_mul] }
          have hRQ : Nonempty ((R ⧸ CG.subgroupOf R) ≃* Multiplicative ℤ) := by
            refine ⟨(ofBijective fRQ ⟨fun a b hab => ?_, fun q => ?_⟩).symm⟩
            · have hm : ((⟨t ^ d, htdR⟩ : R) ^ toAdd a)⁻¹ *
                  ⟨t ^ d, htdR⟩ ^ toAdd b ∈ CG.subgroupOf R :=
                qeq.mp hab
              have hMmem : (t ^ d) ^ (-toAdd a + toAdd b) ∈ M := by
                rcases hm with ⟨c, _, hce⟩; have hv : (t ^ d) ^ (-toAdd a + toAdd b) = c.1 := by
                  rw [_root_.zpow_add, _root_.zpow_neg]; exact hce.symm
                rw [hv]; exact c.2
              have h0 := toAdd.congr_arg (congrArg eQ ((eq_one_iff _).mpr hMmem))
              rw [map_one, toAdd_one, ← zpow_natCast, ← _root_.zpow_mul, mk_zpow, ht,
                map_zpow, eQ.apply_symm_apply, toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_one] at h0
              have hd0 : (d : ℤ) ≠ 0 := by omega
              exact toAdd.injective (by
                have := mul_eq_zero.mp h0; rcases this with h | h <;> omega)
            · refine inductionOn' q fun r => ?_
              rcases mem_zpowers_iff.mp r.2 with ⟨z, hz⟩; refine ⟨ofAdd z, qeq.mpr ?_⟩
              have h1 : (mk ((t ^ d) ^ z) : N i.succ ⧸ CG) = mk r.1 := by rw [mk_zpow]; exact hz
              have hm : ((t ^ d) ^ z)⁻¹ * r.1 ∈ CG := qeq.mp h1
              change ((⟨t ^ d, htdR⟩ : R) ^ z).1⁻¹ * r.1 ∈ CG; rwa [SubgroupClass.coe_zpow]
          exact ⟨R, hRN, hRf, pZ_ext (CG.subgroupOf R) hCGZ hRQ⟩
        · rw [if_neg hi] at hfac; let _ := hfac; let PG : Subgroup (N i.succ) := PM.map M.subtype
          let _ := hMft hPMf
          have _ : Finite (N i.succ ⧸ PG) := f_twr (G := N i.succ) (A := PG) (B := M)
              (by rintro _ ⟨m, _, rfl⟩; exact m.2)
          let Q : Subgroup (N i.succ) := PG.normalCore
          let ePG : PM ≃* PG := equivMapOfInjective PM M.subtype Subtype.val_injective
          let eQP : Q ≃* (Q.subgroupOf PG).map ePG.symm.toMonoidHom :=
            { toFun := fun q => ⟨ePG.symm ⟨q.1, normalCore_le PG q.2⟩,
                ⟨q.1, normalCore_le PG q.2⟩, q.2, rfl⟩
              invFun := fun y => ⟨(ePG y.1).1, by
                rcases y.2 with ⟨z, hz, hzy⟩
                have h1 : ePG y.1 = z := by rw [← hzy]; exact ePG.apply_symm_apply z
                rw [h1]; exact hz⟩
              left_inv := fun q => Subtype.ext (by
                change (ePG (ePG.symm ⟨q.1, normalCore_le PG q.2⟩)).1 = q.1
                rw [ePG.apply_symm_apply])
              right_inv := fun y => Subtype.ext (by
                change ePG.symm ⟨(ePG y.1).1, _⟩ = y.1; exact ePG.symm_apply_apply y.1)
              map_mul' := fun a b => Subtype.ext (map_mul ePG.symm
                  ⟨a.1, normalCore_le PG a.2⟩ ⟨b.1, normalCore_le PG b.2⟩) }
          have hQZ : PlZ Q := pZ_eqv eQP.symm (pZ_sub hPMZ _)
          exact ⟨Q, inferInstance, f_ncr PG, hQZ⟩)
  rcases hcore (Fin.last k) with ⟨P, hPN, hPfin, hPZ⟩; let _ := hPN; let _ := hPfin
  let eTop : N (Fin.last k) ≃* Γ := (subgroupCongr hlast).trans topEquiv
  have _ : (P.map eTop.toMonoidHom).Normal := nm_map eTop P
  exact ⟨P.map eTop.toMonoidHom, inferInstance,
    Finite.of_equiv _ (QuotientGroup.congr P (P.map eTop.toMonoidHom) eTop rfl).toEquiv,
    pZ_eqv (eTop.subgroupMap P) hPZ⟩

private theorem idc_pbf {Γ : Type*} [Group Γ]
    (hΓ : IsPolycyclicByFinite Γ) (Q : Subgroup Γ) (hinf : Infinite (Γ ⧸ Q)) :
    HasInfiniteDoubleCosets Q := by
  rcases hl_pbf hΓ with ⟨h, hh⟩
  induction h using Nat.strong_induction_on generalizing Γ Q with
  | h h ih =>
    rcases pZ_core hΓ with ⟨P, hPN, hPfin, hPZ⟩; have hhP : HasHirschLength P h := by
      rcases hl_pbf (pbf_sub hΓ P) with ⟨hp, hhp⟩; exact (fin_hl hh P hhp).mp hPfin ▸ hhp
    by_cases hh0 : h = 0
    · have _ : Finite Γ := (hl_zero hh).mp hh0; exact False.elim (i_fn hinf (Quotient.finite _))
    · let Q₀ : Subgroup P := Q.subgroupOf P; have hQ₀inf : Infinite (P ⧸ Q₀) := by
        by_contra hfin₀; rw [not_infinite_iff_finite] at hfin₀; rcases hl_pbf
          (pbf_sub (pbf_sub hΓ P) Q₀)
          with ⟨hq₀, hhq₀⟩
        have heq₀ : hq₀ = h := (fin_hl hhP Q₀ hhq₀).mp hfin₀; rcases hl_pbf
          (pbf_sub hΓ Q) with ⟨hq, hhq⟩
        have hle₁ : hq ≤ h := by
          rcases hl_sub hh Q with ⟨h', hh', hQ', _⟩; exact (hl_uq hhq hQ') ▸ hh'
        have hle₂ : hq₀ ≤ hq := by
          let eQ₀ : Q₀ ≃* P.subgroupOf Q :=
            { toFun := fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩,
              invFun := fun y => ⟨⟨y.1.1, y.2⟩, y.1.2⟩, left_inv := fun _ => rfl,
              right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl }
          rcases hl_sub hhq (P.subgroupOf Q) with ⟨h', hh', hP', _⟩
          exact (hl_uq (hl_cg eQ₀ hhq₀) hP') ▸ hh'
        exact i_fn hinf ((fin_hl hh Q hhq).mpr (by omega))
      suffices hPdc : HasInfiniteDoubleCosets Q₀ by
        by_contra hfinDC; rw [HasInfiniteDoubleCosets, not_infinite_iff_finite] at hfinDC
        have hQfin : Finite (Q ⧸ P.subgroupOf Q) := by
          have hinj : Injective (fun q : Q ⧸ P.subgroupOf Q => liftOn' q (fun x => (mk x.1 : Γ ⧸ P))
                  (fun _ _ h => qeq.mpr (lr_s (H := P) (K := Q) h))) := by
            intro q₁ q₂ hq; refine inductionOn₂' q₁ q₂ (fun a b hab => ?_) hq
            have hm : a.1⁻¹ * b.1 ∈ P := qeq.mp (show (mk a.1 : Γ ⧸ P) = mk b.1 from hab)
            exact qeq.mpr hm
          exact Finite.of_injective _ hinj
        let Orb := MulAction.orbitRel.Quotient Q (Γ ⧸ Q); let Cq := Q ⧸ P.subgroupOf Q
        let repOrb : Orb → Γ := fun o => out (out o : Γ ⧸ Q); let repQ : Cq → Q := out
        let dcMap : P ⧸ Q₀ → MulAction.orbitRel.Quotient Q₀ (P ⧸ Q₀) := mk''
        let tag : Orb × Cq × Cq → Option (MulAction.orbitRel.Quotient Q₀ (P ⧸ Q₀)) := fun t =>
            let g : Γ := (repQ t.2.1).1⁻¹ * repOrb t.1 * (repQ t.2.2).1
            if hg : g ∈ P then some (dcMap (mk ⟨g, hg⟩)) else none
        have hcov : ∀ z : MulAction.orbitRel.Quotient Q₀ (P ⧸ Q₀), ∃ t, tag t = some z := by
          intro z; refine inductionOn' z fun pq => ?_
          refine inductionOn' pq fun p => ?_
          let o : Orb := mk'' (mk p.1)
          have hrel : MulAction.orbitRel Q (Γ ⧸ Q) (mk p.1) (out o) := exact' (out_eq o).symm
          rcases hrel with ⟨q₁, hq₁⟩; have hq₁' : mk (q₁.1 * repOrb o) = (mk p.1 : Γ ⧸ Q) := by
            have h1 : (mk (repOrb o) : Γ ⧸ Q) = out o := out_eq _
            calc mk (q₁.1 * repOrb o) = q₁ • mk (repOrb o) := rfl
              _ = q₁ • out o := by rw [h1]
              _ = mk p.1 := hq₁
          have hq₂m : (q₁.1 * repOrb o)⁻¹ * p.1 ∈ Q := qeq.mp hq₁'
          let q₂ : Q := ⟨((q₁.1 * repOrb o)⁻¹ * p.1)⁻¹, Q.inv_mem hq₂m⟩; let c₁ : Cq := mk q₁⁻¹
          let c₂ : Cq := mk q₂⁻¹
          have hu₁ : (repQ c₁).1⁻¹ * q₁.1⁻¹ ∈ P := qo_m (P.subgroupOf Q) q₁⁻¹
          have hu₂ : (repQ c₂).1⁻¹ * q₂.1⁻¹ ∈ P := qo_m (P.subgroupOf Q) q₂⁻¹
          let v₁ : Γ := (repQ c₁).1⁻¹ * q₁.1⁻¹; let v₂ : Γ := (repQ c₂).1⁻¹ * q₂.1⁻¹
          let g : Γ := (repQ c₁).1⁻¹ * repOrb o * (repQ c₂).1
          have hp_eq : p.1 = q₁.1 * repOrb o * q₂.1⁻¹ := by
            change p.1 = q₁.1 * repOrb o * (((q₁.1 * repOrb o)⁻¹ * p.1)⁻¹)⁻¹; group
          have hg_eq : g = v₁ * p.1 * v₂⁻¹ := by dsimp only [g, v₁, v₂]; rw [hp_eq]; group
          have hgP : g ∈ P := by rw [hg_eq]; exact P.mul_mem (P.mul_mem hu₁ p.2) (P.inv_mem hu₂)
          refine ⟨(o, c₁, c₂), ?_⟩
          dsimp only [tag]; rw [dif_pos hgP]; congr 1; apply sound'
          have hv₁Q : v₁ ∈ Q := Q.mul_mem (Q.inv_mem (repQ c₁).2) (Q.inv_mem q₁.2)
          have hv₂Q : v₂ ∈ Q := Q.mul_mem (Q.inv_mem (repQ c₂).2) (Q.inv_mem q₂.2)
          refine ⟨⟨⟨v₁, hu₁⟩, hv₁Q⟩, ?_⟩
          apply qeq.mpr
          change (v₁ * p.1)⁻¹ * g ∈ Q; have hv : (v₁ * p.1)⁻¹ * g = v₂⁻¹ := by rw [hg_eq]; group
          rw [hv]; exact Q.inv_mem hv₂Q
        have hinj : Injective (fun z => (hcov z).choose) := by
          intro z₁ z₂ heq; have heq' : (hcov z₁).choose = (hcov z₂).choose := heq
          have h1 := (hcov z₁).choose_spec; have h2 := (hcov z₂).choose_spec; rw [heq'] at h1
          exact Option.some.inj (h1.symm.trans h2)
        exact i_fn hPdc (Finite.of_injective _ hinj)
      have hPsolv : Group.IsSolvable P := pZ_solv hPZ; rcases hPsolv with ⟨d, hd⟩
      have hne_top : (⊤ : Subgroup P) ≠ ⊥ := by
        intro hbot; have _ : Subsingleton P := ⟨fun a b => by
          have ha : a = 1 := mem_bot.mp (hbot ▸ mem_top a)
          have hb : b = 1 := mem_bot.mp (hbot ▸ mem_top b); rw [ha, hb]⟩
        exact i_fn hQ₀inf (Quotient.finite _)
      have hexA : ∃ A : Subgroup P, A.Normal ∧ A ≠ ⊥ ∧ ∀ x ∈ A, ∀ y ∈ A, x * y = y * x := by
        induction d with
        | zero => exact False.elim (hne_top hd)
        | succ m ihm =>
          by_cases hm : derivedSeries P m = ⊥
          · exact ihm hm
          · refine ⟨derivedSeries P m, inferInstance, hm, fun x hx y hy => ?_⟩
            have hcomm : x * y * x⁻¹ * y⁻¹ ∈ derivedSeries P (m + 1) :=
              commutator_mem_commutator hx hy
            have h1 : x * y * x⁻¹ * y⁻¹ = 1 := mem_bot.mp (hd ▸ hcomm)
            calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
              _ = y * x := by rw [h1, one_mul]
      rcases hexA with ⟨A, hAN, hAne, hAcomm⟩; have hPpoly : IsPolycyclicByFinite P := pbf_sub hΓ P
      rcases hl_pbf (pbf_sub hPpoly A) with ⟨hA, hhA⟩; have hhA_pos : 0 < hA := by
        by_contra h0A; have hAfin : Finite A := (hl_zero hhA).mp (by omega); apply hAne
        ext x
        simp only [mem_bot]; refine ⟨fun hx => ?_, fun hx => hx.symm ▸ A.one_mem⟩
        let _ : Fintype A := Fintype.ofFinite A
        have hp : (⟨x, hx⟩ : A) ^ Fintype.card A = 1 := pow_card_eq_one
        exact pZ_tf hPZ Fintype.card_pos (congrArg Subtype.val hp)
      by_cases hQAinf : Infinite (P ⧸ (Q₀ ⊔ A))
      · rcases hl_pbf (pbf_qt hPpoly A) with ⟨hPA, hhPA⟩
        have hlt : hPA < h := by have hadd := hl_add A hhP hhA hhPA; omega
        let πA := mk' A; let Qbar : Subgroup (P ⧸ A) := (Q₀ ⊔ A).map πA
        have hQbarInf : Infinite ((P ⧸ A) ⧸ Qbar) := by
          have hsurj : Surjective (fun q : (P ⧸ A) ⧸ Qbar => liftOn' q (fun x => liftOn' x
                    (fun p => (mk p : P ⧸ (Q₀ ⊔ A)))
                    (fun p₁ p₂ hp => qeq.mpr (mem_sup_right (lr_m hp))))
                  (fun x₁ x₂ hx => by
                    refine inductionOn₂' x₁ x₂ (fun p₁ p₂ hp => ?_) hx
                    rcases lr_m hp with ⟨w, hw, hweq⟩; apply qeq.mpr
                    have hr : w⁻¹ * (p₁⁻¹ * p₂) ∈ A := qeq.mp hweq
                    have hv : p₁⁻¹ * p₂ = w * (w⁻¹ * (p₁⁻¹ * p₂)) := by group
                    rw [hv]; exact (Q₀ ⊔ A).mul_mem hw (mem_sup_right hr))) := by
            intro q; refine inductionOn' q fun p => ⟨mk (πA p), rfl⟩
          exact Infinite.of_surjective _ hsurj
        have hdcBar : HasInfiniteDoubleCosets Qbar :=
          ih hPA hlt (pbf_qt hPpoly A) Qbar hQbarInf hhPA
        have hsurjDC : Surjective (fun z : MulAction.orbitRel.Quotient Q₀ (P ⧸ Q₀) => liftOn' z
                (fun pq => liftOn' pq (fun p => (mk'' (mk (πA p)) :
                    MulAction.orbitRel.Quotient Qbar ((P ⧸ A) ⧸ Qbar)))
                  (fun p₁ p₂ hp => sound' ⟨1, by
                    simp only [one_smul]; apply qeq.mpr
                    have hpm : p₂⁻¹ * p₁ ∈ Q₀ := by simpa using Q₀.inv_mem (lr_m (H := Q₀) hp)
                    exact ⟨p₂⁻¹ * p₁, mem_sup_left hpm, by rw [map_mul, map_inv]⟩⟩))
                (fun pq₁ pq₂ hrel => by
                  rcases hrel with ⟨q, rfl⟩; refine inductionOn' pq₂ fun p => ?_
                  apply sound'
                  exact ⟨⟨πA q.1, ⟨q.1, mem_sup_left q.2, rfl⟩⟩, by
                    change mk (πA q.1 * πA p) = mk (πA (q.1 * p)); rw [map_mul]⟩)) := by
          intro z; refine inductionOn' z fun xq => ?_
          refine inductionOn' xq fun x => ?_
          refine inductionOn' x fun p => ⟨mk'' (mk p), rfl⟩
        have _ : Infinite (MulAction.orbitRel.Quotient Qbar ((P ⧸ A) ⧸ Qbar)) := hdcBar
        exact Infinite.of_surjective _ hsurjDC
      · rw [not_infinite_iff_finite] at hQAinf; have hAinf : Infinite (A ⧸ Q₀.subgroupOf A) := by
          by_contra hAfin
          rw [not_infinite_iff_finite] at hAfin
          refine i_fn hQ₀inf ?_
          have _ : Finite ((Q₀ ⊔ A : Subgroup P) ⧸ Q₀.subgroupOf (Q₀ ⊔ A)) := Finite.of_surjective
              (fun q : A ⧸ Q₀.subgroupOf A => liftOn' q (fun a => (mk ⟨a.1, mem_sup_right a.2⟩ :
                  (Q₀ ⊔ A : Subgroup P) ⧸ Q₀.subgroupOf (Q₀ ⊔ A)))
                (fun _ _ hxy => qeq.mpr (lr_s (H := Q₀) (K := A) hxy)))
              (fun q => inductionOn' q fun x => by
                have hx' : x.1 ∈ A ⊔ Q₀ := sup_comm Q₀ A ▸ x.2; rcases sup_dec (A := A) (B := Q₀)
                  (fun a ha u _ => hAN.conj_mem a ha u) hx' with ⟨a, ha, u, hu, hau⟩
                refine ⟨mk ⟨a, ha⟩, qeq.mpr ?_⟩
                change a⁻¹ * x.1 ∈ Q₀; have hv : a⁻¹ * x.1 = u := by rw [hau]; group
                rw [hv]; exact hu)
          exact f_twr (B := Q₀ ⊔ A) le_sup_left
        let _ : CommGroup A := { (inferInstance : Group A) with
            mul_comm := fun x y => Subtype.ext (hAcomm x.1 x.2 y.1 y.2) }
        let Abar := A ⧸ Q₀.subgroupOf A; have hAfg : Group.FG A := pbf_sfg hPpoly A
        have hAbF : Group.FG Abar := by
          rcases Group.fg_iff.mp hAfg with ⟨S, hcl, hfin⟩
          refine Group.fg_iff.mpr ⟨mk' (Q₀.subgroupOf A) '' S, ?_, hfin.image _⟩
          rw [eq_top_iff]; intro q _; refine inductionOn' q fun a => ?_
          have ha : a ∈ closure S := hcl.symm ▸ mem_top a
          exact closure_induction (p := fun a _ => mk' (Q₀.subgroupOf A) a ∈
              closure (mk' (Q₀.subgroupOf A) '' S))
            (fun s hs => subset_closure ⟨s, hs, rfl⟩)
            (by rw [map_one]; exact Subgroup.one_mem _)
            (fun x y _ _ hx hy => by rw [map_mul]; exact Subgroup.mul_mem _ hx hy)
            (fun x _ hx => by rw [map_inv]; exact Subgroup.inv_mem _ hx) ha
        let M_ab := Additive Abar
        let tor : Submodule ℤ M_ab :=
          { carrier := {x : M_ab | ∃ n : ℕ, 0 < n ∧ (n : ℤ) • x = 0},
            add_mem' := fun {x y} ⟨n₁, hn₁, hx⟩ ⟨n₂, hn₂, hy⟩ => ⟨n₁ * n₂, Nat.mul_pos hn₁ hn₂, by
                have h1 : (n₂ : ℤ) • ((n₁ : ℤ) • x) = 0 := by rw [hx, zsmul_zero]
                have h2 : (n₁ : ℤ) • ((n₂ : ℤ) • y) = 0 := by rw [hy, zsmul_zero]
                rw [Nat.cast_mul, zsmul_add, mul_comm (n₁ : ℤ), mul_smul, h1,
                  mul_comm (n₂ : ℤ), mul_smul, h2, add_zero]⟩,
            zero_mem' := ⟨1, Nat.one_pos, zsmul_zero (1 : ℤ)⟩,
            smul_mem' := fun c {x} ⟨n, hn, hx⟩ => ⟨n, hn, by rw [smul_comm, hx, smul_zero]⟩ }
        let F_ab := M_ab ⧸ tor; have hMfg : Module.Finite ℤ M_ab := by
          rcases Group.fg_iff.mp hAbF with ⟨S, hcl, hfin⟩; let _ : Fintype S := hfin.fintype
          refine ⟨⟨hfin.toFinset.image ofMul, ?_⟩⟩
          rw [eq_top_iff]; intro x _; have hx : toMul x ∈ closure S := hcl.symm ▸ mem_top _
          exact closure_induction (p := fun u _ => ofMul u ∈
              Submodule.span ℤ (↑(hfin.toFinset.image ofMul) : Set M_ab))
            (fun s hs => Submodule.subset_span (mem_coe.mpr
              (mem_image.mpr ⟨s, hfin.mem_toFinset.mpr hs, rfl⟩)))
            (Submodule.zero_mem _)
            (fun u v _ _ hu hv => Submodule.add_mem _ hu hv)
            (fun u _ hu => Submodule.neg_mem _ hu) hx
        have hFtf : Module.IsTorsionFree ℤ F_ab := by
          refine Module.isTorsionFree_iff_smul_eq_zero.mpr fun c q hcq => ?_
          by_cases hc : c = 0
          · exact Or.inl hc
          · right
            refine Submodule.Quotient.induction_on tor q (fun x hcq => ?_) hcq
            have hmem : c • x ∈ tor := (Submodule.Quotient.mk_eq_zero tor).mp hcq
            rcases hmem with ⟨n, hn, hnx⟩; apply (Submodule.Quotient.mk_eq_zero tor).mpr
            refine ⟨n * c.natAbs, Nat.mul_pos hn (Int.natAbs_pos.mpr hc), ?_⟩
            rcases Int.natAbs_eq c with hce | hce
            · rw [Nat.cast_mul, ← hce, mul_smul]; exact hnx
            · have hce' : (c.natAbs : ℤ) = -c := by omega
              rw [Nat.cast_mul, hce', mul_smul, neg_smul, zsmul_neg, hnx, neg_zero]
        have _ : Module.Finite ℤ F_ab :=
          Module.Finite.of_surjective (Submodule.mkQ tor) (Submodule.Quotient.mk_surjective tor)
        have _ : Module.Free ℤ F_ab := Module.free_of_finite_type_torsion_free'
        have hFnt : Nontrivial F_ab := by
          by_contra hnot; rw [not_nontrivial_iff_subsingleton] at hnot
          rcases Group.fg_iff.mp hAbF with ⟨S, hcl, hfin⟩; let Sf : Finset Abar := hfin.toFinset
          have htor : ∀ s : Abar, ∃ n : ℕ, 0 < n ∧ s ^ n = 1 := by
            intro s; have h0 : Submodule.Quotient.mk (p := tor) (ofMul s) = 0 :=
              Subsingleton.elim _ _
            rcases (Submodule.Quotient.mk_eq_zero tor).mp h0 with ⟨n, hn, hns⟩
            have hns' : s ^ (n : ℤ) = 1 := hns; rw [zpow_natCast] at hns'; exact ⟨n, hn, hns'⟩
          let ord : Abar → ℕ := fun s => (htor s).choose
          have hsurj : Surjective (fun f : (s : Sf) → Fin (ord s.1) =>
                (Sf.attach.prod fun s => s.1 ^ (f s).1 : Abar)) := by
            intro y; have hy : y ∈ closure S := hcl.symm ▸ mem_top y
            have hgen : ∃ f : (s : Sf) → ℤ, y = Sf.attach.prod fun s => s.1 ^ f s := by
              refine closure_induction
                (p := fun y _ => ∃ f : (s : Sf) → ℤ, y = Sf.attach.prod fun s => s.1 ^ f s)
                (fun s hs => ⟨fun t => if t.1 = s then 1 else 0, by
                  have hsm : s ∈ Sf := hfin.mem_toFinset.mpr hs; rw [prod_eq_single ⟨s, hsm⟩]
                  · simp
                  · intro t _ hne; have htv : t.1 ≠ s := fun h => hne (Subtype.ext h); simp [htv]
                  · intro h; exact False.elim (h (mem_attach _ _))⟩)
                ⟨fun _ => 0, by simp⟩
                (fun u v _ _ ⟨fu, hfu⟩ ⟨fv, hfv⟩ => ⟨fun t => fu t + fv t, by
                  rw [hfu, hfv, ← prod_mul_distrib]
                  refine prod_congr rfl fun t _ => (_root_.zpow_add t.1 _ _).symm⟩)
                (fun u _ ⟨fu, hfu⟩ => ⟨fun t => -fu t, by
                  rw [hfu, ← prod_inv_distrib]
                  refine prod_congr rfl fun t _ => (_root_.zpow_neg t.1 _).symm⟩) hy
            rcases hgen with ⟨f, rfl⟩
            have hpos : ∀ s : Sf, 0 < ord s.1 := fun s => (htor s.1).choose_spec.1
            refine ⟨fun s => ⟨(f s % (ord s.1 : ℤ)).toNat, by
              have hpz : (0 : ℤ) < (ord s.1 : ℤ) := Int.natCast_pos.mpr (hpos s)
              have h1 := Int.emod_nonneg (f s) (ne_of_gt hpz)
              have h2 := Int.emod_lt_of_pos (f s) hpz
              omega⟩, ?_⟩
            refine prod_congr rfl fun s _ => ?_
            have ho0 : (ord s.1 : ℤ) ≠ 0 := by have := hpos s; omega
            have h1 := Int.emod_nonneg (f s) ho0; rw [← zpow_natCast, Int.toNat_of_nonneg h1]
            have hsp : s.1 ^ (ord s.1 : ℤ) = 1 := by
              rw [zpow_natCast]; exact (htor s.1).choose_spec.2
            have hdiv : f s = (ord s.1 : ℤ) * (f s / (ord s.1 : ℤ)) + f s % (ord s.1 : ℤ) :=
              (Int.mul_ediv_add_emod (f s) (ord s.1 : ℤ)).symm
            conv_rhs => rw [hdiv, _root_.zpow_add, _root_.zpow_mul, hsp, _root_.one_zpow, one_mul]
          exact i_fn hAinf (Finite.of_surjective _ hsurj)
        let b := Module.Free.chooseBasis ℤ F_ab
        have hne_idx : Nonempty (Module.Free.ChooseBasisIndex ℤ F_ab) := b.index_nonempty
        let i₀ := Classical.arbitrary (Module.Free.ChooseBasisIndex ℤ F_ab)
        rcases Submodule.Quotient.mk_surjective tor (b i₀) with ⟨x₀, hx₀⟩
        rcases mk_surjective (toMul x₀) with ⟨a₀, ha₀⟩; let powSub : ℕ → Subgroup Abar := fun n =>
          { carrier := {y : Abar | ∃ z : Abar, z ^ (2 ^ n) = y}
            mul_mem' := fun ⟨z₁, h₁⟩ ⟨z₂, h₂⟩ => ⟨z₁ * z₂, by
              have hc : Commute z₁ z₂ := inductionOn₂' z₁ z₂ fun u v => by
                change (mk (u * v) : Abar) = mk (v * u)
                rw [show u * v = v * u from Subtype.ext (hAcomm u.1 u.2 v.1 v.2)]
              rw [hc.mul_pow, h₁, h₂]⟩
            one_mem' := ⟨1, one_pow _⟩, inv_mem' := fun ⟨z, hz⟩ => ⟨z⁻¹, by rw [inv_pow, hz]⟩ }
        have hmk_pow : ∀ (u : A) (k : ℕ), (mk u : Abar) ^ k = mk (u ^ k) :=
          fun u k => by induction k with
            | zero => rfl
            | succ k ihk => rw [pow_succ, pow_succ, ihk]; rfl
        have hmPw : ∀ n : ℕ, (mk (a₀ ^ (2 ^ n)) : Abar) ∈ powSub n :=
          fun n => ⟨mk a₀, hmk_pow a₀ (2 ^ n)⟩
        have hnot_pow : ∀ n : ℕ, (mk (a₀ ^ (2 ^ n)) : Abar) ∉ powSub (n + 1) := by
          intro n ⟨z, hz⟩
          have heqF : (2 ^ (n + 1) : ℤ) • Submodule.Quotient.mk (p := tor) (ofMul z) =
              (2 ^ n : ℤ) • b i₀ := by
            rw [← hx₀]; have h1 : ((2 ^ (n + 1) : ℕ) : ℤ) • ofMul z = ((2 ^ n : ℕ) : ℤ) • x₀ := by
              rw [natCast_zsmul, natCast_zsmul]
              change ofMul (z ^ (2 ^ (n + 1))) = ofMul ((toMul x₀) ^ (2 ^ n))
              congr 1; have ha₀' : (mk a₀ : Abar) = toMul x₀ := ha₀
              rw [← ha₀', hmk_pow, hz]
            have h1' : (2 ^ (n + 1) : ℤ) • ofMul z = (2 ^ n : ℤ) • x₀ := by
              simpa only [Nat.cast_pow, Nat.cast_ofNat] using h1
            have h3 := congrArg (Submodule.mkQ tor) h1'; rw [map_zsmul, map_zsmul] at h3; exact h3
          have hcoord := congrArg (fun v => b.repr v i₀) heqF
          simp only [map_zsmul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self,
            Finsupp.single_eq_same, mul_one] at hcoord
          have hdvd : (2 ^ (n + 1) : ℤ) ∣ (2 ^ n : ℤ) := ⟨b.repr _ i₀, hcoord.symm⟩
          have hle : (2 ^ (n + 1) : ℤ) ≤ (2 ^ n : ℤ) := Int.le_of_dvd (by positivity) hdvd
          have hp2 : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
          have hlt : (2 ^ n : ℤ) < (2 ^ (n + 1) : ℤ) := by rw [pow_succ]; linarith
          linarith
        have hcjpow : ∀ (q : Q₀) (n : ℕ) (a : A), (mk a : Abar) ∈ powSub n →
            (mk (⟨q.1 * a.1 * q.1⁻¹, hAN.conj_mem a.1 a.2 q.1⟩ : A) : Abar) ∈ powSub n := by
          intro q n a ⟨z, hz⟩; refine inductionOn' z (fun w hw => ?_) hz
          have hrel : (w ^ (2 ^ n))⁻¹ * a ∈ Q₀.subgroupOf A := qeq.mp hw
          let α : A →* A :=
            { toFun := fun u => ⟨q.1 * u.1 * q.1⁻¹, hAN.conj_mem u.1 u.2 q.1⟩,
              map_one' := Subtype.ext (by change q.1 * 1 * q.1⁻¹ = 1; group),
              map_mul' := fun u v => Subtype.ext (by
                change q.1 * (u.1 * v.1) * q.1⁻¹ = (q.1 * u.1 * q.1⁻¹) * (q.1 * v.1 * q.1⁻¹)
                group) }
          refine ⟨mk (α w), ?_⟩
          rw [hmk_pow, ← map_pow]; apply qeq.mpr
          change (α (w ^ (2 ^ n)))⁻¹ * α a ∈ Q₀.subgroupOf A
          have hrel' : (w ^ (2 ^ n)).1⁻¹ * a.1 ∈ Q₀ := hrel
          have hv : (q.1 * (w ^ (2 ^ n)).1 * q.1⁻¹)⁻¹ * (q.1 * a.1 * q.1⁻¹) =
              q.1 * ((w ^ (2 ^ n)).1⁻¹ * a.1) * q.1⁻¹ := by group
          have hmem' : (q.1 * (w ^ (2 ^ n)).1 * q.1⁻¹)⁻¹ * (q.1 * a.1 * q.1⁻¹) ∈ Q₀ := by
            rw [hv]; exact Q₀.mul_mem (Q₀.mul_mem q.2 hrel') (Q₀.inv_mem q.2)
          exact hmem'
        have hinj : Injective (fun n : ℕ => (mk'' (mk ((a₀.1) ^ (2 ^ n))) :
                MulAction.orbitRel.Quotient Q₀ (P ⧸ Q₀))) := by
          intro n₁ n₂ heq; rcases exact' heq with ⟨q₁, hq₁⟩
          have hq₂ : (q₁.1 * a₀.1 ^ (2 ^ n₂))⁻¹ * a₀.1 ^ (2 ^ n₁) ∈ Q₀ := qeq.mp hq₁
          let c : P := q₁.1 * a₀.1 ^ (2 ^ n₂) * q₁.1⁻¹
          have hcA : c ∈ A := hAN.conj_mem _ (A.pow_mem a₀.2 _) q₁.1
          have hdiff : (⟨c, hcA⟩ : A)⁻¹ * a₀ ^ (2 ^ n₁) ∈ Q₀.subgroupOf A := by
            change c⁻¹ * (a₀ ^ (2 ^ n₁)).1 ∈ Q₀; rw [SubmonoidClass.coe_pow]
            have hv : c⁻¹ * a₀.1 ^ (2 ^ n₁) =
                q₁.1 * ((q₁.1 * a₀.1 ^ (2 ^ n₂))⁻¹ * a₀.1 ^ (2 ^ n₁)) := by
              dsimp only [c]; group
            rw [hv]; exact Q₀.mul_mem q₁.2 hq₂
          have hmk : (mk (⟨c, hcA⟩ : A) : Abar) = (mk (a₀ ^ (2 ^ n₁)) : Abar) := qeq.mpr hdiff
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hm₂ : (mk (⟨c, hcA⟩ : A) : Abar) ∈ powSub n₂ :=
              hcjpow q₁ n₂ (a₀ ^ (2 ^ n₂)) (hmPw n₂)
            rw [hmk] at hm₂; have hmono : ∀ a b : ℕ, a ≤ b → powSub b ≤ powSub a := by
              intro a b hab y ⟨z, hz⟩; refine ⟨z ^ (2 ^ (b - a)), ?_⟩
              rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hab, hz]
            exact hnot_pow n₁ (hmono (n₁ + 1) n₂ hlt hm₂)
          · have hcm : (mk (a₀ ^ (2 ^ n₂)) : Abar) = mk
                  (⟨q₁.1⁻¹ * c * (q₁.1⁻¹)⁻¹, hAN.conj_mem c hcA q₁.1⁻¹⟩ : A) := by
              congr 1; apply Subtype.ext
              rw [SubmonoidClass.coe_pow]; dsimp only [c]; group
            have hm₁ : (mk (a₀ ^ (2 ^ n₂)) : Abar) ∈ powSub n₁ := by
              rw [hcm]; exact hcjpow q₁⁻¹ n₁ ⟨c, hcA⟩ (hmk.symm ▸ hmPw n₁)
            have hmono : ∀ a b : ℕ, a ≤ b → powSub b ≤ powSub a := by
              intro a b hab y ⟨z, hz⟩; refine ⟨z ^ (2 ^ (b - a)), ?_⟩
              rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hab, hz]
            exact hnot_pow n₂ (hmono (n₂ + 1) n₁ hgt hm₁)
        exact Infinite.of_injective _ hinj

/-! #### Fitting Subgroup and Mal'cev Center Commensuration -/

private def lOpt {G : Type*} [Group G] (A : Subgroup G) : ℕ → Subgroup G
  | 0 => ⊤
  | 1 => A
  | n + 2 => ⁅A, lOpt A (n + 1)⁆

private theorem lcs_nrm {G : Type*} [Group G] (A : Subgroup G) [A.Normal] :
    ∀ n : ℕ, (lOpt A n).Normal
  | 0 => (inferInstance : (⊤ : Subgroup G).Normal)
  | 1 => (inferInstance : A.Normal)
  | n + 2 => by
    have _ := lcs_nrm A (n + 1); change ⁅A, lOpt A (n + 1)⁆.Normal; exact inferInstance

private theorem lcs_map {G : Type*} [Group G] (A : Subgroup G) :
    ∀ n : ℕ, lOpt A (n + 1) = ((⊤ : Subgroup A).lowerCentralSeries n).map A.subtype
  | 0 => by
    change A = (⊤ : Subgroup A).map A.subtype; ext x
    exact ⟨fun hx => ⟨⟨x, hx⟩, trivial, rfl⟩, fun ⟨y, _, hy⟩ => hy ▸ y.2⟩
  | n + 1 => by
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_comm]
    change ⁅A, lOpt A (n + 1)⁆ =
      (⁅(⊤ : Subgroup A), (⊤ : Subgroup A).lowerCentralSeries n⁆ : Subgroup A).map A.subtype
    rw [lcs_map A n]; refine le_antisymm (commutator_le.mpr ?_) ?_
    · rintro a ha _ ⟨b, hb, rfl⟩
      exact ⟨⁅(⟨a, ha⟩ : A), b⁆, commutator_mem_commutator trivial hb, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      rw [Subgroup.commutator_def] at hz
      exact closure_induction (fun _ hw => by
          rcases hw with ⟨a, _, b, hb, rfl⟩; exact commutator_mem_commutator a.2 ⟨b, hb, rfl⟩)
        (Subgroup.one_mem _) (fun _ _ _ _ => Subgroup.mul_mem _)
        (fun _ _ => Subgroup.inv_mem _) hz

private theorem nl_sup {G : Type*} [Group G] (N₁ N₂ : Subgroup G)
    [N₁.Normal] [N₂.Normal] (h₁ : Group.IsNilpotent N₁) (h₂ : Group.IsNilpotent N₂) :
    Group.IsNilpotent (N₁ ⊔ N₂ : Subgroup G) := by
  rcases Subgroup.nilpotent_iff_lowerCentralSeries.mp h₁ with ⟨c₁, hc₁⟩
  rcases Subgroup.nilpotent_iff_lowerCentralSeries.mp h₂ with ⟨c₂, hc₂⟩
  have hstep : ∀ (A : Subgroup G) [hA : A.Normal] (k : ℕ), lOpt A (k + 1) ≤ lOpt A k := by
    intro A hA k; rcases k with _ | k
    · exact le_top
    · have hB := lcs_nrm A (k + 1)
      exact commutator_le.mpr fun a _ b hb =>
        (lOpt A (k + 1)).mul_mem (hB.conj_mem b hb a) ((lOpt A (k + 1)).inv_mem hb)
  have hmono : ∀ (A : Subgroup G) [A.Normal] {a b : ℕ}, a ≤ b → lOpt A b ≤ lOpt A a := by
    intro A _ a b hab; induction hab with
    | refl => exact le_rfl
    | @step k _ ih => exact le_trans (hstep A k) ih
  have hcOp : ∀ (A : Subgroup G) [hA : A.Normal] (k : ℕ),
      ⁅A, lOpt A k⁆ ≤ lOpt A (k + 1) := by
    intro A hA k; rcases k with _ | k
    · exact commutator_le.mpr fun a ha b _ => by
        rw [commutatorElement_def, show a * b * a⁻¹ * b⁻¹ = a * (b * a⁻¹ * b⁻¹) by group]
        exact A.mul_mem ha (hA.conj_mem a⁻¹ (A.inv_mem ha) b)
    · exact le_rfl
  have hcomm_r : ∀ (A B : Subgroup G) [A.Normal] [hB : B.Normal], ⁅A, B⁆ ≤ B := fun A B _ hB =>
    commutator_le.mpr fun a _ b hb => B.mul_mem (hB.conj_mem b hb a) (B.inv_mem hb)
  have hmk_comm : ∀ {Q : Subgroup G} [Q.Normal] {x y : G}, ⁅x, y⁆ ∈ Q → (mk x : G ⧸ Q) * mk y =
        mk y * mk x := fun {Q} _ {x y} h => by
    let a : G ⧸ Q := mk x; let b : G ⧸ Q := mk y
    have h0 : (mk ⁅x, y⁆ : G ⧸ Q) = 1 := (QuotientGroup.eq_one_iff ⁅x, y⁆).mpr h
    have h1 : a * b * a⁻¹ * b⁻¹ = 1 := by
      rw [commutatorElement_def, mk_mul, mk_mul, mk_mul, mk_inv, mk_inv] at h0; exact h0
    change a * b = b * a; rw [← one_mul (b * a), ← h1]; group
  let T : (m : ℕ) → Fin (m + 1) → Subgroup G := fun m i => lOpt N₁ i.1 ⊓ lOpt N₂ (m - i.1)
  have hTN : ∀ m i, (T m i).Normal := fun m i => by
    have _ := lcs_nrm N₁ i.1; have _ := lcs_nrm N₂ (m - i.1); exact inferInstance
  let P : ℕ → Subgroup G := fun m => ⨆ i : Fin (m + 1), T m i
  have hPN : ∀ m, (P m).Normal := fun m => ⟨fun x hx g =>
    @Subgroup.iSup_induction G _ _ (T m) (fun y => g * y * g⁻¹ ∈ P m) x hx
      (fun i y hy => mem_iSup_of_mem i ((hTN m i).conj_mem y hy g))
      (by simp) fun u v hu hv => by
        rw [show g * (u * v) * g⁻¹ = (g * u * g⁻¹) * (g * v * g⁻¹) by group]
        exact (P m).mul_mem hu hv⟩
  have hlcs : ∀ m : ℕ, lOpt (N₁ ⊔ N₂) m ≤ P m := fun m => by
    induction m with
    | zero => exact le_trans le_top (le_trans (by simp [T, lOpt]) (le_iSup (T 0) 0))
    | succ m ih =>
      rcases m with _ | m
      · exact sup_le (le_trans (le_inf le_rfl le_top) (le_iSup (T 1) ⟨1, by omega⟩))
          (le_trans (le_inf le_top le_rfl) (le_iSup (T 1) ⟨0, by omega⟩))
      · have _ := hPN (m + 2)
        refine le_trans (commutator_mono le_rfl ih) (commutator_le.mpr fun x hx y hy =>
            (eq_one_iff ⁅x, y⁆).mp ?_)
        have hx1 : ∃ a ∈ N₁, ∃ b ∈ N₂, a * b = x := by
          let S12 : Subgroup G :=
            { carrier := {g | ∃ a ∈ N₁, ∃ b ∈ N₂, a * b = g},
              one_mem' := ⟨1, N₁.one_mem, 1, N₂.one_mem, mul_one 1⟩,
              mul_mem' := fun ⟨a₁, ha₁, b₁, hb₁, e₁⟩ ⟨a₂, ha₂, b₂, hb₂, e₂⟩ =>
                ⟨a₁ * (b₁ * a₂ * b₁⁻¹), N₁.mul_mem ha₁ (‹N₁.Normal›.conj_mem a₂ ha₂ b₁), b₁ * b₂,
                  N₂.mul_mem hb₁ hb₂, by rw [← e₁, ← e₂]; group⟩,
              inv_mem' := fun ⟨a, ha, b, hb, e⟩ => ⟨b⁻¹ * a⁻¹ * b,
                by simpa using ‹N₁.Normal›.conj_mem a⁻¹ (N₁.inv_mem ha) b⁻¹, b⁻¹, N₂.inv_mem hb,
                by rw [← e]; group⟩ }
          have hle : N₁ ⊔ N₂ ≤ S12 := sup_le (fun a ha => ⟨a, ha, 1, N₂.one_mem, mul_one a⟩)
            (fun b hb => ⟨1, N₁.one_mem, b, hb, one_mul b⟩)
          exact hle hx
        rcases hx1 with ⟨a, ha, b, hb, rfl⟩
        have ha_c : (mk a : G ⧸ P (m + 2)) * mk y = mk y * mk a :=
          @Subgroup.iSup_induction G _ _ (T (m + 1))
            (fun v => (mk a : G ⧸ P (m + 2)) * mk v = mk v * mk a) y hy
            (fun i v hv => hmk_comm (by
              have h1 : ⁅a, v⁆ ∈ lOpt N₁ (i.1 + 1) :=
                hcOp N₁ i.1 (commutator_mem_commutator ha hv.1)
              have _ := lcs_nrm N₂ (m + 1 - i.1)
              have h2 : ⁅a, v⁆ ∈ lOpt N₂ (m + 1 - i.1) :=
                hcomm_r N₁ _ (commutator_mem_commutator ha hv.2)
              exact mem_iSup_of_mem ⟨i.1 + 1, by omega⟩
                ⟨h1, by rwa [show m + 2 - (i.1 + 1) = m + 1 - i.1 by omega]⟩))
            (by simp) fun u v hu hv => by rw [mk_mul, ← mul_assoc, hu, mul_assoc, hv, ← mul_assoc]
        have hb_c : (mk b : G ⧸ P (m + 2)) * mk y = mk y * mk b :=
          @Subgroup.iSup_induction G _ _ (T (m + 1))
            (fun v => (mk b : G ⧸ P (m + 2)) * mk v = mk v * mk b) y hy
            (fun i v hv => hmk_comm (by
              have _ := lcs_nrm N₁ i.1
              have h1 : ⁅b, v⁆ ∈ lOpt N₁ i.1 := hcomm_r N₂ _ (commutator_mem_commutator hb hv.1)
              have h2 : ⁅b, v⁆ ∈ lOpt N₂ (m + 2 - i.1) := by
                rw [show m + 2 - i.1 = (m + 1 - i.1) + 1 by omega]
                exact hcOp N₂ (m + 1 - i.1) (commutator_mem_commutator hb hv.2)
              exact mem_iSup_of_mem ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ⟨h1, h2⟩))
            (by simp) fun u v hu hv => by rw [mk_mul, ← mul_assoc, hu, mul_assoc, hv, ← mul_assoc]
        let qab : G ⧸ P (m + 2) := mk (a * b); let qy : G ⧸ P (m + 2) := mk y
        have hcom : qab * qy = qy * qab := by
          dsimp only [qab, qy]; rw [mk_mul, mul_assoc, hb_c, ← mul_assoc, ha_c, mul_assoc]
        change qab * qy * qab⁻¹ * qy⁻¹ = 1; rw [hcom]; group
  have hPbot : P (c₁ + c₂ + 1) = ⊥ := iSup_eq_bot.mpr fun i => eq_bot_iff.mpr fun x hx => by
    by_cases hi : c₁ + 1 ≤ i.1
    · have : x ∈ lOpt N₁ (c₁ + 1) := hmono N₁ hi hx.1; rwa [lcs_map, hc₁,
        Subgroup.map_bot] at this
    · have : x ∈ lOpt N₂ (c₂ + 1) := hmono N₂ (by omega : c₂ + 1 ≤ c₁ + c₂ + 1 - i.1) hx.2
      rwa [lcs_map, hc₂, Subgroup.map_bot] at this
  refine Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨c₁ + c₂, eq_bot_iff.mpr fun x hx => ?_⟩
  have h1 : x.1 ∈ (⊥ : Subgroup G) :=
    hPbot ▸ hlcs (c₁ + c₂ + 1) ((lcs_map (N₁ ⊔ N₂) (c₁ + c₂)).symm ▸ ⟨x, hx, rfl⟩)
  exact mem_bot.mpr (Subtype.ext (mem_bot.mp h1))

private def fSub (G : Type*) [Group G] : Subgroup G :=
  sSup {N : Subgroup G | N.Normal ∧ Group.IsNilpotent N}

private theorem m_ft {G : Type*} [Group G] (N : Subgroup G)
    (hN : N.Normal) (hNil : Group.IsNilpotent N) {x : G} (hx : x ∈ N) :
    x ∈ fSub G :=
  (le_sSup (s := {K : Subgroup G | K.Normal ∧ Group.IsNilpotent K}) ⟨hN, hNil⟩) hx

private theorem fit_norm (G : Type*) [Group G] : (fSub G).Normal := by
  refine ⟨fun x hx g => ?_⟩
  have hle : fSub G ≤ (fSub G).comap (conj g).toMonoidHom := by
    refine sSup_le fun N ⟨hN, hNil⟩ => ?_
    intro y hy; have hmem : g * y * g⁻¹ ∈ N := hN.conj_mem y hy g; exact m_ft N hN hNil hmem
  exact hle hx

private theorem f_ch {G : Type*} [Group G] (α : G ≃* G) :
    (fSub G).map α.toMonoidHom = fSub G := by
  have hle : ∀ β : G ≃* G, (fSub G).map β.toMonoidHom ≤ fSub G := by
    intro β; rw [map_le_iff_le_comap]; refine sSup_le fun N ⟨hN, hNil⟩ => ?_
    let N' := N.map β.toMonoidHom; have hN' : N'.Normal := nm_map β N
    have hNil' : Group.IsNilpotent N' := by let eN : N ≃* N' := β.subgroupMap N; exact nl_eqv eN
    intro x hx; change β x ∈ fSub G; exact m_ft N' hN' hNil' ⟨x, hx, rfl⟩
  refine le_antisymm (hle α) fun y hy => ?_
  exact ⟨α.symm y, hle α.symm ⟨y, hy, rfl⟩, α.apply_symm_apply y⟩

private theorem f_nl {G : Type*} [Group G]
    (hfg : ∀ L : Subgroup G, Group.FG L) : Group.IsNilpotent (fSub G) := by
  rcases Group.fg_iff.mp (hfg (fSub G)) with ⟨S, hcl, hfin⟩
  have hgen : ∀ x ∈ fSub G, ∃ N : Subgroup G, N.Normal ∧ Group.IsNilpotent N ∧ x ∈ N := by
    intro x hx
    have hsub : fSub G ≤ {g : G | ∃ N : Subgroup G, N.Normal ∧ Group.IsNilpotent N ∧ g ∈ N} := by
      intro g hg
      let P : Set G := {g : G | ∃ N : Subgroup G, N.Normal ∧ Group.IsNilpotent N ∧ g ∈ N}
      let hPsub : Subgroup G :=
        { carrier := P,
          one_mem' := ⟨⊥, inferInstance, Group.isNilpotent_of_subsingleton, mem_bot.mpr rfl⟩,
          mul_mem' := fun {a b} ⟨N₁, hN₁, hnil₁, ha⟩ ⟨N₂, hN₂, hnil₂, hb⟩ =>
            ⟨N₁ ⊔ N₂, inferInstance, nl_sup N₁ N₂ hnil₁ hnil₂, Subgroup.mul_mem_sup ha hb⟩,
          inv_mem' := fun {a} ⟨N, hN, hnil, ha⟩ => ⟨N, hN, hnil, N.inv_mem ha⟩ }
      have hle : fSub G ≤ hPsub :=
        sSup_le fun N ⟨hN, hnil⟩ _ hy => show ∃ K : Subgroup G,
          K.Normal ∧ Group.IsNilpotent K ∧ _ ∈ K from ⟨N, hN, hnil, hy⟩
      exact hle hg
    exact hsub hx
  have hfin_set : ∀ (T : Finset (fSub G)),
      ∃ N : Subgroup G, N.Normal ∧ Group.IsNilpotent N ∧ ∀ t ∈ T, t.1 ∈ N := by
    intro T; refine Finset.induction_on T
      ⟨⊥, inferInstance, Group.isNilpotent_of_subsingleton, fun _ h => False.elim
        (Finset.notMem_empty _ h)⟩
      fun a T' _ ⟨N₂, hN₂, hnil₂, hT'⟩ => ?_
    rcases hgen a.1 a.2 with ⟨N₁, hN₁, hnil₁, ha⟩
    refine ⟨N₁ ⊔ N₂, inferInstance, nl_sup N₁ N₂ hnil₁ hnil₂, fun t ht => ?_⟩
    rcases mem_insert.mp ht with rfl | ht'
    · exact mem_sup_left ha
    · exact mem_sup_right (hT' t ht')
  rcases hfin_set hfin.toFinset with ⟨N, hN, hnil, hSN⟩; have heq : fSub G = N := by
    refine le_antisymm ?_ (fun _ hx => m_ft N hN hnil hx)
    intro x hx; have hx' : (⟨x, hx⟩ : fSub G) ∈ closure S := hcl.symm ▸ mem_top _
    exact closure_induction (p := fun y _ => y.1 ∈ N) (fun s hs => hSN s (hfin.mem_toFinset.mpr hs))
      N.one_mem
      (fun _ _ _ _ ha hb => N.mul_mem ha hb)
      (fun _ _ ha => N.inv_mem ha) hx'
  exact nl_eqv (subgroupCongr heq).symm

private theorem f_nq {G : Type*} [Group G]
    (hfg : ∀ L : Subgroup G, Group.FG L) (U : Subgroup G) [hUN : U.Normal] :
    (fSub U).map U.subtype = fSub G ⊓ U := by
  have hfgU : ∀ K : Subgroup U, Group.FG K := fun K => by
    rcases Group.fg_iff.mp (hfg (K.map U.subtype)) with ⟨S, hcl, hfin⟩
    let pre : K.map U.subtype → K := fun y =>
      have hyU : y.1 ∈ U := by rcases y.2 with ⟨k, _, hk⟩; exact hk ▸ k.2
      ⟨⟨y.1, hyU⟩, by
        rcases y.2 with ⟨k, hk, heq⟩; exact (Subtype.ext heq : k = ⟨y.1, hyU⟩) ▸ hk⟩
    refine Group.fg_iff.mpr ⟨pre '' S, ?_, hfin.image pre⟩
    rw [eq_top_iff]; intro k _; have hk : (⟨k.1.1, ⟨k, k.2, rfl⟩⟩ : K.map U.subtype) ∈ closure S :=
      hcl.symm ▸ mem_top _
    exact closure_induction (p := fun y _ => pre y ∈ closure (pre '' S))
      (fun s hs => subset_closure ⟨s, hs, rfl⟩)
      (Subgroup.one_mem _)
      (fun _ _ _ _ ha hb => Subgroup.mul_mem _ ha hb)
      (fun _ _ ha => Subgroup.inv_mem _ ha) hk
  apply le_antisymm
  · rintro _ ⟨u, hu, rfl⟩; refine ⟨?_, u.2⟩
    let F := (fSub U).map U.subtype; have hFN : F.Normal := by
      refine ⟨fun x hx g => ?_⟩
      rcases hx with ⟨v, hv, rfl⟩
      let α : U ≃* U :=
        { toFun := fun w => ⟨g * w.1 * g⁻¹, hUN.conj_mem w.1 w.2 g⟩,
          invFun := fun w => ⟨g⁻¹ * w.1 * g, by simpa using hUN.conj_mem w.1 w.2 g⁻¹⟩,
          left_inv := fun w => Subtype.ext (by group), right_inv := fun w => Subtype.ext (by group),
          map_mul' := fun w₁ w₂ =>
            Subtype.ext (by
              change g * (w₁.1 * w₂.1) * g⁻¹ = (g * w₁.1 * g⁻¹) * (g * w₂.1 * g⁻¹); group) }
      have hαv : α v ∈ fSub U := by rw [← f_ch α]; exact ⟨v, hv, rfl⟩
      exact ⟨α v, hαv, rfl⟩
    have hFnil : Group.IsNilpotent F := by
      have _ := f_nl hfgU
      exact nl_eqv (equivMapOfInjective (fSub U) U.subtype Subtype.val_injective)
    exact m_ft F hFN hFnil ⟨u, hu, rfl⟩
  · intro g ⟨hgF, hgU⟩; let K : Subgroup U := (fSub G).subgroupOf U
    have _ : (fSub G).Normal := fit_norm G; have hKN : K.Normal := Subgroup.normal_subgroupOf
    have hKnil : Group.IsNilpotent K := by
      have _ := f_nl hfg; let emb : K →* fSub G :=
        { toFun := fun x => ⟨x.1.1, x.2⟩,
          map_one' := rfl, map_mul' := fun _ _ => rfl }
      have hinj : Injective emb := fun a b h =>
        Subtype.ext (Subtype.ext (congrArg (fun z : fSub G => z.1) h))
      have _ : Group.IsNilpotent emb.range := Subgroup.isNilpotent emb.range
      exact nl_eqv (ofBijective emb.rangeRestrict
        ⟨fun a b h => hinj (congrArg Subtype.val h), emb.rangeRestrict_surjective⟩).symm
    exact ⟨⟨g, hgU⟩, m_ft K hKN hKnil hgF, rfl⟩

private theorem malcev {F : Type*} [Group F] [hNil : Group.IsNilpotent F]
    (htf : ∀ (x : F) (n : ℕ), 0 < n → x ^ n = 1 → x = 1)
    {a b : F} {m : ℕ} (hm : 0 < m) (hcomm : a ^ m * b = b * a ^ m) :
    a * b = b * a := by
  have hstep : ∀ (i : ℕ) (y : F), y ∈ Subgroup.upperCentralSeries F i →
      a ^ m * y = y * a ^ m → a * y = y * a := by
    intro i
    induction i with
    | zero =>
      intro y hy _; rw [Subgroup.upperCentralSeries_zero, mem_bot] at hy; simp [hy]
    | succ i ih =>
      intro y hy hcy; let u : F := a * y * a⁻¹ * y⁻¹
      have hu_mem : u ∈ Subgroup.upperCentralSeries F i := by
        have hya : y * a * y⁻¹ * a⁻¹ ∈ Subgroup.upperCentralSeries F i :=
          Subgroup.mem_upperCentralSeries_succ_iff.mp hy a
        have hinv : u = (y * a * y⁻¹ * a⁻¹)⁻¹ := by dsimp only [u]; group
        rw [hinv]; exact (Subgroup.upperCentralSeries F i).inv_mem hya
      have hu_pow : a ^ m * u = u * a ^ m := by
        have hcy' : a ^ m * y⁻¹ = y⁻¹ * a ^ m := by
          calc a ^ m * y⁻¹ = y⁻¹ * (y * a ^ m) * y⁻¹ := by group
            _ = y⁻¹ * (a ^ m * y) * y⁻¹ := by rw [← hcy]
            _ = y⁻¹ * a ^ m := by group
        have hca : a ^ m * a = a * a ^ m := (pow_succ a m).symm.trans (pow_succ' a m)
        have hca' : a ^ m * a⁻¹ = a⁻¹ * a ^ m := by
          calc a ^ m * a⁻¹ = a⁻¹ * (a * a ^ m) * a⁻¹ := by group
            _ = a⁻¹ * (a ^ m * a) * a⁻¹ := by rw [← hca]
            _ = a⁻¹ * a ^ m := by group
        dsimp only [u]
        calc a ^ m * (a * y * a⁻¹ * y⁻¹)
            = (a ^ m * a) * y * a⁻¹ * y⁻¹ := by group
          _ = a * (a ^ m * y) * a⁻¹ * y⁻¹ := by rw [hca]; group
          _ = a * y * (a ^ m * a⁻¹) * y⁻¹ := by rw [hcy]; group
          _ = a * y * a⁻¹ * (a ^ m * y⁻¹) := by rw [hca']; group
          _ = (a * y * a⁻¹ * y⁻¹) * a ^ m := by rw [hcy']; group
      have hau : a * u = u * a := ih u hu_mem hu_pow
      have hconj : ∀ k : ℕ, a ^ k * y * (a ^ k)⁻¹ = u ^ k * y := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          have hauk : a * u ^ k = u ^ k * a := Commute.pow_right hau k
          calc a ^ (k + 1) * y * (a ^ (k + 1))⁻¹
              = a * (a ^ k * y * (a ^ k)⁻¹) * a⁻¹ := by rw [pow_succ']; group
            _ = a * (u ^ k * y) * a⁻¹ := by rw [ihk]
            _ = (a * u ^ k) * y * a⁻¹ := by group
            _ = u ^ k * (a * y * a⁻¹ * y⁻¹) * y := by rw [hauk]; group
            _ = u ^ (k + 1) * y := by change u ^ k * u * y = _; rw [← pow_succ]
      have hum : u ^ m = 1 := by
        have h1 : a ^ m * y * (a ^ m)⁻¹ = y := by rw [hcy]; group
        have h2 : u ^ m * y = y := (hconj m).symm.trans h1
        exact mul_right_cancel (h2.trans (one_mul y).symm)
      have hu1 : u = 1 := htf u m hm hum
      calc a * y = u * y * a := by dsimp only [u]; group
        _ = y * a := by rw [hu1, one_mul]
  rcases hNil with ⟨c, hc⟩; have hb_top : b ∈ Subgroup.upperCentralSeries F c := hc.symm ▸ mem_top b
  exact hstep c b hb_top hcomm

private theorem cent_fin {F : Type*} [Group F] [Group.IsNilpotent F]
    (htf : ∀ (x : F) (n : ℕ), 0 < n → x ^ n = 1 → x = 1)
    (V : Subgroup F) [Finite (F ⧸ V)] :
    (center V).map V.subtype = center F ⊓ V := by
  apply le_antisymm
  · rintro _ ⟨z, hz, rfl⟩; refine ⟨mem_center_iff.mpr fun a => ?_, z.2⟩
    have hex : ∃ m : ℕ, 0 < m ∧ a ^ m ∈ V := by
      have hni : ¬ Injective (fun k : ℕ => (mk (a ^ k) : F ⧸ V)) := not_injective_infinite_finite _
      unfold Injective at hni
      simp only [not_forall] at hni; rcases hni with ⟨k₁, k₂, heq, hne⟩
      wlog hlt : k₁ < k₂ generalizing k₁ k₂
      · exact this k₂ k₁ heq.symm (Ne.symm hne) (by omega)
      refine ⟨k₂ - k₁, by omega, ?_⟩
      have hm : (a ^ k₁)⁻¹ * a ^ k₂ ∈ V := qeq.mp heq
      have hv : a ^ (k₂ - k₁) = (a ^ k₁)⁻¹ * a ^ k₂ := by
        have hk : k₂ = k₁ + (k₂ - k₁) := by omega
        conv_rhs => rw [hk, pow_add]
        group
      rwa [hv]
    rcases hex with ⟨m, hm, ham⟩; have hcomm : a ^ m * z.1 = z.1 * a ^ m :=
      congrArg Subtype.val (mem_center_iff.mp hz ⟨a ^ m, ham⟩)
    exact malcev htf hm hcomm
  · intro x ⟨hxZ, hxV⟩; refine ⟨⟨x, hxV⟩, mem_center_iff.mpr fun v => Subtype.ext ?_, rfl⟩
    exact mem_center_iff.mp hxZ v.1

private theorem cm_sy {G : Type*} [Group G] {A B : Subgroup G}
    (h : IsCommensurable A B) : IsCommensurable B A := by
  rw [IsCommensurable, inf_comm]; exact ⟨h.2, h.1⟩

private theorem f_sinf {G : Type*} [Group G] (A B : Subgroup G)
    (h : Finite (A ⧸ B.subgroupOf A)) : Finite (A ⧸ (A ⊓ B).subgroupOf A) := by
  rwa [show (A ⊓ B).subgroupOf A = B.subgroupOf A by ext x; exact ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩]

private theorem cm_tr {G : Type*} [Group G] {A B C : Subgroup G}
    (h₁ : IsCommensurable A B) (h₂ : IsCommensurable B C) : IsCommensurable A C := by
  have half : ∀ {X Y Z : Subgroup G}, Finite (X ⧸ (X ⊓ Y).subgroupOf X) →
      Finite (Y ⧸ (Y ⊓ Z).subgroupOf Y) → Finite (X ⧸ (X ⊓ Z).subgroupOf X) :=
    fun {X Y Z} hXY hYZ => by
      let _ := hXY; let _ := hYZ
      have _ : Finite ((X ⊓ Y : Subgroup G) ⧸ (X ⊓ Y ⊓ Z).subgroupOf (X ⊓ Y)) :=
        Finite.of_injective (fun q : (X ⊓ Y : Subgroup G) ⧸ (X ⊓ Y ⊓ Z).subgroupOf (X ⊓ Y) =>
          (mk ⟨q.out.1, q.out.2.2⟩ : Y ⧸ (Y ⊓ Z).subgroupOf Y)) fun q₁ q₂ h => by
          rw [← out_eq q₁, ← out_eq q₂]
          exact qeq.mpr ⟨(X ⊓ Y).mul_mem ((X ⊓ Y).inv_mem q₁.out.2) q₂.out.2,
            ((@QuotientGroup.eq Y _ ((Y ⊓ Z).subgroupOf Y) _ _).mp h).2⟩
      let A' : Subgroup X := (X ⊓ Y ⊓ Z).subgroupOf X
      let B' : Subgroup X := (X ⊓ Y).subgroupOf X
      have _ : Finite (B' ⧸ A'.subgroupOf B') := Finite.of_surjective
        (fun q : (X ⊓ Y : Subgroup G) ⧸ (X ⊓ Y ⊓ Z).subgroupOf (X ⊓ Y) =>
          liftOn' q (fun a => mk ⟨⟨a.1, a.2.1⟩, a.2⟩) fun _ _ h => qeq.mpr (lr_s h))
        fun q => inductionOn' q fun b => ⟨mk ⟨b.1.1, b.2⟩, rfl⟩
      have _ : Finite (X ⧸ A') := f_twr (A := A') (B := B') fun _ hx => hx.1
      exact Finite.of_surjective (fun q : X ⧸ A' =>
          liftOn' q (fun x => (mk x : X ⧸ (X ⊓ Z).subgroupOf X)) fun a b h => by
            have hm : (a⁻¹ * b).1 ∈ X ⊓ Y ⊓ Z := lr_s h
            exact qeq.mpr ⟨hm.1.1, hm.2⟩)
        fun q => inductionOn' q fun x => ⟨mk x, rfl⟩
  exact ⟨@half A B C h₁.1 h₂.1,
    inf_comm C A ▸ @half C B A (inf_comm B C ▸ h₂.2) (inf_comm A B ▸ h₁.2)⟩

private theorem cm_cj {G : Type*} [Group G] (A B : Subgroup G) (g : G)
    (h : IsCommensurable A B) :
    IsCommensurable (A.map (conj g).toMonoidHom) (B.map (conj g).toMonoidHom) := by
  have half : ∀ {X Y : Subgroup G}, Finite (X ⧸ (X ⊓ Y).subgroupOf X) →
      Finite (X.map (conj g).toMonoidHom ⧸
        (X.map (conj g).toMonoidHom ⊓ Y.map (conj g).toMonoidHom).subgroupOf
          (X.map (conj g).toMonoidHom)) := fun {X Y} hf => by
    let _ := hf; let e := (conj g).subgroupMap X
    exact Finite.of_surjective (fun q : X ⧸ (X ⊓ Y).subgroupOf X =>
      liftOn' q (fun x => mk (e x)) fun a b hab => by
        have hm : (a⁻¹ * b).1 ∈ X ⊓ Y := lr_s hab
        have hcj : ((e a)⁻¹ * e b).1 = g * (a⁻¹ * b).1 * g⁻¹ := by
          change (g * a.1 * g⁻¹)⁻¹ * (g * b.1 * g⁻¹) = g * (a.1⁻¹ * b.1) * g⁻¹; group
        exact qeq.mpr ⟨⟨_, hm.1, hcj.symm⟩, ⟨_, hm.2, hcj.symm⟩⟩)
      fun q => inductionOn' q fun y => ⟨mk (e.symm y), by
        exact congrArg mk (e.apply_symm_apply y)⟩
  exact ⟨half h.1, inf_comm (B.map (conj g).toMonoidHom)
    (A.map (conj g).toMonoidHom) ▸ half (inf_comm A B ▸ h.2)⟩

private theorem fit_mle {X Y : Type*} [Group X] [Group Y] (f : X ≃* Y) :
    (fSub X).map f.toMonoidHom ≤ fSub Y :=
  map_le_iff_le_comap.mpr (sSup_le fun N ⟨_, hnil⟩ a ha =>
    m_ft (N.map f.toMonoidHom) (nm_map f N)
      (@nl_eqv _ _ _ _ (f.subgroupMap N) hnil) ⟨a, ha, rfl⟩)

private theorem fit_meq {A B : Type*} [Group A] [Group B] (e : A ≃* B) :
    (fSub A).map e.toMonoidHom = fSub B := by
  exact le_antisymm (fit_mle e) fun y hy =>
    ⟨e.symm y, fit_mle e.symm ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩

private theorem fit_cle {G : Type*} [Group G] {V H : Subgroup G} (hVH : V ≤ H)
    (hfin : Finite (H ⧸ V.subgroupOf H)) (hH : IsPolycyclicByFinite H) :
    IsCommensurable ((fSub V).map V.subtype) ((fSub H).map H.subtype) := by
  let _ := hfin
  let U : Subgroup H := (V.subgroupOf H).normalCore
  have _ : Finite (H ⧸ U) := f_ncr (V.subgroupOf H)
  let UV : Subgroup V := (U.map H.subtype).subgroupOf V
  have _ : UV.Normal := ⟨fun x ⟨u, hu, hux⟩ v =>
    ⟨⟨v.1 * u.1 * v.1⁻¹, H.mul_mem (H.mul_mem (hVH v.2) u.2) (H.inv_mem (hVH v.2))⟩,
      (normalCore_normal _).conj_mem u hu ⟨v.1, hVH v.2⟩,
      by change v.1 * u.1 * v.1⁻¹ = v.1 * x.1 * v.1⁻¹; rw [show u.1 = x.1 from hux]⟩⟩
  let eU : U ≃* UV :=
  { toFun := fun u => ⟨⟨u.1.1, normalCore_le (V.subgroupOf H) u.2⟩, u.1, u.2,
    rfl⟩,
      invFun := fun w => ⟨⟨w.1.1, hVH w.1.2⟩, by
        rcases w.2 with ⟨u, hu, hux⟩
        exact (show u = ⟨w.1.1, hVH w.1.2⟩ from Subtype.ext hux) ▸ hu⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl }
  have hFH := f_nq (pbf_sfg hH) U
  have hFV := f_nq (pbf_sfg (pbf_cg (subgroupOfEquivOfLe hVH)
    (pbf_sub hH (V.subgroupOf H)))) UV
  let FH : Subgroup G := (fSub H).map H.subtype; let FV : Subgroup G := (fSub V).map V.subtype
  have hFH_le : (fSub H ⊓ U).map H.subtype ≤ FV ⊓ FH := by
    rintro _ ⟨x, ⟨hxF, hxU⟩, rfl⟩
    rcases (hFH.symm ▸ ⟨hxF, hxU⟩ : x ∈ (fSub U).map U.subtype) with ⟨u, hu, rfl⟩
    have huV : eU u ∈ fSub UV := by rw [← fit_meq eU]; exact ⟨u, hu, rfl⟩
    have hmV : (eU u).1 ∈ fSub V ⊓ UV := by rw [← hFV]; exact ⟨eU u, huV, rfl⟩
    exact ⟨⟨(eU u).1, hmV.1, rfl⟩, ⟨u.1, hxF, rfl⟩⟩
  have hFV_le : (fSub V ⊓ UV).map V.subtype ≤ FV ⊓ FH := by
    rintro _ ⟨x, ⟨hxF, hxU⟩, rfl⟩
    rcases (hFV.symm ▸ ⟨hxF, hxU⟩ : x ∈ (fSub UV).map UV.subtype) with ⟨w, hw, rfl⟩
    have hwU : eU.symm w ∈ fSub U := by rw [← fit_meq eU.symm]; exact ⟨w, hw, rfl⟩
    have hmH : (eU.symm w).1 ∈ fSub H ⊓ U := by rw [← hFH]; exact ⟨eU.symm w, hwU, rfl⟩
    exact ⟨⟨w.1, hxF, rfl⟩, ⟨(eU.symm w).1, hmH.1, rfl⟩⟩
  have _ : Finite (V ⧸ UV) := Finite.of_injective
    (fun q : V ⧸ UV => (mk ⟨q.out.1, hVH q.out.2⟩ : H ⧸ U)) fun q₁ q₂ h => by
      rw [← out_eq q₁, ← out_eq q₂]; exact qeq.mpr ⟨_, (@QuotientGroup.eq H _ U _ _).mp h, rfl⟩
  refine ⟨f_sinf FV FH (Finite.of_injective (fun q : FV ⧸ FH.subgroupOf FV =>
      (mk ⟨q.out.1, by
        rcases q.out.2 with ⟨y, _, hy⟩; exact (show y.1 = _ from hy) ▸ y.2⟩ : V ⧸ UV))
      fun q₁ q₂ h => by
        rw [← out_eq q₁, ← out_eq q₂]
        rcases FV.mul_mem (FV.inv_mem q₁.out.2) q₂.out.2 with ⟨y, hyF, hye⟩
        have hyU : y ∈ UV := by
          convert (@QuotientGroup.eq V _ UV _ _).mp h using 1; exact Subtype.ext hye
        exact qeq.mpr (hFV_le ⟨y, ⟨hyF, hyU⟩, hye⟩).2),
    inf_comm FH FV ▸ f_sinf FH FV (Finite.of_injective (fun q : FH ⧸ FV.subgroupOf FH =>
      (mk ⟨q.out.1, by rcases q.out.2 with ⟨y, _, hy⟩; exact (show y.1 = _ from hy) ▸ y.2⟩ : H ⧸ U))
      fun q₁ q₂ h => by
        rw [← out_eq q₁, ← out_eq q₂]
        rcases FH.mul_mem (FH.inv_mem q₁.out.2) q₂.out.2 with ⟨y, hyF, hye⟩
        have hyU : y ∈ U := by
          convert (@QuotientGroup.eq H _ U _ _).mp h using 1; exact Subtype.ext hye
        exact qeq.mpr (hFH_le ⟨y, ⟨hyF, hyU⟩, hye⟩).1)⟩

private theorem ex_cab {G : Type*} [Group G] (H₀ : Subgroup G)
    (hH₀Z : PlZ H₀) (hH0p : IsPolycyclicByFinite H₀) (hH₀nt : Nontrivial H₀)
    (hcomm : IsCommensurated H₀) :
    ∃ Z : Subgroup G, Z ≤ H₀ ∧ Z ≠ ⊥ ∧ (Z.subgroupOf H₀).Normal ∧
      (∀ x ∈ Z, ∀ y ∈ Z, x * y = y * x) ∧
      (∀ x ∈ Z, ∀ n : ℕ, 0 < n → x ^ n = 1 → x = 1) ∧ IsCommensurated Z := by
  let F : Subgroup H₀ := fSub H₀; have hFnil : Group.IsNilpotent F := f_nl (pbf_sfg hH0p)
  have hFne : F ≠ ⊥ := by
    rcases pZ_solv hH₀Z with ⟨d, hd⟩
    have hex : ∃ A : Subgroup H₀, A.Normal ∧ A ≠ ⊥ ∧ Group.IsNilpotent A := by
      induction d with
      | zero =>
        rcases exists_pair_ne H₀ with ⟨a, b, hab⟩
        exact absurd ((mem_bot.mp (hd ▸ mem_top a)).trans (mem_bot.mp (hd ▸ mem_top b)).symm) hab
      | succ m ih =>
        by_cases hm : derivedSeries H₀ m = ⊥
        · exact ih hm
        · refine ⟨derivedSeries H₀ m, inferInstance, hm, ⟨1, eq_top_iff.mpr fun x _ => ?_⟩⟩
          rw [Subgroup.upperCentralSeries_one, mem_center_iff]; intro y; apply Subtype.ext
          have h1 : y.1 * x.1 * y.1⁻¹ * x.1⁻¹ = 1 :=
            mem_bot.mp (hd ▸ commutator_mem_commutator y.2 x.2)
          calc y.1 * x.1 = (y.1 * x.1 * y.1⁻¹ * x.1⁻¹) * (x.1 * y.1) := by group
            _ = x.1 * y.1 := by rw [h1, one_mul]
    rcases hex with ⟨A, hAN, hAne, hAnil⟩
    exact fun hb => hAne (eq_bot_iff.mpr fun _ hx => hb ▸ m_ft A hAN hAnil hx)
  have hFnt : Nontrivial F := by
    by_contra h; rw [not_nontrivial_iff_subsingleton] at h
    exact hFne (eq_bot_iff.mpr fun x hx => mem_bot.mpr
      (congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : F) 1)))
  let ZH : Subgroup H₀ := (center F).map F.subtype
  have hZHN : ZH.Normal := ⟨fun _ h g => by
    rcases h with ⟨z, hz, rfl⟩
    let αF : F ≃* F := ((conj g).subgroupMap F).trans (subgroupCongr (f_ch (conj g)))
    exact ⟨αF z, mem_center_iff.mpr fun w => by
      simpa [map_mul] using congrArg αF (mem_center_iff.mp hz (αF.symm w)), rfl⟩⟩
  let FG : Subgroup G := F.map H₀.subtype; let Z : Subgroup G := (center FG).map FG.subtype
  let eFG : F ≃* FG :=
    { toFun := fun x => ⟨x.1.1, x.1, x.2, rfl⟩,
      invFun := fun y => ⟨⟨y.1,
          by rcases y.2 with ⟨x, _, h⟩; exact (show x.1 = y.1 from h) ▸ x.2⟩,
        by rcases y.2 with ⟨x, hx, h⟩; exact (show x = ⟨y.1, _⟩ from Subtype.ext h) ▸ hx⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl }
  have hZeq : Z = ZH.map H₀.subtype := by
    ext g; constructor
    · rintro ⟨zf, hz, rfl⟩; refine ⟨(eFG.symm zf).1, ⟨eFG.symm zf, ?_, rfl⟩, rfl⟩
      exact mem_center_iff.mpr fun w => eFG.injective
        (by simpa [map_mul] using mem_center_iff.mp hz (eFG w))
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; refine ⟨eFG z, mem_center_iff.mpr fun w => ?_, rfl⟩
      simpa [map_mul] using congrArg eFG (mem_center_iff.mp hz (eFG.symm w))
  have hZle : Z ≤ H₀ := fun _ ⟨y, _, hy⟩ => by
    rcases y.2 with ⟨x, _, hx⟩; exact (show y.1 = _ from hy) ▸ (show x.1 = y.1 from hx) ▸ x.2
  have hZsub : Z.subgroupOf H₀ = ZH := by
    ext x; rw [mem_subgroupOf, hZeq]
    exact ⟨fun ⟨y, hy, h⟩ => (show y = x from Subtype.ext h) ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  have hZne : Z ≠ ⊥ := fun hb => @Group.IsNilpotent.center_ne_bot F _ hFnt hFnil
    (eq_bot_iff.mpr fun z hz => mem_bot.mpr (Subtype.ext (Subtype.ext
      (mem_bot.mp (hb ▸ hZeq.symm ▸ ⟨z.1, ⟨z, hz, rfl⟩, rfl⟩)))))
  have hFGn : Group.IsNilpotent FG := @nl_eqv _ _ _ _ eFG hFnil
  have hFGtf : ∀ (x : FG) {n : ℕ}, 0 < n → x ^ n = 1 → x = 1 := fun x {n} hn hxn =>
    eFG.symm.injective (Subtype.ext (pZ_tf hH₀Z hn (Subtype.ext (by
      have h1 : (eFG.symm x ^ n : F) = 1 := by rw [← map_pow, hxn, map_one]
      exact congrArg (fun u : F => u.1.1) h1))))
  refine ⟨Z, hZle, hZne, hZsub.symm ▸ hZHN,
    fun _ ha _ hb => by
      rcases ha with ⟨a, ha, rfl⟩; rcases hb with ⟨b, _, rfl⟩
      exact congrArg Subtype.val (mem_center_iff.mp ha b).symm,
    fun x hx n hn hxn => congrArg Subtype.val (pZ_tf hH₀Z hn (x := ⟨x, hZle hx⟩)
      (Subtype.ext (by rwa [SubmonoidClass.coe_pow]))), fun g => ?_⟩
  let Hg : Subgroup G := H₀.map (conj g).toMonoidHom
  let eHg : H₀ ≃* Hg := (conj g).subgroupMap H₀; have hV := hcomm g
  have hFge : FG.map (conj g).toMonoidHom = (fSub Hg).map Hg.subtype := by
    ext y; refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases h with ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨eHg x, fit_meq eHg ▸ ⟨x, hx, rfl⟩, rfl⟩
    · rcases h with ⟨w, hw, rfl⟩
      have hwF : eHg.symm w ∈ fSub H₀ := by rw [← fit_meq eHg.symm]; exact ⟨w, hw, rfl⟩
      exact ⟨(eHg.symm w).1, ⟨eHg.symm w, hwF, rfl⟩,
        congrArg Subtype.val (eHg.apply_symm_apply w)⟩
  have hFcm : IsCommensurable FG (FG.map (conj g).toMonoidHom) := hFge.symm ▸
    cm_tr (cm_sy (fit_cle inf_le_left hV.1 hH0p))
      (fit_cle inf_le_right hV.2 (pbf_cg eHg hH0p))
  let FgG : Subgroup G := FG.map (conj g).toMonoidHom
  let eFg : FG ≃* FgG := (conj g).subgroupMap FG
  have _ : Group.IsNilpotent FgG := @nl_eqv _ _ _ _ eFg hFGn
  have hZinf : Z ⊓ FgG ≤ Z.map (conj g).toMonoidHom := fun _ h => by
    rcases h with ⟨⟨zf, hzf, rfl⟩, hzFg⟩
    let _ := hFcm.2
    have htf' : ∀ (u : FgG) (k : ℕ), 0 < k → u ^ k = 1 → u = 1 := fun u k hk huk =>
      eFg.symm.injective ((hFGtf (eFg.symm u) hk (by rw [← map_pow, huk, map_one])).trans
        (map_one eFg.symm).symm)
    have hcent : (⟨zf.1, hzFg⟩ : FgG) ∈ center FgG := mem_center_iff.mpr fun w => by
      rcases Finite.exists_ne_map_eq_of_infinite
          (fun k : ℕ => (mk (w ^ k) : FgG ⧸ (FG ⊓ FgG).subgroupOf FgG)) with ⟨i, j, hij, heq⟩
      have hex : ∃ m : ℕ, 0 < m ∧ (w ^ m).1 ∈ FG := by
        rcases lt_or_gt_of_ne hij with h | h
        · refine ⟨j - i, by omega, ?_⟩
          have hm : ((w ^ i)⁻¹ * w ^ j).1 ∈ FG ⊓ FgG :=
            (@QuotientGroup.eq FgG _ ((FG ⊓ FgG).subgroupOf FgG) _ _).mp heq
          have he : (w ^ i)⁻¹ * w ^ j = w ^ (j - i) :=
            inv_mul_eq_of_eq_mul (by rw [← pow_add, show i + (j - i) = j by omega])
          rw [he] at hm; exact hm.1
        · refine ⟨i - j, by omega, ?_⟩
          have hm : ((w ^ j)⁻¹ * w ^ i).1 ∈ FG ⊓ FgG :=
            (@QuotientGroup.eq FgG _ ((FG ⊓ FgG).subgroupOf FgG) _ _).mp heq.symm
          have he : (w ^ j)⁻¹ * w ^ i = w ^ (i - j) :=
            inv_mul_eq_of_eq_mul (by rw [← pow_add, show j + (i - j) = i by omega])
          rw [he] at hm; exact hm.1
      rcases hex with ⟨m, hmpos, hwm⟩
      have hcm : w ^ m * ⟨zf.1, hzFg⟩ = ⟨zf.1, hzFg⟩ * w ^ m :=
        Subtype.ext (congrArg (fun u : FG => u.1) (mem_center_iff.mp hzf ⟨(w ^ m).1, hwm⟩))
      exact malcev htf' hmpos hcm
    exact ⟨(eFg.symm ⟨zf.1, hzFg⟩).1, ⟨eFg.symm ⟨zf.1, hzFg⟩, mem_center_iff.mpr fun u =>
      eFg.injective (by simpa [map_mul] using mem_center_iff.mp hcent (eFg u)), rfl⟩,
      congrArg Subtype.val (eFg.apply_symm_apply _)⟩
  let _ := hFcm.1
  exact comm_lfin Z (pbf_cg ((equivMapOfInjective ZH H₀.subtype Subtype.val_injective).trans
      (subgroupCongr hZeq.symm)) (pbf_sub hH0p ZH)) g
    (f_sinf Z _ (Finite.of_injective (fun q : Z ⧸ (Z.map (conj g).toMonoidHom).subgroupOf Z =>
        (mk ⟨q.out.1, by rcases q.out.2 with ⟨u, _, hu⟩; exact (show u.1 = _ from hu) ▸ u.2⟩ :
          FG ⧸ (FG ⊓ FgG).subgroupOf FG)) fun q₁ q₂ h => by
        rw [← out_eq q₁, ← out_eq q₂]
        exact qeq.mpr (hZinf ⟨Z.mul_mem (Z.inv_mem q₁.out.2) q₂.out.2,
          ((@QuotientGroup.eq FG _ ((FG ⊓ FgG).subgroupOf FG) _ _).mp h).2⟩)))

private def IntQ (q : ℚ) : Prop := ∃ z : ℤ, (z : ℚ) = q

private theorem int_zero : IntQ 0 := ⟨0, Int.cast_zero⟩

private theorem int_one : IntQ 1 := ⟨1, Int.cast_one⟩

private theorem isIntRat_intCast (z : ℤ) : IntQ (z : ℚ) := ⟨z, rfl⟩

private theorem int_neg {q : ℚ} (hq : IntQ q) : IntQ (-q) := by
  rcases hq with ⟨z, rfl⟩; exact ⟨-z, Int.cast_neg z⟩

private theorem int_add {q r : ℚ} (hq : IntQ q) (hr : IntQ r) : IntQ (q + r) := by
  rcases hq with ⟨z₁, rfl⟩; rcases hr with ⟨z₂, rfl⟩; exact ⟨z₁ + z₂, Int.cast_add z₁ z₂⟩

private theorem i_ml {q r : ℚ} (hq : IntQ q) (hr : IntQ r) : IntQ (q * r) := by
  rcases hq with ⟨z₁, rfl⟩; rcases hr with ⟨z₂, rfl⟩; exact ⟨z₁ * z₂, Int.cast_mul z₁ z₂⟩

private theorem int_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IntQ (f i)) : IntQ (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using int_zero
  | cons a s has ih =>
    rw [Finset.sum_cons]; exact int_add (hf a (Finset.mem_cons_self a s))
      (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

private theorem int_den (q : ℚ) : IntQ ((q.den : ℚ) * q) :=
  ⟨q.num, by rw [mul_comm, Rat.mul_den_eq_num]⟩

private theorem padicValRat_nonneg_of_isIntRat (p : ℕ) {q : ℚ} (hq : IntQ q) :
    0 ≤ padicValRat p q := by
  rcases hq with ⟨z, rfl⟩; rw [padicValRat.of_int]; exact Nat.cast_nonneg _

private theorem int_of_pval {q : ℚ} (h : ∀ p : ℕ, p.Prime → 0 ≤ padicValRat p q) : IntQ q := by
  by_cases hd : q.den = 1
  · exact ⟨q.num, Rat.coe_int_num_of_den_eq_one hd⟩
  · exfalso
    let p : ℕ := q.den.minFac; have hp : p.Prime := Nat.minFac_prime hd
    let _ : Fact p.Prime := ⟨hp⟩; have hpdvd : p ∣ q.den := Nat.minFac_dvd q.den
    have hnum0 : q.num ≠ 0 := fun hn => hd (by
      have hq0 : q = 0 := Rat.num_eq_zero.mp hn; rw [hq0]; rfl)
    have hnotdvd : ¬ p ∣ q.num.natAbs := fun hpn =>
      hp.not_dvd_one (q.reduced ▸ Nat.dvd_gcd hpn hpdvd)
    have hv_num : padicValRat p (q.num : ℚ) = 0 := by
      rw [padicValRat.of_int]; change (padicValNat p q.num.natAbs : ℤ) = 0
      rw [padicValNat.eq_zero_of_not_dvd hnotdvd]
      rfl
    have hv_den : (1 : ℤ) ≤ padicValRat p (q.den : ℚ) := by
      rw [padicValRat.of_nat]; exact_mod_cast one_le_padicValNat_of_dvd q.den_nz hpdvd
    have hqd : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    have hval : padicValRat p q = padicValRat p (q.num : ℚ) - padicValRat p (q.den : ℚ) := by
      conv_lhs => rw [hqd]
      exact padicValRat.div (Int.cast_ne_zero.mpr hnum0) (Nat.cast_ne_zero.mpr q.den_nz)
    have hge := h p hp; linarith

private theorem pvr_sum {ι : Type*} (p : ℕ) [Fact p.Prime] (s : Finset ι)
    (f : ι → ℚ) (b : ℤ) (hf : ∀ i ∈ s, f i ≠ 0 → b ≤ padicValRat p (f i))
    (hne : ∑ i ∈ s, f i ≠ 0) : b ≤ padicValRat p (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact False.elim (hne Finset.sum_empty)
  | cons a s has ih =>
    rw [Finset.sum_cons] at hne ⊢; by_cases hfa : f a = 0
    · rw [hfa, zero_add] at hne ⊢; exact ih (fun i hi => hf i (Finset.mem_cons_of_mem hi)) hne
    · by_cases hfs : ∑ i ∈ s, f i = 0
      · rw [hfs, add_zero]; exact hf a (Finset.mem_cons_self a s) hfa
      · exact le_trans (le_min (hf a (Finset.mem_cons_self a s) hfa)
          (ih (fun i hi => hf i (Finset.mem_cons_of_mem hi)) hfs))
          (padicValRat.min_le_padicValRat_add hne)

private theorem pval_min {ι : Type*} (p : ℕ)
    [Fact p.Prime] (s : Finset ι) {i₀ : ι} (hi₀ : i₀ ∈ s) (f : ι → ℚ) (hf₀ : f i₀ ≠ 0)
    (hlt : ∀ i ∈ s, i ≠ i₀ → f i ≠ 0 → padicValRat p (f i₀) < padicValRat p (f i)) :
    ∑ i ∈ s, f i ≠ 0 ∧ padicValRat p (∑ i ∈ s, f i) = padicValRat p (f i₀) := by
  let _ : DecidableEq ι := Classical.decEq ι; rw [← add_sum_erase s f hi₀]
  let r : ℚ := ∑ i ∈ s.erase i₀, f i
  change f i₀ + r ≠ 0 ∧ padicValRat p (f i₀ + r) = padicValRat p (f i₀); by_cases hr : r = 0
  · rw [hr, add_zero]; exact ⟨hf₀, rfl⟩
  · have hvr : padicValRat p (f i₀) < padicValRat p r := by
      have h1 : padicValRat p (f i₀) + 1 ≤ padicValRat p r :=
        pvr_sum p (s.erase i₀) f (padicValRat p (f i₀) + 1) (fun i hi hfi => by
            have hlt' := hlt i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi) hfi
            omega) hr
      omega
    have hsum : f i₀ + r ≠ 0 := by
      intro h0; have hreq : r = -f i₀ := eq_neg_of_add_eq_zero_right h0
      rw [hreq, padicValRat.neg] at hvr; exact lt_irrefl _ hvr
    exact ⟨hsum, padicValRat.add_eq_of_lt hsum hf₀ hr hvr⟩

private theorem gauss_mul {f g : Polynomial ℚ} (hf : f.Monic) (hg : g.Monic)
    (hfg : ∀ k : ℕ, IntQ ((f * g).coeff k)) :
    (∀ i : ℕ, IntQ (f.coeff i)) ∧ (∀ j : ℕ, IntQ (g.coeff j)) := by
  have hp_all : ∀ p : ℕ, p.Prime →
      (∀ i : ℕ, 0 ≤ padicValRat p (f.coeff i)) ∧ (∀ j : ℕ, 0 ≤ padicValRat p (g.coeff j)) := by
    intro p hp; let _ : Fact p.Prime := ⟨hp⟩; let nf : ℕ → ℤ := fun i => -padicValRat p (f.coeff i)
    let ng : ℕ → ℤ := fun j => -padicValRat p (g.coeff j)
    let Sf : Finset ℕ := (Finset.range (f.natDegree + 1)).filter (fun i => f.coeff i ≠ 0)
    let Sg : Finset ℕ := (Finset.range (g.natDegree + 1)).filter (fun j => g.coeff j ≠ 0)
    have hdf : f.natDegree ∈ Sf := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_self _),
        by rw [← leadingCoeff, hf]; exact one_ne_zero⟩
    have hdg : g.natDegree ∈ Sg := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_self _),
        by rw [← leadingCoeff, hg]; exact one_ne_zero⟩
    let Mf : ℤ := (Sf.image nf).max' ⟨nf f.natDegree, mem_image_of_mem nf hdf⟩
    let Mg : ℤ := (Sg.image ng).max' ⟨ng g.natDegree, mem_image_of_mem ng hdg⟩
    have hMf_le : ∀ i : ℕ, f.coeff i ≠ 0 → -padicValRat p (f.coeff i) ≤ Mf := fun i hi =>
      Finset.le_max' (Sf.image nf) (nf i) (mem_image_of_mem nf (mem_filter.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hi)), hi⟩))
    have hMg_le : ∀ j : ℕ, g.coeff j ≠ 0 → -padicValRat p (g.coeff j) ≤ Mg := fun j hj =>
      Finset.le_max' (Sg.image ng) (ng j) (mem_image_of_mem ng (mem_filter.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hj)), hj⟩))
    have hMf0 : 0 ≤ Mf := by
      have h1 := hMf_le f.natDegree (mem_filter.mp hdf).2
      rw [← leadingCoeff, hf.leadingCoeff, padicValRat.one, neg_zero] at h1; exact h1
    have hMg0 : 0 ≤ Mg := by
      have h1 := hMg_le g.natDegree (mem_filter.mp hdg).2
      rw [← leadingCoeff, hg.leadingCoeff, padicValRat.one, neg_zero] at h1; exact h1
    have hsum_le : Mf + Mg ≤ 0 := by
      by_contra hpos; have hexf : ∃ i : ℕ, f.coeff i ≠ 0 ∧ -padicValRat p (f.coeff i) = Mf := by
        rcases mem_image.mp (Finset.max'_mem (Sf.image (fun i => -padicValRat p (f.coeff i)))
          ⟨_, mem_image_of_mem _ hdf⟩) with ⟨i, hi, him⟩
        exact ⟨i, (mem_filter.mp hi).2, him⟩
      have hexg : ∃ j : ℕ, g.coeff j ≠ 0 ∧ -padicValRat p (g.coeff j) = Mg := by
        rcases mem_image.mp (Finset.max'_mem (Sg.image (fun j => -padicValRat p (g.coeff j)))
          ⟨_, mem_image_of_mem _ hdg⟩) with ⟨j, hj, hjm⟩
        exact ⟨j, (mem_filter.mp hj).2, hjm⟩
      let i₀ : ℕ := Nat.find hexf; let j₀ : ℕ := Nat.find hexg
      have hi₀ : f.coeff i₀ ≠ 0 ∧ -padicValRat p (f.coeff i₀) = Mf := Nat.find_spec hexf
      have hj₀ : g.coeff j₀ ≠ 0 ∧ -padicValRat p (g.coeff j₀) = Mg := Nat.find_spec hexg
      have hterm₀ : f.coeff i₀ * g.coeff j₀ ≠ 0 := mul_ne_zero hi₀.1 hj₀.1
      have hv₀ : padicValRat p (f.coeff i₀ * g.coeff j₀) = -(Mf + Mg) := by
        rw [padicValRat.mul hi₀.1 hj₀.1]; omega
      have huniq := pval_min p (antidiagonal (i₀ + j₀))
        (i₀ := (i₀, j₀)) (mem_antidiagonal.mpr rfl)
        (fun ab => f.coeff ab.1 * g.coeff ab.2) hterm₀ (fun ab hab hne hnz => by
          have ha0 : f.coeff ab.1 ≠ 0 := left_ne_zero_of_mul hnz
          have hb0 : g.coeff ab.2 ≠ 0 := right_ne_zero_of_mul hnz
          have hsum_ab : ab.1 + ab.2 = i₀ + j₀ := mem_antidiagonal.mp hab
          have hva : -padicValRat p (f.coeff ab.1) ≤ Mf := hMf_le ab.1 ha0
          have hvb : -padicValRat p (g.coeff ab.2) ≤ Mg := hMg_le ab.2 hb0
          rw [hv₀, padicValRat.mul ha0 hb0]; by_cases hlt_a : ab.1 < i₀
          · have hnea : -padicValRat p (f.coeff ab.1) ≠ Mf := fun he =>
              Nat.find_min hexf hlt_a ⟨ha0, he⟩
            omega
          · have hlt_b : ab.2 < j₀ := by
              by_cases hge_b : j₀ ≤ ab.2
              · exfalso; apply hne
                rcases ab with ⟨a, b⟩; dsimp only at hsum_ab hlt_a hge_b
                exact Prod.ext (by omega) (by omega)
              · omega
            have hneb : -padicValRat p (g.coeff ab.2) ≠ Mg := fun he =>
              Nat.find_min hexg hlt_b ⟨hb0, he⟩
            omega)
      have hcoeff : (f * g).coeff (i₀ + j₀) =
          ∑ ab ∈ antidiagonal (i₀ + j₀), f.coeff ab.1 * g.coeff ab.2 :=
        coeff_mul f g (i₀ + j₀)
      have hv_fg : 0 ≤ padicValRat p ((f * g).coeff (i₀ + j₀)) :=
        padicValRat_nonneg_of_isIntRat p (hfg (i₀ + j₀))
      rw [hcoeff, huniq.2, hv₀] at hv_fg; omega
    refine ⟨fun i => ?_, fun j => ?_⟩
    · by_cases hi : f.coeff i = 0
      · rw [hi, padicValRat.zero]
      · have := hMf_le i hi; omega
    · by_cases hj : g.coeff j = 0
      · rw [hj, padicValRat.zero]
      · have := hMg_le j hj; omega
  exact ⟨fun i => int_of_pval fun p hp => (hp_all p hp).1 i,
    fun j => int_of_pval fun p hp => (hp_all p hp).2 j⟩

private theorem cp_sq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (k : ℕ) (_hk : k ≤ d) :
    (A ^ 2).charpoly.coeff (d - k) = (-1 : ℚ) ^ d * ∑ ab ∈ antidiagonal (2 * (d - k)),
        (-1 : ℚ) ^ ab.2 * (A.charpoly.coeff ab.1 * A.charpoly.coeff ab.2) := by
  let M₁ : Matrix (Fin d) (Fin d) (Polynomial ℚ) := A.charmatrix
  let M₂ : Matrix (Fin d) (Fin d) (Polynomial ℚ) :=
    (-1 : Polynomial ℚ) • A.charmatrix.map (compRingHom (-X))
  have hM1e : M₁ = X • (1 : Matrix (Fin d) (Fin d) (Polynomial ℚ)) -
      A.map C := Matrix.ext fun i j => by
    by_cases hij : i = j
    · subst hij; rw [Matrix.sub_apply, Matrix.smul_apply (r := (X : Polynomial ℚ)),
        one_apply_eq, smul_eq_mul, mul_one, Matrix.map_apply]
      exact charmatrix_apply_eq A i
    · rw [Matrix.sub_apply, Matrix.smul_apply (r := (X : Polynomial ℚ)),
        one_apply_ne hij, smul_zero, zero_sub, Matrix.map_apply]
      exact charmatrix_apply_ne A i j hij
  have hM2e : M₂ = X • (1 : Matrix (Fin d) (Fin d) (Polynomial ℚ)) +
      A.map C := Matrix.ext fun i j => by
    by_cases hij : i = j
    · subst hij; rw [Matrix.add_apply, Matrix.smul_apply (r := (X : Polynomial ℚ)),
        one_apply_eq, smul_eq_mul, mul_one, Matrix.map_apply]
      simp [M₂, charmatrix_apply_eq, compRingHom]; ring
    · rw [Matrix.add_apply, Matrix.smul_apply (r := (X : Polynomial ℚ)),
        one_apply_ne hij, smul_zero, zero_add, Matrix.map_apply]
      simp [M₂, charmatrix_apply_ne A i j hij, compRingHom]
  have hX_comm : ((X : Polynomial ℚ) • (1 : Matrix (Fin d) (Fin d) (Polynomial ℚ))) * A.map C =
      A.map C * ((X : Polynomial ℚ) • (1 : Matrix (Fin d) (Fin d) (Polynomial ℚ))) := by
    simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  have hprod : M₁ * M₂ = (A ^ 2).charmatrix.map (compRingHom (X ^ 2)) := by
    have hlhs : M₁ * M₂ = ((X : Polynomial ℚ) ^ 2) • (1 : Matrix (Fin d) (Fin d) (Polynomial ℚ)) -
        A.map C * A.map C := by
      rw [hM1e, hM2e, mul_add, sub_mul, sub_mul, hX_comm, smul_mul_smul_comm, one_mul, sq]; abel
    have hmap_sq : A.map C * A.map C = (A ^ 2).map C := by
      rw [sq, ← Matrix.map_mul (f := (C : ℚ →+* Polynomial ℚ))]
    rw [hlhs, hmap_sq]; ext i j
    by_cases hij : i = j
    · subst hij; simp [charmatrix_apply_eq, compRingHom]
    · simp [one_apply_ne hij, charmatrix_apply_ne (A ^ 2) i j hij, compRingHom]
  have hcomp_det : ∀ (B : Matrix (Fin d) (Fin d) ℚ) (q : Polynomial ℚ),
      B.charpoly.comp q = (B.charmatrix.map (compRingHom q)).det :=
    fun B q => RingHom.map_det (compRingHom q) B.charmatrix
  have hpoly : ((A ^ 2).charpoly).comp (X ^ 2) =
      (-1 : Polynomial ℚ) ^ d * (A.charpoly * A.charpoly.comp (-X)) := by
    rw [hcomp_det, ← hprod, det_mul]
    have hdet₂ : M₂.det = (-1 : Polynomial ℚ) ^ d * A.charpoly.comp (-X) := by
      dsimp only [M₂]; rw [det_smul, Fintype.card_fin, ← hcomp_det]
    change A.charpoly * M₂.det = _; rw [hdet₂]; ring
  have hcomp_X2 : ∀ (P : Polynomial ℚ) (m : ℕ), (P.comp (X ^ 2)).coeff (2 * m) = P.coeff m := by
    intro P m
    induction P using Polynomial.induction_on' with
    | add p q hp hq => rw [add_comp, coeff_add, coeff_add, hp, hq]
    | monomial n a =>
      rw [monomial_comp, ← C_mul_X_pow_eq_monomial, ← pow_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
      by_cases hnm : n = m
      · subst hnm; simp
      · rw [if_neg (by omega : 2 * m ≠ 2 * n), if_neg (Ne.symm hnm)]
  have hcomp_negX : ∀ (P : Polynomial ℚ) (n : ℕ),
      (P.comp (-X)).coeff n = (-1 : ℚ) ^ n * P.coeff n := by
    intro P n
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [add_comp, coeff_add, coeff_add, hp, hq, mul_add]
    | monomial r a =>
      rw [monomial_comp, ← C_mul_X_pow_eq_monomial,
        show (-X : Polynomial ℚ) = C (-1 : ℚ) * X by simp,
        mul_pow, ← mul_assoc, ← map_pow, ← map_mul, coeff_C_mul_X_pow,
        coeff_C_mul_X_pow]
      by_cases hrn : r = n
      · subst hrn; simp [mul_comm]
      · rw [if_neg (Ne.symm hrn), if_neg (Ne.symm hrn), mul_zero]
  have hc := congrArg (fun P : Polynomial ℚ => P.coeff (2 * (d - k))) hpoly; rw [hcomp_X2] at hc
  have hneg1 : ((-1 : Polynomial ℚ) ^ d) = C ((-1 : ℚ) ^ d) := by simp
  rw [hneg1, coeff_C_mul, coeff_mul] at hc; rw [hc]; congr 1; refine sum_congr rfl fun ab _ => ?_
  rw [hcomp_negX]; ring

private theorem grff {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (p : ℕ) [Fact p.Prime]
    (hneg : ∃ j : ℕ, padicValRat p (A.charpoly.coeff j) < 0) :
    ∃ ks : ℕ, 1 ≤ ks ∧ ks ≤ d ∧ ∀ t : ℕ, (A ^ (2 ^ t)).charpoly.coeff (d - ks) ≠ 0 ∧
      (2 ^ t : ℤ) ≤ -padicValRat p ((A ^ (2 ^ t)).charpoly.coeff (d - ks)) := by
  have hcd : ∀ B : Matrix (Fin d) (Fin d) ℚ, B.charpoly.coeff d = 1 := fun B => by
    have h := B.charpoly_monic.leadingCoeff
    rwa [leadingCoeff, B.charpoly_natDegree_eq_dim, Fintype.card_fin] at h
  have hcgt : ∀ (B : Matrix (Fin d) (Fin d) ℚ) {j : ℕ}, d < j → B.charpoly.coeff j = 0 :=
    fun B {j} hj => Polynomial.coeff_eq_zero_of_natDegree_lt
      (by rw [B.charpoly_natDegree_eq_dim, Fintype.card_fin]; exact hj)
  have hvn1 : ∀ (n : ℕ) {q : ℚ}, q ≠ 0 → padicValRat p ((-1 : ℚ) ^ n * q) = padicValRat p q := by
    intro n q _; rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · simp [pow_mul]
    · rw [pow_add, pow_mul]; simp [padicValRat.neg]
  rcases hneg with ⟨j₀, hj₀⟩
  have hj₀ne : A.charpoly.coeff j₀ ≠ 0 := fun h => by rw [h, padicValRat.zero] at hj₀; omega
  have hj₀lt : j₀ < d := by
    by_contra h; rcases lt_or_eq_of_le (Nat.not_lt.mp h) with hgt | rfl
    · exact hj₀ne (hcgt A hgt)
    · rw [hcd A, padicValRat.one] at hj₀; omega
  let S := (Finset.Icc 1 d).filter fun k => A.charpoly.coeff (d - k) ≠ 0
  have hk₀ : d - j₀ ∈ S := mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by rwa [show d - (d - j₀) = j₀ by omega]⟩
  let sl : ℕ → ℚ := fun k => (-padicValRat p (A.charpoly.coeff (d - k)) : ℚ) / k
  let σ₀ : ℚ := (S.image sl).max' ⟨_, mem_image_of_mem sl hk₀⟩
  have hσ₀ : 0 < σ₀ := lt_of_lt_of_le (div_pos
    (by rw [show d - (d - j₀) = j₀ by omega]; exact_mod_cast neg_pos.mpr hj₀)
    (Nat.cast_pos.mpr (by omega))) (Finset.le_max' _ _ (mem_image_of_mem sl hk₀))
  let Smax := S.filter fun k => sl k = σ₀
  have hSne : Smax.Nonempty := by
    rcases mem_image.mp (Finset.max'_mem (S.image sl) ⟨_, mem_image_of_mem sl hk₀⟩) with ⟨k, h1, h2⟩
    exact ⟨k, mem_filter.mpr ⟨h1, h2⟩⟩
  let ks := Smax.max' hSne
  have hksM := mem_filter.mp (Finset.max'_mem Smax hSne)
  have hksI := Finset.mem_Icc.mp (mem_filter.mp hksM.1).1
  let Inv : Matrix (Fin d) (Fin d) ℚ → ℚ → Prop := fun B σ => B.charpoly.coeff (d - ks) ≠ 0 ∧
    (-padicValRat p (B.charpoly.coeff (d - ks)) : ℚ) = σ * ks ∧
    (∀ k ≤ d, B.charpoly.coeff (d - k) ≠ 0 →
      (-padicValRat p (B.charpoly.coeff (d - k)) : ℚ) ≤ σ * k) ∧
    (∀ k, ks < k → k ≤ d → B.charpoly.coeff (d - k) ≠ 0 →
      (-padicValRat p (B.charpoly.coeff (d - k)) : ℚ) < σ * k)
  have hI0 : Inv A σ₀ := ⟨(mem_filter.mp hksM.1).2,
    (div_eq_iff (Nat.cast_ne_zero.mpr (by omega))).mp hksM.2,
    fun k hk hne => by
      rcases Nat.eq_zero_or_pos k with rfl | hkp
      · simp [hcd A, padicValRat.one]
      · exact (div_le_iff₀ (Nat.cast_pos.mpr hkp)).mp (Finset.le_max' _ _
          (mem_image_of_mem sl (mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hkp, hk⟩, hne⟩))),
    fun k hgt hk hne => by
      have hkS : k ∈ S := mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hk⟩, hne⟩
      exact (div_lt_iff₀ (Nat.cast_pos.mpr (by omega))).mp (lt_of_le_of_ne
        (Finset.le_max' _ _ (mem_image_of_mem sl hkS))
        fun he => not_le_of_gt hgt (Finset.le_max' Smax k (mem_filter.mpr ⟨hkS, he⟩)))⟩
  have hIst : ∀ B σ, Inv B σ → Inv (B ^ 2) (2 * σ) := fun B σ ⟨hBne, hBeq, hBle, hBlt⟩ => by
    let tm : ℕ × ℕ → ℚ :=
      fun ab => (-1 : ℚ) ^ ab.2 * (B.charpoly.coeff ab.1 * B.charpoly.coeff ab.2)
    have hbd : ∀ {k : ℕ} (hk : k ≤ d) {ab : ℕ × ℕ}, ab ∈ antidiagonal (2 * (d - k)) →
        tm ab ≠ 0 → (-padicValRat p (tm ab) : ℚ) ≤ 2 * σ * k ∧
          (ab ≠ (d - ks, d - ks) → ks ≤ k → (-padicValRat p (tm ab) : ℚ) < 2 * σ * k) := by
      intro k hk ab hab hnz
      have hp0 := right_ne_zero_of_mul hnz
      have ha := left_ne_zero_of_mul hp0; have hb := right_ne_zero_of_mul hp0
      have hal : ab.1 ≤ d := Nat.not_lt.mp fun h => ha (hcgt B h)
      have hbl : ab.2 ≤ d := Nat.not_lt.mp fun h => hb (hcgt B h)
      have hsm := mem_antidiagonal.mp hab
      have hv : padicValRat p (tm ab) =
          padicValRat p (B.charpoly.coeff ab.1) + padicValRat p (B.charpoly.coeff ab.2) := by
        rw [hvn1 ab.2 hp0, padicValRat.mul ha hb]
      have e1 : d - (d - ab.1) = ab.1 := by omega
      have e2 : d - (d - ab.2) = ab.2 := by omega
      have h1 := e1 ▸ hBle (d - ab.1) (by omega) (e1.symm ▸ ha)
      have h2 := e2 ▸ hBle (d - ab.2) (by omega) (e2.symm ▸ hb)
      have hke : ((d - ab.1 : ℕ) : ℚ) + ((d - ab.2 : ℕ) : ℚ) = 2 * (k : ℚ) := by
        exact_mod_cast (show (d - ab.1) + (d - ab.2) = 2 * k by omega)
      have hsumq : σ * ((d - ab.1 : ℕ) : ℚ) + σ * ((d - ab.2 : ℕ) : ℚ) = 2 * σ * k := by
        calc _ = σ * (((d - ab.1 : ℕ) : ℚ) + (d - ab.2 : ℕ)) := by ring
          _ = 2 * σ * k := by rw [hke]; ring
      refine ⟨by rw [hv]; push_cast; linarith, fun hne hge => ?_⟩
      have hgt : ks < d - ab.1 ∨ ks < d - ab.2 := by
        by_contra hc; exact hne (Prod.ext (by omega) (by omega))
      rcases hgt with g1 | g2
      · have s1 := e1 ▸ hBlt (d - ab.1) g1 (by omega) (e1.symm ▸ ha); rw [hv]; push_cast; linarith
      · have s2 := e2 ▸ hBlt (d - ab.2) g2 (by omega) (e2.symm ▸ hb); rw [hv]; push_cast; linarith
    have htks : tm (d - ks, d - ks) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero hBne hBne)
    have hvks : padicValRat p (tm (d - ks,
      d - ks)) = 2 * padicValRat p (B.charpoly.coeff (d - ks)) := by
      rw [hvn1 _ (mul_ne_zero hBne hBne), padicValRat.mul hBne hBne]; ring
    have hu := pval_min p (antidiagonal (2 * (d - ks)))
      (mem_antidiagonal.mpr (by omega)) tm htks fun ab hab hne hnz => by
        have hs := (hbd hksI.2 hab hnz).2 hne le_rfl
        exact_mod_cast (show (padicValRat p (tm (d - ks, d - ks)) : ℚ) < padicValRat p (tm ab) by
          rw [hvks]; push_cast at hBeq hs ⊢; linarith)
    have hcks := cp_sq B ks hksI.2
    refine ⟨by rw [hcks]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hu.1,
      by rw [hcks, hvn1 d hu.1, hu.2, hvks]; push_cast at hBeq ⊢; linarith,
      fun k hk hne => ?_, fun k hgt hk hne => ?_⟩
    · have hck := cp_sq B k hk
      have hsne : ∑ ab ∈ antidiagonal (2 * (d - k)), tm ab ≠ 0 :=
        fun h0 => hne (by rw [hck, h0, mul_zero])
      have hge := pvr_sum p _ tm (-Int.floor (2 * σ * k))
        (fun ab hab hnz => by
          have : -padicValRat p (tm ab) ≤ Int.floor (2 * σ * k) :=
            Int.le_floor.mpr (by exact_mod_cast (hbd hk hab hnz).1)
          omega) hsne
      rw [hck, hvn1 d hsne]
      exact le_trans (by exact_mod_cast (show -padicValRat p _ ≤ Int.floor (2 * σ * k) by omega))
        (Int.floor_le _)
    · have hck := cp_sq B k hk
      have hsne : ∑ ab ∈ antidiagonal (2 * (d - k)), tm ab ≠ 0 :=
        fun h0 => hne (by rw [hck, h0, mul_zero])
      have hge := pvr_sum p _ tm (-(Int.ceil (2 * σ * k) - 1))
        (fun ab hab hnz => by
          have hne' : ab ≠ (d - ks, d - ks) := fun he => by
            have := mem_antidiagonal.mp hab; rw [he] at this; dsimp at this; omega
          have : -padicValRat p (tm ab) < Int.ceil (2 * σ * k) :=
            Int.lt_ceil.mpr (by exact_mod_cast (hbd hk hab hnz).2 hne' (le_of_lt hgt))
          omega) hsne
      rw [hck, hvn1 d hsne]
      exact_mod_cast Int.lt_ceil.mp (show -padicValRat p _ < Int.ceil (2 * σ * k) by omega)
  have hIall : ∀ t : ℕ, Inv (A ^ (2 ^ t)) ((2 : ℚ) ^ t * σ₀) := fun t => by
    induction t with
    | zero => simpa using hI0
    | succ t ih =>
      rw [pow_succ, pow_mul,
        show (2 : ℚ) ^ (t + 1) * σ₀ = 2 * ((2 : ℚ) ^ t * σ₀) by rw [pow_succ']; ring]
      exact hIst _ _ ih
  have hv0 : (1 : ℤ) ≤ -padicValRat p (A.charpoly.coeff (d - ks)) := by
    have hq : (0 : ℚ) < -padicValRat p (A.charpoly.coeff (d - ks)) := by
      rw [hI0.2.1]; exact mul_pos hσ₀ (Nat.cast_pos.mpr (by omega))
    have hz : (0 : ℤ) < -padicValRat p (A.charpoly.coeff (d - ks)) := by exact_mod_cast hq
    omega
  refine ⟨ks, hksI.1, hksI.2, fun t => ⟨(hIall t).1, ?_⟩⟩
  have hzq : ((-padicValRat p ((A ^ (2 ^ t)).charpoly.coeff (d - ks)) : ℤ) : ℚ) =
      (((2 ^ t : ℤ) * (-padicValRat p (A.charpoly.coeff (d - ks))) : ℤ) : ℚ) := by
    push_cast; rw [(hIall t).2.1, hI0.2.1]; ring
  have hz := Int.cast_injective hzq
  rw [hz]; exact le_mul_of_one_le_right (by positivity) hv0

private theorem jac_tr {d : ℕ} (B : Matrix (Fin d) (Fin d) ℚ) :
    Polynomial.derivative B.charpoly = (adjugate B.charmatrix).trace := by
  let M : Matrix (Fin d) (Fin d) (Polynomial ℚ) := B.charmatrix
  have hderiv_entry : ∀ a b : Fin d, Polynomial.derivative (M a b) = if a = b then 1 else 0 := by
    intro a b; by_cases hab : a = b
    · subst hab; simp [M, charmatrix_apply_eq]
    · rw [if_neg hab]; simp [M, charmatrix_apply_ne B a b hab]
  change Polynomial.derivative M.det = (adjugate M).trace; rw [Matrix.det_apply, map_sum]
  have hterm : ∀ σ : Perm (Fin d), Polynomial.derivative (Perm.sign σ • ∏ i : Fin d, M (σ i) i) =
      ∑ j : Fin d, if σ j = j then
        Perm.sign σ • ∏ i ∈ univ.erase j, M (σ i) i else 0 := by
    intro σ; have hdz : Polynomial.derivative (Perm.sign σ • ∏ i : Fin d, M (σ i) i) =
        Perm.sign σ • Polynomial.derivative (∏ i : Fin d, M (σ i) i) := by
      rcases Int.units_eq_one_or (Perm.sign σ) with hs | hs <;> simp [hs]
    rw [hdz, Polynomial.derivative_prod_finset, Finset.smul_sum]; refine sum_congr rfl fun j _ => ?_
    rw [hderiv_entry (σ j) j]; by_cases hσj : σ j = j
    · rw [if_pos hσj, if_pos hσj, mul_one]
    · rw [if_neg hσj, if_neg hσj, mul_zero, smul_zero]
  simp_rw [hterm]; rw [Finset.sum_comm]; change _ = ∑ j : Fin d, adjugate M j j
  refine sum_congr rfl fun j _ => ?_
  rw [adjugate_apply, Matrix.det_apply]; refine sum_congr rfl fun σ _ => ?_
  by_cases hσj : σ j = j
  · rw [if_pos hσj]; congr 1; rw [← Finset.mul_prod_erase univ _ (mem_univ j)]
    have hdiag : M.updateRow j (Pi.single j 1) (σ j) j = 1 := by
      rw [hσj, Matrix.updateRow_self, Pi.single_eq_same]
    rw [hdiag, one_mul]; refine prod_congr rfl fun i hi => ?_
    have hne : σ i ≠ j := fun he => (Finset.ne_of_mem_erase hi) (σ.injective (he.trans hσj.symm))
    rw [Matrix.updateRow_ne hne]
  · rw [if_neg hσj]; have hprod0 : (∏ i : Fin d, M.updateRow j (Pi.single j 1) (σ i) i) = 0 := by
      refine Finset.prod_eq_zero (mem_univ (σ.symm j)) ?_
      have hne : σ.symm j ≠ j := fun he =>
        hσj (by have h := congrArg σ he; rw [σ.apply_symm_apply] at h; exact h.symm)
      rw [σ.apply_symm_apply, Matrix.updateRow_self, Pi.single_eq_of_ne hne]
    rw [hprod0, smul_zero]

private theorem newton_id {d : ℕ} (B : Matrix (Fin d) (Fin d) ℚ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    -(k : ℚ) * B.charpoly.coeff (d - k) =
      ∑ j ∈ Finset.Icc 1 k, B.charpoly.coeff (d - (k - j)) * (B ^ j).trace := by
  let Q : Polynomial ℚ := B.charpoly
  have hQ_deg : Q.natDegree = d := by simp [Q, B.charpoly_natDegree_eq_dim]
  have hQ_monic : Q.Monic := B.charpoly_monic
  have hQd : Q.coeff d = 1 := by rw [← hQ_deg]; exact hQ_monic.leadingCoeff
  let R : ℕ → Matrix (Fin d) (Fin d) ℚ := fun m =>
    ∑ j ∈ Finset.range (m + 1), Q.coeff (d - (m - j)) • B ^ j
  have hR0 : R 0 = 1 := by simp [R, hQd]
  have hR_step : ∀ m : ℕ, R (m + 1) = B * R m + Q.coeff (d - (m + 1)) • 1 := by
    intro m; dsimp only [R]; rw [Finset.sum_range_succ', Matrix.mul_sum, Nat.sub_zero, pow_zero]
    congr 1; refine sum_congr rfl fun j hj => ?_
    have _ : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [show m + 1 - (j + 1) = m - j by omega, pow_succ', Matrix.mul_smul]
  have hRd : R d = 0 := by
    have hch : Polynomial.aeval B Q = 0 := Matrix.aeval_self_charpoly B
    rw [Polynomial.aeval_eq_sum_range, hQ_deg] at hch
    have heq : R d = ∑ i ∈ Finset.range (d + 1), Q.coeff i • B ^ i := by
      refine sum_congr rfl fun j hj => ?_
      have hjle : j ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [show d - (d - j) = j by omega]
    exact heq.trans hch
  have hR_trace : ∀ m : ℕ, (R m).trace = (d : ℚ) * Q.coeff (d - m) +
        ∑ j ∈ Finset.Icc 1 m, Q.coeff (d - (m - j)) * (B ^ j).trace := by
    intro m; dsimp only [R]; rw [Matrix.trace_sum]
    have hsplit : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
      ext j; simp only [mem_range, mem_insert, Finset.mem_Icc]; omega
    have h0not : (0 : ℕ) ∉ Finset.Icc 1 m := by simp
    rw [hsplit, Finset.sum_insert h0not]; congr 1
    · simp [Matrix.trace_one, Fintype.card_fin, mul_comm]
    · refine sum_congr rfl fun j _ => by simp [Matrix.trace_smul]
  by_cases hkeq : k = d
  · subst hkeq; have ht : (R k).trace = 0 := by rw [hRd, Matrix.trace_zero]
    rw [hR_trace k] at ht; linarith
  · have hlt : k < d := by omega
    let S : Matrix (Fin d) (Fin d) (Polynomial ℚ) :=
      ∑ m ∈ Finset.range d, (R m).map (fun c => Polynomial.monomial (d - 1 - m) c)
    have hScf : ∀ (r : ℕ) (a b : Fin d),
        (S a b).coeff r = if r < d then R (d - 1 - r) a b else 0 := by
      intro r a b
      simp only [S, Matrix.sum_apply, Matrix.map_apply, finsetSum_coeff, coeff_monomial]
      by_cases hr : r < d
      · rw [if_pos hr, Finset.sum_eq_single (d - 1 - r)]
        · rw [if_pos (by omega)]
        · intro m hm hne; have hmlt : m < d := mem_range.mp hm; rw [if_neg (by omega)]
        · intro hnot; exact False.elim (hnot (mem_range.mpr (by omega)))
      · rw [if_neg hr]; refine sum_eq_zero fun m hm => ?_
        have hmlt : m < d := mem_range.mp hm; rw [if_neg (by omega)]
    have hmul : B.charmatrix * S = Q • (1 : Matrix (Fin d) (Fin d) (Polynomial ℚ)) := by
      ext a b r
      have hlhs : ((B.charmatrix * S) a b).coeff r = (if 0 < r then (S a b).coeff (r - 1) else 0) -
            ∑ u : Fin d, B a u * (S u b).coeff r := by
        have hcm : B.charmatrix * S = (X : Polynomial ℚ) • S - B.map C * S := by
          have hBcm : B.charmatrix =
              (X : Polynomial ℚ) • (1 : Matrix (Fin d) (Fin d) (Polynomial ℚ)) - B.map C :=
            Matrix.ext fun i j => by
              by_cases hij : i = j
              · subst hij; rw [Matrix.sub_apply, Matrix.smul_apply (r := (X : Polynomial ℚ)),
                  one_apply_eq, smul_eq_mul, mul_one, Matrix.map_apply]
                exact charmatrix_apply_eq B i
              · rw [Matrix.sub_apply, Matrix.smul_apply (r := (X : Polynomial ℚ)),
                  one_apply_ne hij, smul_zero, zero_sub, Matrix.map_apply]
                exact charmatrix_apply_ne B i j hij
          rw [hBcm, sub_mul, Algebra.smul_mul_assoc, one_mul]
        rw [hcm, Matrix.sub_apply, coeff_sub]; congr 1
        · rw [Matrix.smul_apply, smul_eq_mul]; rcases r with _ | r'
          · simp
          · simp [coeff_X_mul]
        · simp only [Matrix.mul_apply, finsetSum_coeff, Matrix.map_apply, coeff_C_mul]
      have hrhs : ((Q • (1 : Matrix (Fin d) (Fin d) (Polynomial ℚ))) a b).coeff r =
          Q.coeff r * ((1 : Matrix (Fin d) (Fin d) ℚ) a b) := by
        by_cases hab : a = b
        · subst hab; simp
        · simp [one_apply_ne hab]
      rw [hlhs, hrhs]; by_cases hrd : r = d
      · have hdpos : 0 < d := by omega
        rw [hrd, if_pos hdpos, hScf (d - 1), if_pos (by omega),
          show d - 1 - (d - 1) = 0 by omega, hR0, hQd, one_mul]
        simp [hScf d]
      · by_cases hrgt : d < r
        · have hQr : Q.coeff r = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
          rw [if_pos (by omega), hScf (r - 1), if_neg (by omega), hQr, zero_mul]
          simp [hScf r, show ¬ r < d by omega]
        · have hrlt : r < d := by omega
          by_cases hr0 : r = 0
          · subst hr0
            simp only [lt_self_iff_false, ↓reduceIte, hScf 0, hrlt, Nat.sub_zero, zero_sub]
            have hstep := congrArg (fun M : Matrix (Fin d) (Fin d) ℚ => M a b) (hR_step (d - 1))
            rw [show d - 1 + 1 = d by omega, hRd, Nat.sub_self] at hstep
            simp only [Matrix.zero_apply, Matrix.add_apply, Matrix.mul_apply,
              Matrix.smul_apply, smul_eq_mul] at hstep
            linarith
          · have hrpos : 0 < r := by omega
            rw [if_pos hrpos, hScf (r - 1), if_pos (by omega)]
            simp only [hScf r, if_pos hrlt]; let m : ℕ := d - 1 - r
            have hm1 : d - 1 - (r - 1) = m + 1 := by omega
            have hdm : d - (m + 1) = r := by omega
            rw [hm1]; have hstep := congrArg (fun M : Matrix (Fin d) (Fin d) ℚ => M a b) (hR_step m)
            rw [hdm] at hstep
            simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at hstep
            change R (m + 1) a b - ∑ u : Fin d, B a u * R m u b = _; linarith
    have hadj : adjugate B.charmatrix = S := by
      have h1 : Q • S = Q • adjugate B.charmatrix := by
        calc Q • S = (Q • (1 : Matrix (Fin d) (Fin d) (Polynomial ℚ))) * S := by
              rw [Algebra.smul_mul_assoc, one_mul]
          _ = (adjugate B.charmatrix * B.charmatrix) * S := by rw [Matrix.adjugate_mul]; rfl
          _ = adjugate B.charmatrix * (B.charmatrix * S) := by rw [Matrix.mul_assoc]
          _ = adjugate B.charmatrix * (Q • 1) := by rw [hmul]
          _ = Q • adjugate B.charmatrix := by rw [Algebra.mul_smul_comm, mul_one]
      have hQne : Q ≠ 0 := hQ_monic.ne_zero; refine Matrix.ext fun a b => ?_
      have hab : Q * S a b = Q * (adjugate B.charmatrix) a b := by
        simpa only [Matrix.smul_apply, smul_eq_mul] using congrArg (fun M => M a b) h1
      exact (mul_left_cancel₀ hQne hab).symm
    have hjac := congrArg (fun P : Polynomial ℚ => P.coeff (d - 1 - k)) (jac_tr B)
    rw [hadj, coeff_derivative] at hjac
    have hrhs_tr : S.trace.coeff (d - 1 - k) = (R k).trace := by
      simp only [trace, Matrix.diag, finsetSum_coeff]; refine sum_congr rfl fun a _ => ?_
      rw [hScf (d - 1 - k), if_pos (by omega), show d - 1 - (d - 1 - k) = k by omega]
    rw [hrhs_tr, hR_trace k, show d - 1 - k + 1 = d - k by omega] at hjac
    have hcast : ((d - 1 - k : ℕ) : ℚ) + 1 = (d : ℚ) - (k : ℚ) := by
      have h1 : (d - 1 - k) + 1 + k = d := by omega
      have h2 : ((d - 1 - k : ℕ) : ℚ) + 1 + (k : ℚ) = (d : ℚ) := by exact_mod_cast h1
      linarith
    change Q.coeff (d - k) * (((d - 1 - k : ℕ) : ℚ) + 1) = _ at hjac; rw [hcast] at hjac; linarith

private theorem cpoly_int {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (hbound : ∀ p : ℕ, p.Prime →
      ∃ t : ℕ, ((d + 1 : ℤ) * (padicValNat p d.factorial : ℤ) < (2 ^ t : ℤ)) ∧
        ∀ j ∈ Finset.Icc 1 d, (A ^ (j * 2 ^ t)).trace ≠ 0 →
          -(2 ^ t : ℤ) ≤ (d + 1 : ℤ) * padicValRat p ((A ^ (j * 2 ^ t)).trace)) :
    ∀ k : ℕ, IntQ (A.charpoly.coeff k) := by
  intro k₀; refine int_of_pval fun p hp => ?_
  let _ : Fact p.Prime := ⟨hp⟩; by_contra hlt0
  have hneg : ∃ j : ℕ, padicValRat p (A.charpoly.coeff j) < 0 := ⟨k₀, by omega⟩
  rcases grff A p hneg with ⟨ks, hks1, hksd, hdoub⟩; rcases hbound p hp with ⟨t, ht_big, ht_tr⟩
  let B : Matrix (Fin d) (Fin d) ℚ := A ^ (2 ^ t); let m : ℤ := (d + 1 : ℤ)
  have hm_pos : 0 < m := by dsimp only [m]; omega
  have hQ_lb : ∀ k : ℕ, k ≤ d → B.charpoly.coeff (d - k) ≠ 0 →
      -((k : ℤ) * (2 ^ t : ℤ) + m * (padicValNat p k.factorial : ℤ)) ≤
        m * padicValRat p (B.charpoly.coeff (d - k)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hkd hne; by_cases hk0 : k = 0
      · subst hk0; have hBd : B.charpoly.coeff d = 1 := by
          have hnd : B.charpoly.natDegree = d := by simp [B.charpoly_natDegree_eq_dim]
          have hlc : B.charpoly.coeff B.charpoly.natDegree = 1 := B.charpoly_monic.leadingCoeff
          rwa [hnd] at hlc
        simp [hBd, padicValRat.one]
      · have hk1 : 1 ≤ k := by omega
        have hnewt := newton_id B hk1 hkd; have hlhN : -(k : ℚ) * B.charpoly.coeff (d - k) ≠ 0 :=
          mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hk0)) hne
        have hrhN : (∑ j ∈ Finset.Icc 1 k,
            B.charpoly.coeff (d - (k - j)) * (B ^ j).trace) ≠ 0 := hnewt ▸ hlhN
        let vkm1 : ℤ := (padicValNat p (k - 1).factorial : ℤ)
        have htmG : ∀ j ∈ Finset.Icc 1 k, B.charpoly.coeff (d - (k - j)) * (B ^ j).trace ≠ 0 →
            -((k : ℤ) * (2 ^ t : ℤ) + m * vkm1) ≤
              m * padicValRat p (B.charpoly.coeff (d - (k - j)) * (B ^ j).trace) := by
          intro j hj hnz; have hjI : 1 ≤ j ∧ j ≤ k := Finset.mem_Icc.mp hj
          have hq_ne : B.charpoly.coeff (d - (k - j)) ≠ 0 := left_ne_zero_of_mul hnz
          have htr_ne : (B ^ j).trace ≠ 0 := right_ne_zero_of_mul hnz
          have hBj : B ^ j = A ^ (j * 2 ^ t) := by rw [← pow_mul, mul_comm]
          have h1 := ih (k - j) (by omega) (by omega) hq_ne
          have h2 : -(2 ^ t : ℤ) ≤ m * padicValRat p ((B ^ j).trace) := by
            rw [hBj] at htr_ne ⊢
            exact ht_tr j (Finset.mem_Icc.mpr ⟨hjI.1, le_trans hjI.2 hkd⟩) htr_ne
          have hfac_le : (padicValNat p (k - j).factorial : ℤ) ≤ vkm1 := by
            have hdvd : p ^ padicValNat p (k - j).factorial ∣ (k - 1).factorial :=
              dvd_trans pow_padicValNat_dvd (Nat.factorial_dvd_factorial (by omega))
            have hle_n : padicValNat p (k - j).factorial ≤ padicValNat p (k - 1).factorial :=
              (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp hdvd
            exact Int.ofNat_le.mpr hle_n
          rw [padicValRat.mul hq_ne htr_ne, mul_add]
          have hkj_cast : ((k - j : ℕ) : ℤ) + 1 ≤ (k : ℤ) := by omega
          have h2t_pos : (0 : ℤ) ≤ (2 ^ t : ℤ) := by positivity
          have hmul1 : (((k - j : ℕ) : ℤ) + 1) * (2 ^ t : ℤ) ≤ (k : ℤ) * (2 ^ t : ℤ) :=
            mul_le_mul_of_nonneg_right hkj_cast h2t_pos
          have hmul2 : m * (padicValNat p (k - j).factorial : ℤ) ≤ m * vkm1 :=
            mul_le_mul_of_nonneg_left hfac_le (le_of_lt hm_pos)
          linarith
        rcases Finset.exists_ne_zero_of_sum_ne_zero hrhN with ⟨j₁, hj₁, hnz₁⟩
        let vals : Finset ℤ := ((Finset.Icc 1 k).filter (fun j =>
          B.charpoly.coeff (d - (k - j)) * (B ^ j).trace ≠ 0)).image
            (fun j => padicValRat p (B.charpoly.coeff (d - (k - j)) * (B ^ j).trace))
        have hj₁_mem : padicValRat p (B.charpoly.coeff (d - (k - j₁)) * (B ^ j₁).trace) ∈ vals :=
          mem_image_of_mem _ (mem_filter.mpr ⟨hj₁, hnz₁⟩)
        let bmin : ℤ := vals.min' ⟨_, hj₁_mem⟩
        have hbmS : bmin ≤ padicValRat p (-(k : ℚ) * B.charpoly.coeff (d - k)) := by
          rw [hnewt]; exact pvr_sum p (Finset.Icc 1 k) _ bmin
            (fun j hj hnz => Finset.min'_le vals _
              (mem_image_of_mem _ (mem_filter.mpr ⟨hj, hnz⟩))) hrhN
        have hmbmin : -((k : ℤ) * (2 ^ t : ℤ) + m * vkm1) ≤ m * bmin := by
          rcases mem_image.mp (Finset.min'_mem vals ⟨_, hj₁_mem⟩) with ⟨j₀, hj₀, hbm⟩
          change _ ≤ m * vals.min' ⟨_, hj₁_mem⟩; rw [← hbm]
          exact htmG j₀ (mem_filter.mp hj₀).1 (mem_filter.mp hj₀).2
        have hmlhs : -((k : ℤ) * (2 ^ t : ℤ) + m * vkm1) ≤
            m * padicValRat p (-(k : ℚ) * B.charpoly.coeff (d - k)) :=
          le_trans hmbmin (mul_le_mul_of_nonneg_left hbmS (le_of_lt hm_pos))
        have hvlhs : padicValRat p (-(k : ℚ) * B.charpoly.coeff (d - k)) =
            (padicValNat p k : ℤ) + padicValRat p (B.charpoly.coeff (d - k)) := by
          rw [padicValRat.mul (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hk0)) hne,
            padicValRat.neg, padicValRat.of_nat]
        have hfcE : (padicValNat p k : ℤ) + vkm1 = (padicValNat p k.factorial : ℤ) := by
          have hk_eq : k.factorial = k * (k - 1).factorial := by
            cases k with | zero => omega | succ k' => simp [Nat.factorial_succ]
          have hmlN : padicValNat p k.factorial =
              padicValNat p k + padicValNat p (k - 1).factorial := by
            rw [hk_eq]; exact padicValNat.mul hk0 (Nat.factorial_ne_zero _)
          dsimp only [vkm1]; omega
        rw [hvlhs, mul_add] at hmlhs; have hmul_fac : m * (padicValNat p k : ℤ) + m * vkm1 =
            m * (padicValNat p k.factorial : ℤ) := by rw [← mul_add, hfcE]
        linarith
  rcases hdoub t with ⟨hB_ne, hB_ge⟩; have hlb := hQ_lb ks hksd hB_ne
  have hub : m * padicValRat p (B.charpoly.coeff (d - ks)) ≤ -(m * (2 ^ t : ℤ)) := by
    have h1 : m * (2 ^ t : ℤ) ≤ m * (-padicValRat p (B.charpoly.coeff (d - ks))) :=
      mul_le_mul_of_nonneg_left hB_ge (le_of_lt hm_pos)
    linarith
  have hfac_d : (padicValNat p ks.factorial : ℤ) ≤ (padicValNat p d.factorial : ℤ) := by
    have hdvd : p ^ padicValNat p ks.factorial ∣ d.factorial :=
      dvd_trans pow_padicValNat_dvd (Nat.factorial_dvd_factorial hksd)
    exact_mod_cast (padicValNat_dvd_iff_le (Nat.factorial_ne_zero d)).mp hdvd
  have hks_le : (ks : ℤ) * (2 ^ t : ℤ) ≤ (d : ℤ) * (2 ^ t : ℤ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hksd) (by positivity)
  have hmfac : m * (padicValNat p ks.factorial : ℤ) ≤ m * (padicValNat p d.factorial : ℤ) :=
    mul_le_mul_of_nonneg_left hfac_d (le_of_lt hm_pos)
  have hcomb : m * (2 ^ t : ℤ) ≤ (d : ℤ) * (2 ^ t : ℤ) + m * (padicValNat p d.factorial : ℤ) := by
    linarith
  dsimp only [m] at hcomb; linarith

private theorem nilp_tr {d : ℕ} (B : Matrix (Fin d) (Fin d) ℚ)
    (htr : ∀ j ∈ Finset.Icc 1 d, (B ^ j).trace = 0) : B ^ d = 0 := by
  have hcoeff : ∀ k : ℕ, 1 ≤ k → k ≤ d → B.charpoly.coeff (d - k) = 0 := by
    intro k hk1 hkd; have hnewt := newton_id B hk1 hkd
    have hrhs : (∑ j ∈ Finset.Icc 1 k, B.charpoly.coeff (d - (k - j)) * (B ^ j).trace) = 0 :=
      sum_eq_zero fun j hj => by
        have hjI := Finset.mem_Icc.mp hj
        rw [htr j (Finset.mem_Icc.mpr ⟨hjI.1, le_trans hjI.2 hkd⟩), mul_zero]
    rw [hrhs] at hnewt
    have hkne : -(k : ℚ) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
    exact (mul_eq_zero.mp hnewt).resolve_left hkne
  have hpoly : B.charpoly = X ^ d := by
    ext r
    rw [coeff_X_pow]; have hnd : B.charpoly.natDegree = d := by simp [B.charpoly_natDegree_eq_dim]
    by_cases hrd : r = d
    · rw [if_pos hrd, hrd]
      have hlc : B.charpoly.coeff B.charpoly.natDegree = 1 := B.charpoly_monic.leadingCoeff
      rwa [hnd] at hlc
    · rw [if_neg hrd]; by_cases hlt : r < d
      · have h1 := hcoeff (d - r) (by omega) (by omega); rwa [show d - (d - r) = r by omega] at h1
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hch := Matrix.aeval_self_charpoly B; rwa [hpoly, map_pow, Polynomial.aeval_X] at hch

private def FLat (d : ℕ) (L : AddSubgroup (Fin d → ℚ)) : Prop :=
  (∃ S : Finset (Fin d → ℚ), AddSubgroup.closure (S : Set (Fin d → ℚ)) = L) ∧
  (∃ D : ℕ, 0 < D ∧ ∀ i : Fin d, (D : ℚ) • Pi.single i (1 : ℚ) ∈ L)

private theorem lat_den {d : ℕ} {L : AddSubgroup (Fin d → ℚ)} (hL : FLat d L) :
    ∃ M : ℕ, 0 < M ∧ ∀ v ∈ L, ∀ i : Fin d, IntQ ((M : ℚ) * v i) := by
  rcases hL.1 with ⟨S, hS⟩; let M : ℕ := ∏ v ∈ S, ∏ i : Fin d, (v i).den
  have hM_pos : 0 < M := prod_pos fun v _ => prod_pos fun i _ => (v i).den_pos
  refine ⟨M, hM_pos, fun v hv => ?_⟩
  rw [← hS] at hv
  refine AddSubgroup.closure_induction (p := fun v _ => ∀ i : Fin d, IntQ ((M : ℚ) * v i))
    (fun u hu i => ?_)
    (fun i => by simpa using int_zero)
    (fun a b _ _ ha hb i => by
      change IntQ ((M : ℚ) * (a i + b i)); rw [mul_add]; exact int_add (ha i) (hb i))
    (fun a _ ha i => by
      change IntQ ((M : ℚ) * (-a i)); rw [mul_neg]; exact int_neg (ha i)) hv
  have hdvd : (u i).den ∣ M := dvd_trans (dvd_prod_of_mem (fun j : Fin d => (u j).den) (mem_univ i))
    (dvd_prod_of_mem (fun w : Fin d → ℚ => ∏ j : Fin d, (w j).den) hu)
  rcases hdvd with ⟨q, hq⟩; rw [hq, Nat.cast_mul, mul_comm ((u i).den : ℚ) (q : ℚ), mul_assoc]
  exact i_ml ⟨(q : ℤ), by simp⟩ (int_den (u i))

private theorem lat_int {d : ℕ} {L : AddSubgroup (Fin d → ℚ)} {D : ℕ}
    (hD : ∀ i : Fin d, (D : ℚ) • Pi.single i (1 : ℚ) ∈ L) (v : Fin d → ℚ)
    (hv : ∀ i : Fin d, IntQ (v i)) : (D : ℚ) • v ∈ L := by
  have heq : (D : ℚ) • v = ∑ i : Fin d, (Classical.choose (hv i)) •
      ((D : ℚ) • (Pi.single i (1 : ℚ) : Fin d → ℚ)) := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, zsmul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp [mul_comm, Classical.choose_spec (hv j)]
    · intro i _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
    · intro hnot; exact False.elim (hnot (mem_univ j))
  rw [heq]; exact L.sum_mem fun i _ => L.zsmul_mem (hD i) _

private theorem bass_irr {G : Type*} [Group G] {d : ℕ} (hd0 : d ≠ 0)
    (ρ : G →* (Matrix (Fin d) (Fin d) ℚ)ˣ)
    (hint : ∀ g : G, ∀ k : ℕ, IntQ ((ρ g : Matrix (Fin d) (Fin d) ℚ).charpoly.coeff k))
    (hirred : ¬ ∃ U : Submodule ℚ (Fin d → ℚ), ⊥ < U ∧ U < ⊤ ∧
      ∀ g : G, ∀ u ∈ U, (ρ g : Matrix (Fin d) (Fin d) ℚ).mulVec u ∈ U) :
    ∃ L : AddSubgroup (Fin d → ℚ), FLat d L ∧
      ∀ g : G, ∀ v ∈ L, (ρ g : Matrix (Fin d) (Fin d) ℚ).mulVec v ∈ L := by
  have _ : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd0⟩⟩
  have htr_int : ∀ g : G, IntQ (ρ g : Matrix (Fin d) (Fin d) ℚ).trace := by
    intro g; have h1 := Matrix.trace_eq_neg_charpoly_coeff (ρ g : Matrix (Fin d) (Fin d) ℚ)
    rw [Fintype.card_fin] at h1; rw [h1]; exact int_neg (hint g (d - 1))
  let A : Submodule ℚ (Matrix (Fin d) (Fin d) ℚ) :=
    Submodule.span ℚ (Set.range fun g : G => (ρ g : Matrix (Fin d) (Fin d) ℚ))
  have hA1 : (1 : Matrix (Fin d) (Fin d) ℚ) ∈ A := Submodule.subset_span ⟨1, by simp⟩
  have hAm : ∀ x ∈ A, ∀ y ∈ A, x * y ∈ A := by
    intro x hx y hy; refine Submodule.span_induction (p := fun x _ => x * y ∈ A)
      (fun m hm => ?_) (by simp [A.zero_mem])
      (fun x₁ x₂ _ _ h₁ h₂ => by rw [add_mul]; exact A.add_mem h₁ h₂)
      (fun c x₁ _ h₁ => by rw [smul_mul_assoc]; exact A.smul_mem c h₁) hx
    rcases hm with ⟨g₁, rfl⟩
    exact Submodule.span_induction (p := fun y _ => (ρ g₁ : Matrix _ _ ℚ) * y ∈ A)
      (fun m₂ hm₂ => by rcases hm₂ with ⟨g₂, rfl⟩; exact Submodule.subset_span ⟨g₁ * g₂, by simp⟩)
      (by simp [A.zero_mem])
      (fun y₁ y₂ _ _ h₁ h₂ => by rw [mul_add]; exact A.add_mem h₁ h₂)
      (fun c y₁ _ h₁ => by rw [mul_smul_comm]; exact A.smul_mem c h₁) hy
  let J : Submodule ℚ (Matrix (Fin d) (Fin d) ℚ) :=
    { carrier := {x | x ∈ A ∧ ∀ y ∈ A, (x * y).trace = 0}
      zero_mem' := ⟨A.zero_mem, fun _ _ => by simp⟩
      add_mem' := fun {x y} ⟨hx, hxt⟩ ⟨hy, hyt⟩ => ⟨A.add_mem hx hy, fun z hz => by
          rw [add_mul, Matrix.trace_add, hxt z hz, hyt z hz, add_zero]⟩
      smul_mem' := fun c x ⟨hx, hxt⟩ => ⟨A.smul_mem c hx, fun z hz => by
          rw [smul_mul_assoc, Matrix.trace_smul, hxt z hz, smul_zero]⟩ }
  have hJl : ∀ c ∈ A, ∀ x ∈ J, c * x ∈ J := fun c hc x ⟨hx, hxt⟩ =>
    ⟨hAm c hc x hx, fun y hy => by
      rw [mul_assoc, Matrix.trace_mul_comm c (x * y), mul_assoc]
      exact hxt (y * c) (hAm y hy c hc)⟩
  have hAp : ∀ x ∈ A, ∀ n : ℕ, x ^ n ∈ A := by
    intro x hx n
    induction n with
    | zero => simpa using hA1
    | succ n ihn => rw [pow_succ]; exact hAm _ ihn x hx
  have hJn : ∀ x ∈ J, x ^ d = 0 := fun x ⟨hx, hxt⟩ => nilp_tr x fun j hj => by
      have _ : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      rw [show j = 1 + (j - 1) by omega, pow_add, pow_one]
      exact hxt (x ^ (j - 1)) (hAp x hx (j - 1))
  have hJz : ∀ a ∈ J, a = 0 := by
    intro a ha; by_contra hne; have hexv : ∃ v : Fin d → ℚ, a.mulVec v ≠ 0 := by
      by_contra hall; apply hne; apply Matrix.ext_of_mulVec_single; intro i
      rw [Matrix.zero_mulVec]; by_contra hvi; exact hall ⟨Pi.single i 1, hvi⟩
    rcases hexv with ⟨v, hv⟩
    let W : Submodule ℚ (Fin d → ℚ) :=
      { carrier := {w | ∃ x ∈ J, x.mulVec v = w},
        zero_mem' := ⟨0, J.zero_mem, Matrix.zero_mulVec v⟩,
        add_mem' := fun {w₁ w₂} ⟨x₁, hx₁, h₁⟩ ⟨x₂, hx₂, h₂⟩ =>
          ⟨x₁ + x₂, J.add_mem hx₁ hx₂, by rw [add_mulVec, h₁, h₂]⟩,
        smul_mem' := fun c _ ⟨x₁, hx₁, h₁⟩ => ⟨c • x₁, J.smul_mem c hx₁, by rw [smul_mulVec, h₁]⟩ }
    have hW_bot : ⊥ < W := bot_lt_iff_ne_bot.mpr fun hbot =>
      hv ((Submodule.mem_bot ℚ).mp (hbot ▸ (⟨a, ha, rfl⟩ : a.mulVec v ∈ W)))
    have hW_inv : ∀ g : G, ∀ w ∈ W, (ρ g : Matrix (Fin d) (Fin d) ℚ).mulVec w ∈ W := by
      rintro g _ ⟨x, hx, rfl⟩
      exact ⟨(ρ g : Matrix (Fin d) (Fin d) ℚ) * x, hJl _ (Submodule.subset_span ⟨g, rfl⟩) x hx,
        (mulVec_mulVec v _ x).symm⟩
    have hW_top : W = ⊤ := by
      by_contra hnt; exact hirred ⟨W, hW_bot, lt_top_iff_ne_top.mpr hnt, hW_inv⟩
    rcases (hW_top.symm ▸ Submodule.mem_top : v ∈ W) with ⟨x, hx, hxv⟩
    have hpow_v : ∀ n : ℕ, (x ^ n).mulVec v = v := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn => rw [pow_succ', ← mulVec_mulVec, ihn, hxv]
    have hv0 : v = 0 := by
      have h1 := hpow_v d; rw [hJn x hx, Matrix.zero_mulVec] at h1; exact h1.symm
    exact hv (by rw [hv0, Matrix.mulVec_zero])
  have hA_fg : A.FG := IsNoetherian.noetherian A; rcases hA_fg with ⟨SA, hSA⟩
  let ρM : G → Matrix (Fin d) (Fin d) ℚ := fun g => (ρ g : Matrix (Fin d) (Fin d) ℚ)
  have hmem : ∀ s ∈ SA, ∃ Fg : Finset G,
      s ∈ Submodule.span ℚ ((Fg.image ρM : Finset _) : Set (Matrix (Fin d) (Fin d) ℚ)) := by
    intro s hs; have hsA : s ∈ A := hSA ▸ Submodule.subset_span hs
    refine Submodule.span_induction (p := fun s _ => ∃ Fg : Finset G,
        s ∈ Submodule.span ℚ ((Fg.image ρM : Finset _) : Set (Matrix (Fin d) (Fin d) ℚ)))
      (fun m hm => by rcases hm with ⟨g, rfl⟩; exact ⟨{g}, Submodule.subset_span (by simp [ρM])⟩)
      ⟨∅, Submodule.zero_mem _⟩
      (fun _ _ _ _ ⟨F₁, h₁⟩ ⟨F₂, h₂⟩ => ⟨F₁ ∪ F₂, Submodule.add_mem _
        (Submodule.span_mono (Finset.coe_subset.mpr
          (Finset.image_subset_image subset_union_left)) h₁)
        (Submodule.span_mono (Finset.coe_subset.mpr
          (Finset.image_subset_image subset_union_right)) h₂)⟩)
      (fun c _ _ ⟨F₁, h₁⟩ => ⟨F₁, Submodule.smul_mem _ c h₁⟩) hsA
  choose fFg hfFg using hmem
  let Fg : Finset G := SA.attach.biUnion (fun s => fFg s.1 s.2)
  have hFgS : A ≤ Submodule.span ℚ
      ((Fg.image ρM : Finset _) : Set (Matrix (Fin d) (Fin d) ℚ)) := by
    rw [← hSA, Submodule.span_le]; intro s hs
    refine Submodule.span_mono (Finset.coe_subset.mpr (Finset.image_subset_image ?_)) (hfFg s hs)
    intro g hg; exact mem_biUnion.mpr ⟨⟨s, hs⟩, mem_attach _ _, hg⟩
  let R : AddSubgroup (Matrix (Fin d) (Fin d) ℚ) := AddSubgroup.closure (Set.range ρM)
  have hR_sub_A : ∀ x ∈ R, x ∈ A := fun x hx =>
    AddSubgroup.closure_induction (p :=
      fun x _ => x ∈ A) (fun _ hy => Submodule.subset_span hy) A.zero_mem
      (fun _ _ _ _ => A.add_mem) (fun _ _ => A.neg_mem) hx
  have hR_tr : ∀ x ∈ R, ∀ h : G, IntQ ((x * ρM h).trace) := fun x hx h =>
    AddSubgroup.closure_induction (p := fun x _ => IntQ ((x * ρM h).trace)) (fun m hm => by
        rcases hm with ⟨g, rfl⟩
        have hmul : ρM g * ρM h = ρM (g * h) := by dsimp only [ρM]; rw [← Units.val_mul, ← map_mul]
        rw [hmul]; exact htr_int (g * h))
      (by simpa using int_zero)
      (fun _ _ _ _ h₁ h₂ => by rw [add_mul, Matrix.trace_add]; exact int_add h₁ h₂)
      (fun _ _ h₁ => by rw [neg_mul, Matrix.trace_neg]; exact int_neg h₁) hx
  let φ : R →ₗ[ℤ] (Fg → ℤ) :=
    { toFun := fun x g => Classical.choose (hR_tr x.1 x.2 g.1),
      map_add' := fun x₁ x₂ => funext fun g => Int.cast_injective (α := ℚ) (by
        have h1 := Classical.choose_spec (hR_tr (x₁ + x₂).1 (x₁ + x₂).2 g.1)
        have h2 := Classical.choose_spec (hR_tr x₁.1 x₁.2 g.1)
        have h3 := Classical.choose_spec (hR_tr x₂.1 x₂.2 g.1)
        change ((Classical.choose (hR_tr (x₁ + x₂).1 (x₁ + x₂).2 g.1) : ℤ) : ℚ) =
          ((Classical.choose (hR_tr x₁.1 x₁.2 g.1) + Classical.choose (hR_tr x₂.1 x₂.2 g.1) : ℤ) :
            ℚ)
        push_cast; rw [h1, h2, h3]; change ((x₁.1 + x₂.1) * ρM g.1).trace = _
        rw [add_mul, Matrix.trace_add])
      map_smul' := fun n x => funext fun g => Int.cast_injective (α := ℚ) (by
        have h1 := Classical.choose_spec (hR_tr (n • x).1 (n • x).2 g.1)
        have h2 := Classical.choose_spec (hR_tr x.1 x.2 g.1)
        change ((Classical.choose (hR_tr (n • x).1 (n • x).2 g.1) : ℤ) : ℚ) =
          ((n * Classical.choose (hR_tr x.1 x.2 g.1) : ℤ) : ℚ)
        push_cast; rw [h1, h2]
        have hns : (n • x.1 : Matrix (Fin d) (Fin d) ℚ) = (n : ℚ) • x.1 := by
          ext i j; simp [zsmul_eq_mul]
        change ((n • x.1) * ρM g.1).trace = _
        rw [hns, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]) }
  have hφ_inj : Injective φ := by
    intro x₁ x₂ heq; let x : R := x₁ - x₂
    have hsub : φ x = 0 := by change φ (x₁ - x₂) = 0; rw [map_sub, heq, sub_self]
    have hxJ : x.1 ∈ J := by
      refine ⟨hR_sub_A x.1 x.2, fun y hy => ?_⟩
      refine Submodule.span_induction (p :=
        fun y _ => (x.1 * y).trace = 0) (fun z hz => ?_) (by simp)
        (fun _ _ _ _ h₁ h₂ => by rw [mul_add, Matrix.trace_add, h₁, h₂, add_zero])
        (fun c _ _ h₁ => by rw [mul_smul_comm, Matrix.trace_smul, h₁, smul_zero]) (hFgS hy)
      rcases mem_image.mp (mem_coe.mp hz) with ⟨g, hg, rfl⟩
      have h0 : Classical.choose (hR_tr x.1 x.2 g) = 0 := congrFun hsub ⟨g, hg⟩
      have hsp := Classical.choose_spec (hR_tr x.1 x.2 g); rw [← hsp, h0, Int.cast_zero]
    exact sub_eq_zero.mp (show x = 0 from Subtype.ext (hJz x.1 hxJ))
  let _ : Finite Fg := Fg.finite_toSet.to_subtype
  rcases (IsNoetherian.noetherian (LinearMap.range φ) : (LinearMap.range φ).FG) with ⟨Sφ, hSφ⟩
  have hpre : ∀ u ∈ Sφ, ∃ r : R, φ r = u := fun u hu =>
    LinearMap.mem_range.mp (hSφ ▸ Submodule.subset_span hu)
  choose fr hfr using hpre
  let SR : Finset (Matrix (Fin d) (Fin d) ℚ) := Sφ.attach.image (fun u => (fr u.1 u.2).1)
  let C : AddSubgroup (Matrix (Fin d) (Fin d) ℚ) :=
    AddSubgroup.closure (SR : Set (Matrix (Fin d) (Fin d) ℚ))
  have hSR_eq : C = R := by
    apply le_antisymm
    · rw [AddSubgroup.closure_le]; intro m hm; rcases mem_image.mp hm with ⟨u, _, rfl⟩
      exact (fr u.1 u.2).2
    · intro m hm; have hφm : φ ⟨m, hm⟩ ∈ Submodule.span ℤ (Sφ : Set (Fg → ℤ)) :=
        hSφ.symm ▸ LinearMap.mem_range_self φ ⟨m, hm⟩
      have hback : ∀ w ∈ Submodule.span ℤ (Sφ : Set (Fg → ℤ)), ∃ r : R,
        r.1 ∈ C ∧ φ r = w := fun w hw =>
        Submodule.span_induction (p := fun w _ => ∃ r : R, r.1 ∈ C ∧ φ r = w)
          (fun u hu => ⟨fr u hu, AddSubgroup.subset_closure
            (mem_image.mpr ⟨⟨u, hu⟩, mem_attach _ _, rfl⟩), hfr u hu⟩)
          ⟨0, C.zero_mem, map_zero φ⟩
          (fun _ _ _ _ ⟨r₁, hc₁, he₁⟩ ⟨r₂, hc₂, he₂⟩ =>
            ⟨r₁ + r₂, C.add_mem hc₁ hc₂, by rw [map_add, he₁, he₂]⟩)
          (fun n _ _ ⟨r₁, hc₁, he₁⟩ => ⟨n • r₁, C.zsmul_mem hc₁ n, by rw [map_smul, he₁]⟩) hw
      rcases hback (φ ⟨m, hm⟩) hφm with ⟨r, hrc, hre⟩
      have hrm : r.1 = m := congrArg Subtype.val (hφ_inj hre); exact hrm ▸ hrc
  let SL : Finset (Fin d → ℚ) :=
    SR.biUnion (fun m => univ.image (fun i : Fin d => m.mulVec (Pi.single i 1)))
  let L : AddSubgroup (Fin d → ℚ) := AddSubgroup.closure (SL : Set (Fin d → ℚ))
  have hR_mem_L : ∀ m ∈ R, ∀ i : Fin d, m.mulVec (Pi.single i 1) ∈ L := fun m hm i => by
    rw [← hSR_eq] at hm
    exact AddSubgroup.closure_induction (p := fun m _ => m.mulVec (Pi.single i 1) ∈ L)
      (fun m hm => AddSubgroup.subset_closure (mem_biUnion.mpr
        ⟨m, hm, mem_image_of_mem _ (mem_univ i)⟩))
      (by rw [Matrix.zero_mulVec]; exact L.zero_mem)
      (fun _ _ _ _ h₁ h₂ => by rw [add_mulVec]; exact L.add_mem h₁ h₂)
      (fun _ _ h₁ => by rw [Matrix.neg_mulVec]; exact L.neg_mem h₁) hm
  have hR_left : ∀ g : G, ∀ m ∈ R, ρM g * m ∈ R := fun g m hm =>
    AddSubgroup.closure_induction (p := fun m _ => ρM g * m ∈ R)
      (fun m' hm' => by
        rcases hm' with ⟨h, rfl⟩; exact AddSubgroup.subset_closure ⟨g * h, by simp [ρM]⟩)
      (by rw [mul_zero]; exact R.zero_mem)
      (fun _ _ _ _ h₁ h₂ => by rw [mul_add]; exact R.add_mem h₁ h₂)
      (fun _ _ h₁ => by rw [mul_neg]; exact R.neg_mem h₁) hm
  have hL_one : ∀ i : Fin d, (1 : ℚ) • Pi.single i (1 : ℚ) ∈ L := fun i => by
    rw [one_smul, ← Matrix.one_mulVec (Pi.single i (1 : ℚ))]
    exact hR_mem_L 1 (AddSubgroup.subset_closure ⟨1, by simp [ρM]⟩) i
  have hL_inv : ∀ g : G, ∀ v ∈ L, (ρ g : Matrix (Fin d) (Fin d) ℚ).mulVec v ∈ L := fun g v hv =>
    AddSubgroup.closure_induction (p := fun v _ => (ρ g : Matrix (Fin d) (Fin d) ℚ).mulVec v ∈ L)
      (fun u hu => by
        rcases mem_biUnion.mp hu with ⟨m, hmSR, hmi⟩; rcases mem_image.mp hmi with ⟨i, _, rfl⟩
        rw [mulVec_mulVec]
        exact hR_mem_L _ (hR_left g m (hSR_eq ▸ AddSubgroup.subset_closure hmSR)) i)
      (by rw [Matrix.mulVec_zero]; exact L.zero_mem)
      (fun _ _ _ _ h₁ h₂ => by rw [mulVec_add]; exact L.add_mem h₁ h₂)
      (fun _ _ h₁ => by rw [Matrix.mulVec_neg]; exact L.neg_mem h₁) hv
  exact ⟨L, ⟨⟨SL, rfl⟩, ⟨1, Nat.one_pos, hL_one⟩⟩, hL_inv⟩

private theorem bs_lat {G : Type*} [Group G] (T : Finset G)
    (hTgen : ∀ g : G, ∃ w : List G, (∀ t ∈ w, t ∈ T) ∧ w.prod = g) (d : ℕ)
    (ρ : G →* (Matrix (Fin d) (Fin d) ℚ)ˣ)
    (hint : ∀ g : G, ∀ k : ℕ, IntQ ((ρ g : Matrix (Fin d) (Fin d) ℚ).charpoly.coeff k)) :
    ∃ L : AddSubgroup (Fin d → ℚ), FLat d L ∧
      ∀ g : G, ∀ v ∈ L, (ρ g : Matrix (Fin d) (Fin d) ℚ).mulVec v ∈ L := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd0 : d = 0
    · subst hd0; refine ⟨⊤, ⟨⟨∅, ?_⟩, ⟨1, Nat.one_pos, fun i => Fin.elim0 i⟩⟩, fun _ _ _ => trivial⟩
      ext v
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      have hv0 : v = 0 := funext fun i => Fin.elim0 i; rw [hv0]; exact AddSubgroup.zero_mem _
    · by_cases hred : ∃ U : Submodule ℚ (Fin d → ℚ), ⊥ < U ∧ U < ⊤ ∧
          ∀ g : G, ∀ u ∈ U, (ρ g : Matrix (Fin d) (Fin d) ℚ).mulVec u ∈ U
      · rcases hred with ⟨U, hUbot, hUtop, hUinv⟩; let d₁ : ℕ := Module.finrank ℚ U
        let d₂ : ℕ := Module.finrank ℚ ((Fin d → ℚ) ⧸ U)
        let b₁ : Module.Basis (Fin d₁) ℚ U := Module.finBasis ℚ U
        let b₂ : Module.Basis (Fin d₂) ℚ ((Fin d → ℚ) ⧸ U) := Module.finBasis ℚ ((Fin d → ℚ) ⧸ U)
        let w₂ : Fin d₂ → (Fin d → ℚ) := fun j => out (b₂ j)
        have hw₂_mk : ∀ j : Fin d₂, Submodule.Quotient.mk (w₂ j) = b₂ j := fun j => out_eq (b₂ j)
        let bv : Fin d₁ ⊕ Fin d₂ → (Fin d → ℚ) := Sum.elim (fun i => (b₁ i).1) w₂
        have hli : LinearIndependent ℚ bv := by
          rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fintype.sum_sum_type] at hc
          change ∑ i : Fin d₁, c (Sum.inl i) • (b₁ i).1 +
            ∑ j : Fin d₂, c (Sum.inr j) • w₂ j = 0 at hc
          have hq : Submodule.Quotient.mk (p := U) (∑ i : Fin d₁, c (Sum.inl i) • (b₁ i).1 +
                ∑ j : Fin d₂, c (Sum.inr j) • w₂ j) = 0 := by rw [hc]; rfl
          have hq₁ : Submodule.Quotient.mk (p := U) (∑ i : Fin d₁, c (Sum.inl i) • (b₁ i).1) = 0 :=
            (Submodule.Quotient.mk_eq_zero U).mpr (U.sum_mem fun i _ => U.smul_mem _ (b₁ i).2)
          rw [Submodule.Quotient.mk_add, hq₁, zero_add] at hq
          have hq₂ : ∑ j : Fin d₂, c (Sum.inr j) • b₂ j = 0 := by
            have hmk : Submodule.Quotient.mk (p := U) (∑ j : Fin d₂, c (Sum.inr j) • w₂ j) =
                ∑ j : Fin d₂, c (Sum.inr j) • b₂ j := by
              rw [← Submodule.mkQ_apply, map_sum]
              exact sum_congr rfl fun j _ => by rw [map_smul]; exact congrArg _ (hw₂_mk j)
            rwa [hmk] at hq
          have hc₂ : ∀ j : Fin d₂, c (Sum.inr j) = 0 :=
            Fintype.linearIndependent_iff.mp b₂.linearIndependent (fun j => c (Sum.inr j)) hq₂
          have hsum₂ : (∑ j : Fin d₂, c (Sum.inr j) • w₂ j) = 0 :=
            sum_eq_zero fun j _ => by rw [hc₂ j, zero_smul]
          rw [hsum₂, add_zero] at hc
          have hcU : (∑ i : Fin d₁, c (Sum.inl i) • b₁ i) = 0 := Subtype.ext (by simpa using hc)
          have hc₁ : ∀ i : Fin d₁, c (Sum.inl i) = 0 :=
            Fintype.linearIndependent_iff.mp b₁.linearIndependent (fun i => c (Sum.inl i)) hcU
          rintro (i | j)
          · exact hc₁ i
          · exact hc₂ j
        have hspan : ⊤ ≤ Submodule.span ℚ (Set.range bv) := by
          intro v _; let qv : (Fin d → ℚ) ⧸ U := Submodule.Quotient.mk v
          let c₂ : Fin d₂ → ℚ := b₂.repr qv; have hu_mem : v - ∑ j : Fin d₂, c₂ j • w₂ j ∈ U := by
            rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_sum]
            have hsum_eq : (∑ j : Fin d₂, (Submodule.mkQ U) (c₂ j • w₂ j)) = qv := by
              calc ∑ j : Fin d₂, (Submodule.mkQ U) (c₂ j • w₂ j)
                  = ∑ j : Fin d₂, c₂ j • b₂ j :=
                    sum_congr rfl fun j _ => by rw [map_smul]; exact congrArg _ (hw₂_mk j)
                _ = qv := b₂.sum_repr qv
            rw [hsum_eq]; exact sub_self qv
          let c₁ : Fin d₁ → ℚ := b₁.repr ⟨v - ∑ j : Fin d₂, c₂ j • w₂ j, hu_mem⟩
          have hv_eq : v = ∑ i : Fin d₁, c₁ i • bv (Sum.inl i) +
              ∑ j : Fin d₂, c₂ j • bv (Sum.inr j) := by
            have h1 : (∑ i : Fin d₁, c₁ i • (b₁ i).1) = v - ∑ j : Fin d₂, c₂ j • w₂ j := by
              have hsr := congrArg Subtype.val (b₁.sum_repr ⟨v - ∑ j : Fin d₂, c₂ j • w₂ j, hu_mem⟩)
              rwa [AddSubmonoidClass.coe_finsetSum] at hsr
            change v = ∑ i : Fin d₁, c₁ i • (b₁ i).1 + ∑ j : Fin d₂, c₂ j • w₂ j
            rw [h1, sub_add_cancel]
          rw [hv_eq]; exact Submodule.add_mem _ (Submodule.sum_mem _ fun i _ =>
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩))
            (Submodule.sum_mem _ fun j _ =>
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩))
        let b : Module.Basis (Fin d₁ ⊕ Fin d₂) ℚ (Fin d → ℚ) := Module.Basis.mk hli hspan
        have hb_apply : ∀ k, b k = bv k := fun k => Module.Basis.mk_apply hli hspan k
        have htot : d₁ + d₂ = d := by
          have hfr := Module.finrank_eq_card_basis b
          simp only [Module.finrank_fin_fun, Fintype.card_sum, Fintype.card_fin] at hfr
          exact hfr.symm
        have hd₁_pos : 0 < d₁ := by
          rcases Submodule.nonzero_mem_of_bot_lt hUbot with ⟨u, hu0⟩
          exact Module.finrank_pos_iff.mpr ⟨⟨0, u, hu0.symm⟩⟩
        have hd₂_pos : 0 < d₂ := by
          by_contra h0; have hspan₁ : ⊤ ≤ U := by
            intro v _; have hv : v = ∑ k : Fin d₁ ⊕ Fin d₂, b.repr v k • b k := (b.sum_repr v).symm
            rw [hv, Fintype.sum_sum_type]
            have hz : (∑ j : Fin d₂, b.repr v (Sum.inr j) • b (Sum.inr j)) = 0 :=
              sum_eq_zero fun j _ => Fin.elim0 (Fin.cast (show d₂ = 0 by omega) j)
            rw [hz, add_zero]
            exact U.sum_mem fun i _ => U.smul_mem _ (by rw [hb_apply]; exact (b₁ i).2)
          exact ne_of_lt hUtop (top_unique hspan₁)
        let matB : G → Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℚ := fun g =>
          Matrix.of fun k l => b.repr ((ρ g : Matrix (Fin d) (Fin d) ℚ).mulVec (b l)) k
        have hmBv : ∀ (g : G) (x : Fin d₁ ⊕ Fin d₂ → ℚ),
            b.repr ((ρ g : Matrix (Fin d) (Fin d) ℚ).mulVec (b.equivFun.symm x)) =
              (matB g).mulVec x := by
          intro g x; ext k
          have hx : b.equivFun.symm x = ∑ l : Fin d₁ ⊕ Fin d₂, x l • b l := b.equivFun_symm_apply x
          rw [hx, Matrix.mulVec_sum]
          simp only [mulVec_smul, map_sum, map_smul, Finsupp.coe_finsetSum,
            Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            mulVec, dotProduct, matB, Matrix.of_apply, mul_comm]
        have hmB1 : matB 1 = 1 := by
          ext k l
          simp [matB, map_one, Matrix.one_mulVec, b.repr_self, Matrix.one_apply,
            Finsupp.single_apply, eq_comm]
        have hmBm : ∀ g₁ g₂ : G, matB (g₁ * g₂) = matB g₁ * matB g₂ := by
          intro g₁ g₂; apply Matrix.ext_of_mulVec_single
          intro l; have h1 := hmBv (g₁ * g₂) (Pi.single l 1)
          rw [map_mul, Units.val_mul, ← mulVec_mulVec] at h1
          have h2 : (ρ g₂ : Matrix (Fin d) (Fin d) ℚ).mulVec (b.equivFun.symm (Pi.single l 1)) =
              b.equivFun.symm ((matB g₂).mulVec (Pi.single l 1)) := by
            apply b.equivFun.injective
            rw [b.equivFun.apply_symm_apply]; ext k
            exact congrFun (hmBv g₂ (Pi.single l 1)) k
          rw [h2, hmBv, mulVec_mulVec] at h1; exact h1.symm
        have hmatB_z21 : ∀ (g : G) (j : Fin d₂) (i : Fin d₁),
            matB g (Sum.inr j) (Sum.inl i) = 0 := by
          intro g j i; have hu : (ρ g : Matrix (Fin d) (Fin d) ℚ).mulVec (b (Sum.inl i)) ∈ U := by
            rw [hb_apply]; exact hUinv g (b₁ i).1 (b₁ i).2
          let c := b₁.repr ⟨_, hu⟩
          have hexp : (⟨(ρ g : Matrix (Fin d) (Fin d) ℚ).mulVec (b (Sum.inl i)), hu⟩ : U) =
              ∑ i' : Fin d₁, c i' • b₁ i' := (b₁.sum_repr _).symm
          have hexp' : (ρ g : Matrix (Fin d) (Fin d) ℚ).mulVec (b (Sum.inl i)) =
              ∑ i' : Fin d₁, c i' • b (Sum.inl i') := by
            have h1 := congrArg Subtype.val hexp; simpa [hb_apply, bv] using h1
          simp only [matB, Matrix.of_apply, hexp', map_sum, map_smul, b.repr_self,
            Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
            Finsupp.single_apply, reduceCtorEq, ↓reduceIte, smul_zero, sum_const_zero]
        let A₁₁ : G → Matrix (Fin d₁) (Fin d₁) ℚ := fun g i₁ i₂ => matB g (Sum.inl i₁) (Sum.inl i₂)
        let A₁₂ : G → Matrix (Fin d₁) (Fin d₂) ℚ := fun g i₁ j₂ => matB g (Sum.inl i₁) (Sum.inr j₂)
        let A₂₂ : G → Matrix (Fin d₂) (Fin d₂) ℚ := fun g j₁ j₂ => matB g (Sum.inr j₁) (Sum.inr j₂)
        have hfb : ∀ g : G, matB g = fromBlocks (A₁₁ g) (A₁₂ g) 0 (A₂₂ g) := by
          intro g; ext (i | j) (i' | j')
          · rfl
          · rfl
          · exact hmatB_z21 g j i'
          · rfl
        have hA1m : ∀ g₁ g₂, A₁₁ (g₁ * g₂) = A₁₁ g₁ * A₁₁ g₂ := fun g₁ g₂ => by
          have h := hmBm g₁ g₂; rw [hfb, hfb, hfb, Matrix.fromBlocks_multiply] at h
          simpa using (Matrix.fromBlocks_inj.mp h).1
        have hA2m : ∀ g₁ g₂, A₂₂ (g₁ * g₂) = A₂₂ g₁ * A₂₂ g₂ := fun g₁ g₂ => by
          have h := hmBm g₁ g₂; rw [hfb, hfb, hfb, Matrix.fromBlocks_multiply] at h
          simpa using (Matrix.fromBlocks_inj.mp h).2.2.2
        have hA1o : A₁₁ 1 = 1 := by
          have h := hmB1; rw [hfb, ← Matrix.fromBlocks_one] at h
          exact (Matrix.fromBlocks_inj.mp h).1
        have hA2o : A₂₂ 1 = 1 := by
          have h := hmB1; rw [hfb, ← Matrix.fromBlocks_one] at h
          exact (Matrix.fromBlocks_inj.mp h).2.2.2
        let ρ₁ : G →* (Matrix (Fin d₁) (Fin d₁) ℚ)ˣ :=
          { toFun := fun g => ⟨A₁₁ g, A₁₁ g⁻¹,
              by rw [← hA1m, mul_inv_cancel, hA1o],
              by rw [← hA1m, inv_mul_cancel, hA1o]⟩,
            map_one' := Units.ext hA1o, map_mul' := fun g₁ g₂ => Units.ext (hA1m g₁ g₂) }
        let ρ₂ : G →* (Matrix (Fin d₂) (Fin d₂) ℚ)ˣ :=
          { toFun := fun g => ⟨A₂₂ g, A₂₂ g⁻¹,
              by rw [← hA2m, mul_inv_cancel, hA2o],
              by rw [← hA2m, inv_mul_cancel, hA2o]⟩,
            map_one' := Units.ext hA2o, map_mul' := fun g₁ g₂ => Units.ext (hA2m g₁ g₂) }
        have hmatB_cp : ∀ g : G, (matB g).charpoly = (ρ g : Matrix (Fin d) (Fin d) ℚ).charpoly := by
          intro g; let P : Matrix (Fin d) (Fin d₁ ⊕ Fin d₂) ℚ := fun r k => b k r
          let Q : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d) ℚ := fun k r => b.repr (Pi.single r 1) k
          have hQP : Q * P = 1 := by
            ext k l
            have hbl : b l = ∑ r : Fin d, b l r • (Pi.single r (1 : ℚ) : Fin d → ℚ) := by
              ext r; simp [Pi.single_apply]
            have h1 := congrArg (fun v => b.repr v k) hbl
            simp only [b.repr_self, map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul,
              Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply] at h1
            simp only [Q, P, Matrix.one_apply]
            calc ∑ r : Fin d, b.repr (Pi.single r 1) k * b l r
                = ∑ r : Fin d, b l r * b.repr (Pi.single r 1) k :=
                  sum_congr rfl fun _ _ => mul_comm _ _
              _ = if l = k then 1 else 0 := h1.symm
              _ = if k = l then 1 else 0 := by simp [eq_comm]
          have hconj : matB g = Q * (ρ g : Matrix (Fin d) (Fin d) ℚ) * P := by
            ext k l
            have hv : (ρ g : Matrix (Fin d) (Fin d) ℚ).mulVec (b l) =
                ∑ r : Fin d, ((ρ g : Matrix (Fin d) (Fin d) ℚ).mulVec (b l) r) •
                  (Pi.single r (1 : ℚ) : Fin d → ℚ) := by ext r; simp [Pi.single_apply]
            simp only [matB, Matrix.of_apply, Q, P]; conv_lhs => rw [hv]
            simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul,
              Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
            calc ∑ r : Fin d, (∑ s : Fin d, (ρ g : Matrix (Fin d) (Fin d) ℚ) r s * b l s) *
                  b.repr (Pi.single r 1) k
                = ∑ r : Fin d, ∑ s : Fin d,
                    (b.repr (Pi.single r 1) k * (ρ g : Matrix (Fin d) (Fin d) ℚ) r s) * b l s := by
                  refine sum_congr rfl fun r _ => ?_
                  rw [sum_mul]; exact sum_congr rfl fun s _ => by ring
              _ = ∑ s : Fin d, (∑ r : Fin d,
                    b.repr (Pi.single r 1) k * (ρ g : Matrix (Fin d) (Fin d) ℚ) r s) * b l s := by
                  rw [Finset.sum_comm]; exact sum_congr rfl fun s _ => (sum_mul _ _ _).symm
          let e : Fin d₁ ⊕ Fin d₂ ≃ Fin d := finSumFinEquiv.trans (finCongr htot)
          let Pe : Matrix (Fin d) (Fin d) ℚ := P.submatrix id e.symm
          let Qe : Matrix (Fin d) (Fin d) ℚ := Q.submatrix e.symm id; have hQePe : Qe * Pe = 1 := by
            ext i j
            simpa [Qe, Pe, Matrix.mul_apply, Matrix.one_apply, e.symm.injective.eq_iff] using
              congrArg (fun M => M (e.symm i) (e.symm j)) hQP
          have hPeQe : Pe * Qe = 1 := mul_eq_one_comm.mp hQePe
          have hone_map : (1 : Matrix (Fin d) (Fin d) ℚ).map (C : ℚ →+* Polynomial ℚ) = 1 := by
            ext i j
            by_cases hij : i = j
            · subst hij; simp
            · simp [one_apply_ne hij]
          have hcm_eq : ((matB g).reindex e e).charmatrix =
              Qe.map C * (ρ g : Matrix (Fin d) (Fin d) ℚ).charmatrix * Pe.map C := by
            have hre : (matB g).reindex e e = Qe * (ρ g : Matrix (Fin d) (Fin d) ℚ) * Pe := by
              ext i j
              simp [Matrix.reindex_apply, submatrix_apply, hconj, Qe, Pe, Matrix.mul_apply]
            have hQPC : Qe.map (C : ℚ →+* Polynomial ℚ) * Pe.map (C : ℚ →+* Polynomial ℚ) = 1 := by
              rw [← Matrix.map_mul, hQePe, hone_map]
            have hcm : ∀ M : Matrix (Fin d) (Fin d) ℚ,
                M.charmatrix = X • (1 : Matrix (Fin d) (Fin d) (Polynomial ℚ)) -
                  M.map C := fun M => Matrix.ext fun i j => by
              by_cases hij : i = j
              · subst hij; rw [Matrix.sub_apply, Matrix.smul_apply (r := (X : Polynomial ℚ)),
                  one_apply_eq, smul_eq_mul, mul_one, Matrix.map_apply]
                exact charmatrix_apply_eq M i
              · rw [Matrix.sub_apply, Matrix.smul_apply (r := (X : Polynomial ℚ)),
                  one_apply_ne hij, smul_zero, zero_sub, Matrix.map_apply]
                exact charmatrix_apply_ne M i j hij
            rw [hcm, hcm, hre, mul_sub, sub_mul, Algebra.mul_smul_comm, mul_one,
              Algebra.smul_mul_assoc, hQPC, Matrix.map_mul, Matrix.map_mul]
          have hdetQP : (Qe.map (C : ℚ →+* Polynomial ℚ)).det *
              (Pe.map (C : ℚ →+* Polynomial ℚ)).det = 1 := by
            rw [← det_mul, ← Matrix.map_mul, hQePe, hone_map, Matrix.det_one]
          rw [← Matrix.charpoly_reindex e (matB g)]
          change ((matB g).reindex e e).charmatrix.det = _; rw [hcm_eq, det_mul, det_mul]
          calc (Qe.map C).det * (ρ g : Matrix (Fin d) (Fin d) ℚ).charpoly *
                (Pe.map C).det
              = ((Qe.map C).det * (Pe.map C).det) *
                (ρ g : Matrix (Fin d) (Fin d) ℚ).charpoly := by ring
            _ = (ρ g : Matrix (Fin d) (Fin d) ℚ).charpoly := by rw [hdetQP, one_mul]
        have hint₁₂ : ∀ g : G,
            (∀ k, IntQ ((ρ₁ g : Matrix (Fin d₁) (Fin d₁) ℚ).charpoly.coeff k)) ∧
            (∀ k, IntQ ((ρ₂ g : Matrix (Fin d₂) (Fin d₂) ℚ).charpoly.coeff k)) := fun g =>
          gauss_mul (A₁₁ g).charpoly_monic (A₂₂ g).charpoly_monic (fun k => by
            have hcp : (matB g).charpoly = (A₁₁ g).charpoly * (A₂₂ g).charpoly := by
              rw [hfb g]; exact Matrix.charpoly_fromBlocks_zero₂₁ (A₁₁ g) (A₁₂ g) (A₂₂ g)
            change IntQ (((A₁₁ g).charpoly * (A₂₂ g).charpoly).coeff k)
            rw [← hcp, hmatB_cp g]; exact hint g k)
        rcases ih d₁ (by omega) ρ₁ (fun g k => (hint₁₂ g).1 k) with ⟨L₁, hL₁, hL₁_inv⟩
        rcases ih d₂ (by omega) ρ₂ (fun g k => (hint₁₂ g).2 k) with ⟨L₂, hL₂, hL₂_inv⟩
        rcases hL₁ with ⟨⟨S₁, hS₁⟩, ⟨D₁, hD₁_pos, hD₁⟩⟩
        rcases hL₂ with ⟨⟨S₂, hS₂⟩, ⟨D₂, hD₂_pos, hD₂⟩⟩
        let Mβ : ℕ := ∏ t ∈ T, ∏ v ∈ S₂, ∏ i : Fin d₁, ((A₁₂ t).mulVec v i).den
        have hMβ_pos : 0 < Mβ := prod_pos fun _ _ =>
          prod_pos fun _ _ => prod_pos fun _ _ => Rat.den_pos _
        let K : ℕ := D₁ * Mβ; have hK_pos : 0 < K := Nat.mul_pos hD₁_pos hMβ_pos
        have hβ_mem : ∀ t ∈ T, ∀ y ∈ L₂, (A₁₂ t).mulVec ((K : ℚ) • y) ∈ L₁ := by
          intro t ht y hy; rw [← hS₂] at hy
          refine AddSubgroup.closure_induction (p := fun y _ => (A₁₂ t).mulVec ((K : ℚ) • y) ∈ L₁)
            (fun v hv => ?_)
            (by simp [L₁.zero_mem])
            (fun y₁ y₂ _ _ h₁ h₂ => by rw [smul_add, mulVec_add]; exact L₁.add_mem h₁ h₂)
            (fun y₁ _ h₁ => by rw [smul_neg, Matrix.mulVec_neg]; exact L₁.neg_mem h₁) hy
          rw [mulVec_smul, show (K : ℚ) = (D₁ : ℚ) * (Mβ : ℚ) by simp [K], mul_smul]
          refine lat_int hD₁ ((Mβ : ℚ) • (A₁₂ t).mulVec v) (fun i => ?_)
          have hdvd : ((A₁₂ t).mulVec v i).den ∣ Mβ := dvd_trans
            (dvd_prod_of_mem (fun i' : Fin d₁ => ((A₁₂ t).mulVec v i').den) (mem_univ i))
            (dvd_trans (dvd_prod_of_mem
              (fun w : Fin d₂ → ℚ => ∏ i' : Fin d₁, ((A₁₂ t).mulVec w i').den) hv)
              (dvd_prod_of_mem
                (fun s : G => ∏ w ∈ S₂, ∏ i' : Fin d₁, ((A₁₂ s).mulVec w i').den) ht))
          rcases hdvd with ⟨q, hq⟩; change IntQ ((Mβ : ℚ) * ((A₁₂ t).mulVec v i))
          rw [hq, Nat.cast_mul, mul_comm _ (q : ℚ), mul_assoc]
          exact i_ml ⟨(q : ℤ), by simp⟩ (int_den _)
        let S' : Finset (Fin d → ℚ) :=
          S₁.image (fun u => b.equivFun.symm (Sum.elim u (0 : Fin d₂ → ℚ))) ∪
          S₂.image (fun v => b.equivFun.symm (Sum.elim (0 : Fin d₁ → ℚ) ((K : ℚ) • v)))
        let L : AddSubgroup (Fin d → ℚ) := AddSubgroup.closure (S' : Set (Fin d → ℚ))
        have hL_iff : ∀ z : Fin d → ℚ, z ∈ L ↔ (fun i => b.repr z (Sum.inl i)) ∈ L₁ ∧
            ∃ y ∈ L₂, (fun j => b.repr z (Sum.inr j)) = (K : ℚ) • y := by
          let Lalt : AddSubgroup (Fin d → ℚ) :=
            { carrier := {z | (fun i => b.repr z (Sum.inl i)) ∈ L₁ ∧
                ∃ y ∈ L₂, (fun j => b.repr z (Sum.inr j)) = (K : ℚ) • y}
              zero_mem' := ⟨by
                  have h0 : (fun i => b.repr 0 (Sum.inl i)) = 0 := funext fun i => by simp
                  rw [h0]; exact L₁.zero_mem,
                0, L₂.zero_mem, by ext j; simp⟩
              add_mem' := fun {z₁ z₂} ⟨h₁a, y₁, hy₁, h₁b⟩ ⟨h₂a, y₂, hy₂, h₂b⟩ => ⟨by
                    have ha : (fun i => b.repr (z₁ + z₂) (Sum.inl i)) =
                        (fun i => b.repr z₁ (Sum.inl i)) + (fun i => b.repr z₂ (Sum.inl i)) :=
                      funext fun i => by simp [map_add]
                    rw [ha]; exact L₁.add_mem h₁a h₂a,
                  y₁ + y₂, L₂.add_mem hy₁ hy₂,
                  by ext j; have e₁ := congrFun h₁b j; have e₂ := congrFun h₂b j
                     simp only [map_add, Finsupp.coe_add, Pi.add_apply, Pi.smul_apply,
                       smul_eq_mul] at e₁ e₂ ⊢; linarith⟩
              neg_mem' := fun {z₁} ⟨h₁a, y₁, hy₁, h₁b⟩ => ⟨by
                    have hn : (fun i => b.repr (-z₁) (Sum.inl i)) =
                        -(fun i => b.repr z₁ (Sum.inl i)) := funext fun i => by simp [map_neg]
                    rw [hn]; exact L₁.neg_mem h₁a,
                  -y₁, L₂.neg_mem hy₁,
                  by ext j; have e₁ := congrFun h₁b j
                     simp only [map_neg, Finsupp.coe_neg, Pi.neg_apply, Pi.smul_apply,
                       smul_eq_mul] at e₁ ⊢; linarith⟩ }
          have heqL : L = Lalt := by
            apply le_antisymm
            · rw [AddSubgroup.closure_le]; intro z hz; rcases mem_union.mp hz with hz₁ | hz₂
              · rcases mem_image.mp hz₁ with ⟨u, hu, rfl⟩
                have hrep : (b.repr (b.equivFun.symm (Sum.elim u (0 : Fin d₂ → ℚ))) :
                    Fin d₁ ⊕ Fin d₂ → ℚ) = Sum.elim u (0 : Fin d₂ → ℚ) :=
                  b.equivFun.apply_symm_apply _
                refine ⟨?_, 0, L₂.zero_mem, ?_⟩
                · have : (fun i => b.repr (b.equivFun.symm (Sum.elim u (0 : Fin d₂ → ℚ)))
                      (Sum.inl i)) = u := funext fun i => congrFun hrep (Sum.inl i)
                  rw [this, ← hS₁]; exact AddSubgroup.subset_closure hu
                · ext j; rw [smul_zero]; exact congrFun hrep (Sum.inr j)
              · rcases mem_image.mp hz₂ with ⟨v, hv, rfl⟩
                have hrep : (b.repr (b.equivFun.symm (Sum.elim (0 : Fin d₁ → ℚ) ((K : ℚ) • v))) :
                    Fin d₁ ⊕ Fin d₂ → ℚ) = Sum.elim (0 : Fin d₁ → ℚ) ((K : ℚ) • v) :=
                  b.equivFun.apply_symm_apply _
                refine ⟨?_, v, hS₂ ▸ AddSubgroup.subset_closure hv, ?_⟩
                · have : (fun i => b.repr (b.equivFun.symm
                      (Sum.elim (0 : Fin d₁ → ℚ) ((K : ℚ) • v))) (Sum.inl i)) = 0 :=
                    funext fun i => congrFun hrep (Sum.inl i)
                  rw [this]; exact L₁.zero_mem
                · exact funext fun j => congrFun hrep (Sum.inr j)
            · intro z ⟨hza, y, hy, hzb⟩; have hz_decomp : z =
                  b.equivFun.symm (Sum.elim (fun i => b.repr z (Sum.inl i)) (0 : Fin d₂ → ℚ)) +
                  b.equivFun.symm (Sum.elim (0 : Fin d₁ → ℚ) ((K : ℚ) • y)) := by
                apply b.equivFun.injective
                rw [map_add, b.equivFun.apply_symm_apply, b.equivFun.apply_symm_apply]; ext (i | j)
                · change b.repr z (Sum.inl i) = b.repr z (Sum.inl i) + 0; simp
                · change b.repr z (Sum.inr j) = 0 + ((K : ℚ) • y) j
                  rw [zero_add]; exact congrFun hzb j
              rw [hz_decomp]; refine L.add_mem ?_ ?_
              · have h1 := hza; rw [← hS₁] at h1; refine AddSubgroup.closure_induction
                  (p := fun u _ => b.equivFun.symm (Sum.elim u (0 : Fin d₂ → ℚ)) ∈ L)
                  (fun u hu => AddSubgroup.subset_closure
                    (mem_union_left _ (mem_image_of_mem _ hu)))
                  (by have : Sum.elim (0 : Fin d₁ → ℚ) (0 : Fin d₂ → ℚ) = 0 := by
                        ext (i | j) <;> rfl
                      rw [this, map_zero]; exact L.zero_mem)
                  (fun u₁ u₂ _ _ h₁ h₂ => by
                    have : Sum.elim (u₁ + u₂) (0 : Fin d₂ → ℚ) =
                        Sum.elim u₁ 0 + Sum.elim u₂ 0 := by ext (i | j) <;> simp
                    rw [this, map_add]; exact L.add_mem h₁ h₂)
                  (fun u₁ _ h₁ => by
                    have : Sum.elim (-u₁) (0 : Fin d₂ → ℚ) =
                        -Sum.elim u₁ (0 : Fin d₂ → ℚ) := by ext (i | j) <;> simp
                    rw [this, map_neg]; exact L.neg_mem h₁) h1
              · have h2 := hy; rw [← hS₂] at h2; refine AddSubgroup.closure_induction
                  (p := fun v _ => b.equivFun.symm (Sum.elim (0 : Fin d₁ → ℚ) ((K : ℚ) • v)) ∈ L)
                  (fun v hv => AddSubgroup.subset_closure
                    (mem_union_right _ (mem_image_of_mem _ hv)))
                  (by have : Sum.elim (0 : Fin d₁ → ℚ) ((K : ℚ) • (0 : Fin d₂ → ℚ)) = 0 := by
                        ext (i | j) <;> simp
                      rw [this, map_zero]; exact L.zero_mem)
                  (fun v₁ v₂ _ _ h₁ h₂ => by
                    have : Sum.elim (0 : Fin d₁ → ℚ) ((K : ℚ) • (v₁ + v₂)) =
                        Sum.elim (0 : Fin d₁ → ℚ) ((K : ℚ) • v₁) +
                          Sum.elim (0 : Fin d₁ → ℚ) ((K : ℚ) • v₂) := by
                      ext (i | j) <;> simp [smul_add]
                    rw [this, map_add]; exact L.add_mem h₁ h₂)
                  (fun v₁ _ h₁ => by
                    have : Sum.elim (0 : Fin d₁ → ℚ) ((K : ℚ) • (-v₁)) =
                        -Sum.elim (0 : Fin d₁ → ℚ) ((K : ℚ) • v₁) := by ext (i | j) <;> simp
                    rw [this, map_neg]; exact L.neg_mem h₁) h2
          exact fun z => by rw [heqL]; rfl
        have hTi : ∀ t ∈ T, ∀ z ∈ L, (ρ t : Matrix (Fin d) (Fin d) ℚ).mulVec z ∈ L := by
          intro t ht z hz; rcases (hL_iff z).mp hz with ⟨hx, y, hy, hyeq⟩
          let x : Fin d₁ → ℚ := fun i => b.repr z (Sum.inl i)
          have hz_eq : z = b.equivFun.symm (Sum.elim x ((K : ℚ) • y)) := by
            apply b.equivFun.injective
            rw [b.equivFun.apply_symm_apply]; ext (i | j)
            · rfl
            · exact congrFun hyeq j
          have hrep : (b.repr ((ρ t : Matrix (Fin d) (Fin d) ℚ).mulVec z) : Fin d₁ ⊕ Fin d₂ → ℚ) =
              Sum.elim ((A₁₁ t).mulVec x + (A₁₂ t).mulVec ((K : ℚ) • y))
                ((K : ℚ) • (A₂₂ t).mulVec y) := by
            rw [hz_eq]; have h1 : (b.repr ((ρ t : Matrix (Fin d) (Fin d) ℚ).mulVec
                (b.equivFun.symm (Sum.elim x ((K : ℚ) • y)))) : Fin d₁ ⊕ Fin d₂ → ℚ) =
                (matB t).mulVec (Sum.elim x ((K : ℚ) • y)) :=
              hmBv t (Sum.elim x ((K : ℚ) • y))
            rw [h1, hfb t, fromBlocks_mulVec]; simp [mulVec_smul]
          rw [hL_iff]; refine ⟨?_, (A₂₂ t).mulVec y, hL₂_inv t y hy, ?_⟩
          · have : (fun i => b.repr ((ρ t : Matrix (Fin d) (Fin d) ℚ).mulVec z) (Sum.inl i)) =
                (A₁₁ t).mulVec x + (A₁₂ t).mulVec ((K : ℚ) • y) :=
              funext fun i => congrFun hrep (Sum.inl i)
            rw [this]; exact L₁.add_mem (hL₁_inv t x hx) (hβ_mem t ht y hy)
          · exact funext fun j => congrFun hrep (Sum.inr j)
        have hG_inv : ∀ g : G, ∀ z ∈ L, (ρ g : Matrix (Fin d) (Fin d) ℚ).mulVec z ∈ L := by
          intro g; rcases hTgen g with ⟨w, hw, rfl⟩
          induction w with
          | nil => intro z hz; simpa using hz
          | cons t ws ihw =>
            intro z hz; rw [List.prod_cons, map_mul, Units.val_mul, ← mulVec_mulVec]
            exact hTi t (hw t List.mem_cons_self) _
              (ihw (fun s hs => hw s (List.mem_cons_of_mem t hs)) z hz)
        let Mb : ℕ := ∏ r : Fin d, ∏ k : Fin d₁ ⊕ Fin d₂, (b.repr (Pi.single r 1) k).den
        have hMb_pos : 0 < Mb := prod_pos fun _ _ => prod_pos fun _ _ => Rat.den_pos _
        let Dtot : ℕ := K * D₂ * Mb
        have hDtp : 0 < Dtot := Nat.mul_pos (Nat.mul_pos hK_pos hD₂_pos) hMb_pos
        have hMb_int : ∀ (r : Fin d) (k : Fin d₁ ⊕ Fin d₂),
            IntQ ((Mb : ℚ) * b.repr (Pi.single r 1) k) := by
          intro r k; have hdvd : (b.repr (Pi.single r 1) k).den ∣ Mb := dvd_trans
            (dvd_prod_of_mem (fun k' => (b.repr (Pi.single r 1) k').den) (mem_univ k))
            (dvd_prod_of_mem
              (fun r' : Fin d => ∏ k', (b.repr (Pi.single r' 1) k').den) (mem_univ r))
          rcases hdvd with ⟨q, hq⟩; rw [hq, Nat.cast_mul, mul_comm _ (q : ℚ), mul_assoc]
          exact i_ml ⟨(q : ℤ), by simp⟩ (int_den _)
        have hDtm : ∀ r : Fin d, (Dtot : ℚ) • Pi.single r (1 : ℚ) ∈ L := by
          intro r; rw [hL_iff]
          refine ⟨?_, (D₂ : ℚ) • (fun j => (Mb : ℚ) * b.repr (Pi.single r 1) (Sum.inr j)),
            lat_int hD₂ _ (fun j => hMb_int r (Sum.inr j)), ?_⟩
          · have heq : (fun i => b.repr ((Dtot : ℚ) • Pi.single r 1) (Sum.inl i)) =
                (D₁ : ℚ) • (fun i => ((Mβ * D₂ : ℕ) : ℚ) *
                  ((Mb : ℚ) * b.repr (Pi.single r 1) (Sum.inl i))) := by
              ext i; simp [Dtot, K]; ring
            rw [heq]; exact lat_int hD₁ _ (fun i =>
              i_ml ⟨((Mβ * D₂ : ℕ) : ℤ), by simp⟩ (hMb_int r (Sum.inl i)))
          · ext j; simp [Dtot]; ring
        exact ⟨L, ⟨⟨S', rfl⟩, ⟨Dtot, hDtp, hDtm⟩⟩, hG_inv⟩
      · exact bass_irr hd0 ρ hint hred

private theorem s_wd {G : Type*} [Group G] {T : Set G} (hTgen : closure T = ⊤)
    (g : G) : ∃ w : List G, (∀ t ∈ w, t ∈ T ∨ t⁻¹ ∈ T) ∧ w.prod = g := by
  have hg : g ∈ closure T := hTgen ▸ mem_top g
  refine closure_induction (p := fun g _ => ∃ w : List G, (∀ t ∈ w, t ∈ T ∨ t⁻¹ ∈ T) ∧ w.prod = g)
    (fun t ht => ⟨[t], fun s hs => by
      rcases List.mem_singleton.mp hs with rfl; exact Or.inl ht, List.prod_singleton⟩)
    ⟨[], fun _ h => False.elim (List.not_mem_nil h), rfl⟩
    (fun _ _ _ _ ⟨w₁, hw₁, h₁⟩ ⟨w₂, hw₂, h₂⟩ => ⟨w₁ ++ w₂, fun s hs => by
        rcases List.mem_append.mp hs with h | h
        · exact hw₁ s h
        · exact hw₂ s h, by rw [List.prod_append, h₁, h₂]⟩)
    (fun _ _ ⟨w, hw, h⟩ => ⟨(w.map Inv.inv).reverse, fun s hs => by
        rcases List.mem_map.mp (List.mem_reverse.mp hs) with ⟨t, ht, rfl⟩
        rcases hw t ht with h₁ | h₂
        · exact Or.inr (by simpa using h₁)
        · exact Or.inl h₂, by
        rw [← h]; clear hw h
        induction w with
        | nil => simp
        | cons a ws ihw =>
          rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton,
            List.prod_cons, _root_.mul_inv_rev, ihw]⟩) hg

private theorem norm_ab {G : Type*} [Group G]
    (H₀ Z : Subgroup G) (T : Set G) (hTfin : T.Finite) (hTgen : closure T = ⊤)
    (hH0p : IsPolycyclicByFinite H₀) (hZle : Z ≤ H₀) (hZN : (Z.subgroupOf H₀).Normal)
    (hZab : ∀ x ∈ Z, ∀ y ∈ Z, x * y = y * x)
    (hZtf : ∀ x ∈ Z, ∀ n : ℕ, 0 < n → x ^ n = 1 → x = 1)
    (hZcomm : IsCommensurated Z) (hgrowth : HasSubexponentialCosetGrowth H₀ T) :
    ∃ Z₁ : Subgroup G, Z₁ ≤ Z ∧ Z₁.Normal ∧ Finite (Z ⧸ Z₁.subgroupOf Z) := by
  let _ : CommGroup Z := { (inferInstance : Group Z) with
      mul_comm := fun a b => Subtype.ext (hZab a.1 a.2 b.1 b.2) }
  let _ : DecidableEq (Additive Z) := Classical.decEq (Additive Z); have hZfg : Group.FG Z := by
    let eZ : Z.subgroupOf H₀ ≃* Z :=
      { toFun := fun x => ⟨x.1.1, x.2⟩,
        invFun := fun z => ⟨⟨z.1, hZle z.2⟩, z.2⟩, left_inv := fun _ => rfl,
        right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl }
    rcases Group.fg_iff.mp (pbf_sfg hH0p (Z.subgroupOf H₀)) with ⟨S₀, hS₀_cl, hS₀_fin⟩
    refine Group.fg_iff.mpr ⟨eZ '' S₀, ?_, hS₀_fin.image eZ⟩
    rw [eq_top_iff]; intro z _; have hm : eZ.symm z ∈ closure S₀ := hS₀_cl ▸ mem_top _
    have him : eZ (eZ.symm z) ∈ closure (eZ '' S₀) :=
      closure_induction (p := fun x _ => eZ x ∈ closure (eZ '' S₀))
        (fun x hx => subset_closure ⟨x, hx, rfl⟩)
        (by rw [map_one]; exact Subgroup.one_mem _)
        (fun _ _ _ _ h₁ h₂ => by rw [map_mul]; exact Subgroup.mul_mem _ h₁ h₂)
        (fun _ _ h₁ => by rw [map_inv]; exact Subgroup.inv_mem _ h₁) hm
    rwa [eZ.apply_symm_apply] at him
  have _ : Module.Finite ℤ (Additive Z) := by
    rcases Group.fg_iff.mp hZfg with ⟨SZ, hSZ_cl, hSZ_fin⟩
    have hfg_top : (⊤ : Submodule ℤ (Additive Z)).FG := ⟨hSZ_fin.toFinset.image ofMul, by
        rw [eq_top_iff]; intro a _; have hm : toMul a ∈ closure SZ := hSZ_cl ▸ mem_top _
        exact closure_induction (p := fun z _ => ofMul z ∈ Submodule.span ℤ
            ((hSZ_fin.toFinset.image ofMul : Finset _) : Set (Additive Z)))
          (fun z hz => Submodule.subset_span (mem_coe.mpr (mem_image_of_mem _
            (hSZ_fin.mem_toFinset.mpr hz))))
          (Submodule.zero_mem _)
          (fun z₁ z₂ _ _ h₁ h₂ => by rw [ofMul_mul]; exact Submodule.add_mem _ h₁ h₂)
          (fun z₁ _ h₁ => by rw [ofMul_inv]; exact Submodule.neg_mem _ h₁) hm⟩
    exact ⟨hfg_top⟩
  have _ : Module.IsTorsionFree ℤ (Additive Z) :=
    Module.isTorsionFree_iff_smul_eq_zero.mpr fun n a hna => by
      by_cases hn0 : n = 0
      · exact Or.inl hn0
      · right
        have hzp : (toMul a) ^ n = 1 := hna; have hnp : (toMul a) ^ n.natAbs = 1 := by
          rcases Int.natAbs_eq n with he | he
          · have : (toMul a) ^ (n.natAbs : ℤ) = 1 := he ▸ hzp; exact_mod_cast this
          · have : (toMul a) ^ (-(n.natAbs : ℤ)) = 1 := he ▸ hzp
            rw [_root_.zpow_neg, inv_eq_one] at this
            exact_mod_cast this
        have h1 : (toMul a).1 = 1 := hZtf (toMul a).1 (toMul a).2 n.natAbs (Int.natAbs_pos.mpr hn0)
            (by simpa [SubmonoidClass.coe_pow] using congrArg Subtype.val hnp)
        exact show toMul a = 1 from Subtype.ext h1
  rcases Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := Additive Z) with ⟨d, bZ⟩
  let ι : Z → (Fin d → ℚ) := fun z i => ((bZ.repr (ofMul z) i : ℤ) : ℚ)
  have hι_one : ι 1 = 0 := by ext i; simp [ι]
  have hι_mul : ∀ x y : Z, ι (x * y) = ι x + ι y := fun x y => by
    ext i; change (((bZ.repr (ofMul x + ofMul y) i : ℤ) : ℚ)) = _
    simp [ι, map_add]
  have hι_pow : ∀ (x : Z) (k : ℕ), ι (x ^ k) = (k : ℚ) • ι x := by
    intro x k
    induction k with
    | zero => simp [hι_one]
    | succ k ihk =>
      rw [pow_succ, hι_mul, ihk]; ext i; simp [add_mul]
  have hι_inj : Injective ι := fun x y hxy => by
    apply ofMul.injective
    apply bZ.repr.injective
    ext i
    exact Int.cast_injective (α := ℚ) (congrFun hxy i)
  have hιbas : ∀ i : Fin d, ι (toMul (bZ i)) = Pi.single i 1 := fun i => by
    ext j; simp [ι, bZ.repr_self, Finsupp.single_apply, Pi.single_apply, eq_comm]
  have hιsurj : ∀ v : Fin d → ℚ, (∀ i : Fin d, IntQ (v i)) → ∃ z : Z, ι z = v := by
    intro v hv; let c : Fin d → ℤ := fun i => Classical.choose (hv i)
    refine ⟨toMul (∑ i : Fin d, c i • bZ i), ?_⟩
    ext j
    simp [ι, map_sum, map_smul, bZ.repr_self, Finsupp.single_apply, c, Classical.choose_spec (hv j)]
  let Ug : G → Subgroup Z := fun g => (Z ⊓ Z.map (conj g⁻¹).toMonoidHom).subgroupOf Z
  have hUg_fin : ∀ g : G, Finite (Z ⧸ Ug g) := fun g => (hZcomm g⁻¹).1
  let mg : G → ℕ := fun g => @Fintype.card (Z ⧸ Ug g) (Fintype.ofFinite _)
  have hmgP : ∀ g : G, 0 < mg g := fun g =>
    @Fintype.card_pos (Z ⧸ Ug g) (Fintype.ofFinite _) ⟨mk 1⟩
  have hmgc : ∀ (g : G) (z : Z), g * z.1 ^ mg g * g⁻¹ ∈ Z := by
    intro g z; let _ : Fintype (Z ⧸ Ug g) := Fintype.ofFinite _
    have hpow1 : (mk z : Z ⧸ Ug g) ^ Fintype.card (Z ⧸ Ug g) = 1 := pow_card_eq_one
    rw [← mk_pow] at hpow1
    have hmem : z ^ mg g ∈ Ug g := by have h1 := qeq.mp hpow1; simpa [mg] using h1
    rcases hmem.2 with ⟨w, hw, hwe⟩; have hwe' : g⁻¹ * w * g = z.1 ^ mg g := by
      simpa [MulAut.conj_apply, SubmonoidClass.coe_pow] using hwe
    have hw_eq : g * z.1 ^ mg g * g⁻¹ = w := by rw [← hwe']; group
    rw [hw_eq]; exact hw
  let mat : G → Matrix (Fin d) (Fin d) ℚ := fun g r i =>
    (mg g : ℚ)⁻¹ * ι ⟨g * (toMul (bZ i)).1 ^ mg g * g⁻¹, hmgc g (toMul (bZ i))⟩ r
  have hmmg : ∀ (g : G) (z : Z),
      (mg g : ℚ) • (mat g).mulVec (ι z) = ι ⟨g * z.1 ^ mg g * g⁻¹, hmgc g z⟩ := by
    intro g z; let φ₁ : Additive Z →+ (Fin d → ℚ) :=
      { toFun := fun a => (mg g : ℚ) • (mat g).mulVec (ι (toMul a))
        map_zero' := by simp [hι_one]
        map_add' := fun a b => by
          change (mg g : ℚ) • (mat g).mulVec (ι (toMul a * toMul b)) = _
          rw [hι_mul, mulVec_add, smul_add] }
    let φ₂ : Additive Z →+ (Fin d → ℚ) :=
      { toFun := fun a => ι ⟨g * (toMul a).1 ^ mg g * g⁻¹, hmgc g (toMul a)⟩
        map_zero' := by
          have hsub : (⟨g * (toMul (0 : Additive Z)).1 ^ mg g * g⁻¹,
              hmgc g (toMul 0)⟩ : Z) = 1 := Subtype.ext (by
            change g * (1 : G) ^ mg g * g⁻¹ = 1; group)
          rw [hsub, hι_one]
        map_add' := fun a b => by
          have hcomm_ab : (toMul a).1 * (toMul b).1 = (toMul b).1 * (toMul a).1 :=
            hZab _ (toMul a).2 _ (toMul b).2
          have hmp : ((toMul a).1 * (toMul b).1) ^ mg g = (toMul a).1 ^ mg g * (toMul b).1 ^ mg g :=
            Commute.mul_pow hcomm_ab (mg g)
          have hsub : (⟨g * (toMul (a + b)).1 ^ mg g * g⁻¹, hmgc g (toMul (a + b))⟩ : Z) =
              ⟨g * (toMul a).1 ^ mg g * g⁻¹, hmgc g (toMul a)⟩ *
              ⟨g * (toMul b).1 ^ mg g * g⁻¹, hmgc g (toMul b)⟩ :=
            Subtype.ext (by
              change g * ((toMul a).1 * (toMul b).1) ^ mg g * g⁻¹ =
                (g * (toMul a).1 ^ mg g * g⁻¹) * (g * (toMul b).1 ^ mg g * g⁻¹)
              rw [hmp]; group)
          rw [hsub, hι_mul] }
    have hbsE : ∀ i : Fin d, φ₁ (bZ i) = φ₂ (bZ i) := by
      intro i; ext r
      have hmg_ne : (mg g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hmgP g))
      have hcol : (mat g).mulVec (Pi.single i 1) r = mat g r i := by simp
      change (mg g : ℚ) * (mat g).mulVec (ι (toMul (bZ i))) r = _; rw [hιbas i, hcol]
      dsimp only [mat]; rw [← mul_assoc, mul_inv_cancel₀ hmg_ne, one_mul]; rfl
    have hexp : ofMul z = ∑ i : Fin d, bZ.repr (ofMul z) i • bZ i := (bZ.sum_repr _).symm
    change φ₁ (ofMul z) = φ₂ (ofMul z); rw [hexp, map_sum, map_sum]
    exact sum_congr rfl fun i _ => by rw [map_zsmul, map_zsmul, hbsE i]
  have hmsp : ∀ (g : G) (z : Z) (k : ℕ) (hk : 0 < k) (hz : g * z.1 ^ k * g⁻¹ ∈ Z),
      (mat g).mulVec (ι z) = (k : ℚ)⁻¹ • ι ⟨g * z.1 ^ k * g⁻¹, hz⟩ := by
    intro g z k hk hz; have h1 := hmmg g (z ^ k); rw [hι_pow, mulVec_smul, smul_comm] at h1
    have hsub : (⟨g * (z ^ k).1 ^ mg g * g⁻¹, hmgc g (z ^ k)⟩ : Z) =
        (⟨g * z.1 ^ k * g⁻¹, hz⟩ : Z) ^ mg g := Subtype.ext (by
      change g * (z ^ k).1 ^ mg g * g⁻¹ = ((⟨g * z.1 ^ k * g⁻¹, hz⟩ : Z) ^ mg g).1
      rw [SubmonoidClass.coe_pow, SubmonoidClass.coe_pow]; clear h1
      induction mg g with
      | zero => simp
      | succ n ihn => rw [pow_succ, pow_succ, ← ihn]; group)
    rw [hsub, hι_pow] at h1
    have hmg_ne : (mg g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hmgP g))
    have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk); ext r
    have hr := congrFun h1 r; simp only [Pi.smul_apply, smul_eq_mul] at hr ⊢
    have h2 : (mg g : ℚ) * (mat g).mulVec (ι z) r =
        (mg g : ℚ) * ((k : ℚ)⁻¹ * ι ⟨g * z.1 ^ k * g⁻¹, hz⟩ r) := by
      apply mul_left_cancel₀ hk_ne
      calc (k : ℚ) * ((mg g : ℚ) * (mat g).mulVec (ι z) r)
          = (mg g : ℚ) * ι ⟨g * z.1 ^ k * g⁻¹, hz⟩ r := hr
        _ = (mg g : ℚ) * (((k : ℚ) * (k : ℚ)⁻¹) * ι ⟨g * z.1 ^ k * g⁻¹, hz⟩ r) := by
          rw [mul_inv_cancel₀ hk_ne, one_mul]
        _ = (k : ℚ) * ((mg g : ℚ) * ((k : ℚ)⁻¹ * ι ⟨g * z.1 ^ k * g⁻¹, hz⟩ r)) := by ring
    exact mul_left_cancel₀ hmg_ne h2
  have hmone : mat 1 = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro i; rw [Matrix.one_mulVec, ← hιbas i,
      hmsp 1 (toMul (bZ i)) 1 Nat.one_pos (by simp [(toMul (bZ i)).2])]
    simp [hιbas i]
  have hmmul : ∀ g₁ g₂ : G, mat (g₁ * g₂) = mat g₁ * mat g₂ := by
    intro g₁ g₂; apply Matrix.ext_of_mulVec_single
    intro i; let z : Z := toMul (bZ i); let k₂ : ℕ := mg g₂
    let w : Z := ⟨g₂ * z.1 ^ k₂ * g₂⁻¹, hmgc g₂ z⟩; let k₁ : ℕ := mg g₁
    have hwp : w.1 ^ k₁ = g₂ * (z.1 ^ k₂) ^ k₁ * g₂⁻¹ := by
      dsimp only [w]
      induction k₁ with
      | zero => simp
      | succ n ihn => rw [pow_succ, pow_succ, ihn]; group
    have hval_eq : (g₁ * g₂) * z.1 ^ (k₂ * k₁) * (g₁ * g₂)⁻¹ = g₁ * w.1 ^ k₁ * g₁⁻¹ := by
      rw [hwp, ← pow_mul]; group
    have hconj12 : (g₁ * g₂) * z.1 ^ (k₂ * k₁) * (g₁ * g₂)⁻¹ ∈ Z := hval_eq.symm ▸ hmgc g₁ w
    have h12 := hmsp (g₁ * g₂) z (k₂ * k₁) (Nat.mul_pos (hmgP g₂) (hmgP g₁)) hconj12
    have h2 := hmsp g₂ z k₂ (hmgP g₂) (hmgc g₂ z)
    have h1 := hmsp g₁ w k₁ (hmgP g₁) (hmgc g₁ w)
    have hsub_eq : (⟨(g₁ * g₂) * z.1 ^ (k₂ * k₁) * (g₁ * g₂)⁻¹, hconj12⟩ : Z) =
        ⟨g₁ * w.1 ^ k₁ * g₁⁻¹, hmgc g₁ w⟩ := Subtype.ext hval_eq
    rw [← hιbas i]; change (mat (g₁ * g₂)).mulVec (ι z) = (mat g₁ * mat g₂).mulVec (ι z)
    rw [← mulVec_mulVec, h2, mulVec_smul, h1, h12, hsub_eq, smul_smul]; congr 1
    rw [Nat.cast_mul, _root_.mul_inv_rev, mul_comm]
  let ρ : G →* (Matrix (Fin d) (Fin d) ℚ)ˣ :=
    { toFun := fun g => ⟨mat g, mat g⁻¹,
        by rw [← hmmul, mul_inv_cancel, hmone],
        by rw [← hmmul, inv_mul_cancel, hmone]⟩,
      map_one' := Units.ext hmone, map_mul' := fun g₁ g₂ => Units.ext (hmmul g₁ g₂) }
  have hQpoly : IsPolycyclicByFinite (H₀ ⧸ Z.subgroupOf H₀) := pbf_qt hH0p (Z.subgroupOf H₀)
  rcases pZ_core hQpoly with ⟨P₀, hP₀N, hP₀fin, hP₀Z⟩
  let _ : Fintype ((H₀ ⧸ Z.subgroupOf H₀) ⧸ P₀) := Fintype.ofFinite _
  let B₀ : ℕ := Fintype.card ((H₀ ⧸ Z.subgroupOf H₀) ⧸ P₀)
  have hB0p : 0 < B₀ := Fintype.card_pos
  have htree_bound : ∀ g : G, ∃ L₁ : ℕ, 1 ≤ L₁ ∧ ∀ n : ℕ, 1 ≤ n → ∃ Fn : Finset (G ⧸ H₀),
        (∀ x ∈ Fn, ∃ w : List G, (∀ t ∈ w, t ∈ T ∨ t⁻¹ ∈ T) ∧ w.length ≤ L₁ * n ∧ x = mk w.prod) ∧
        mg (g ^ n) ≤ B₀ * Fn.card := by
    intro g; let _ : Fintype (Z ⧸ Ug g) := Fintype.ofFinite _; let rep : Z ⧸ Ug g → Z := out
    have hrpW : ∀ q : Z ⧸ Ug g,
        ∃ w : List G, (∀ t ∈ w, t ∈ T ∨ t⁻¹ ∈ T) ∧ w.prod = (rep q).1 * g⁻¹ :=
      fun q => s_wd hTgen ((rep q).1 * g⁻¹)
    choose fw hfw using hrpW
    let wlen : Z ⧸ Ug g → ℕ := fun q => (fw q).length; let L₁ : ℕ := (univ.image wlen).max'
      ⟨wlen (mk 1), mem_image_of_mem wlen (mem_univ _)⟩ + 1
    have hL1g : 1 ≤ L₁ := Nat.succ_le_succ (Nat.zero_le _)
    have hfwL : ∀ q : Z ⧸ Ug g, (fw q).length ≤ L₁ := fun q =>
      le_trans (Finset.le_max' (univ.image wlen) (wlen q)
        (mem_image_of_mem wlen (mem_univ q))) (Nat.le_succ _)
    have hstW : ∀ (n : ℕ) (z : Z), ∃ (w : List G) (y : Z), (∀ t ∈ w, t ∈ T ∨ t⁻¹ ∈ T) ∧
          w.length ≤ L₁ * n ∧ z.1 * (g ^ n)⁻¹ = w.prod * y.1 := by
      intro n
      induction n with
      | zero =>
        intro z; exact ⟨[], z, fun _ h => False.elim (List.not_mem_nil h), by simp, by simp⟩
      | succ n ihn =>
        intro z; let q : Z ⧸ Ug g := mk z; have hrel : (rep q)⁻¹ * z ∈ Ug g := qo_m (Ug g) z
        rcases hrel.2 with ⟨u, hu, hue⟩
        have hue' : g⁻¹ * u * g = (rep q).1⁻¹ * z.1 := by simpa [MulAut.conj_apply] using hue
        rcases ihn ⟨u, hu⟩ with ⟨w₂, y, hw₂, hlen₂, heq₂⟩
        refine ⟨fw q ++ w₂, y, fun t ht => ?_, ?_, ?_⟩
        · rcases List.mem_append.mp ht with h | h
          · exact (hfw q).1 t h
          · exact hw₂ t h
        · rw [List.length_append, Nat.mul_succ, add_comm (L₁ * n) L₁]
          exact Nat.add_le_add (hfwL q) hlen₂
        · have hz_eq : z.1 = (rep q).1 * (g⁻¹ * u * g) := by rw [hue']; group
          have hstep : z.1 * (g ^ (n + 1))⁻¹ = ((rep q).1 * g⁻¹) * (u * (g ^ n)⁻¹) := by
            conv_lhs => rw [hz_eq, pow_succ', _root_.mul_inv_rev]
            group
          rw [hstep, heq₂, List.prod_append, (hfw q).2]; group
    refine ⟨L₁, hL1g, fun n _ => ?_⟩
    let _ : Fintype (Z ⧸ Ug (g ^ n)) := Fintype.ofFinite _
    let ψ : Z ⧸ Ug (g ^ n) → G ⧸ H₀ := fun q => liftOn' q (fun z => (mk (z.1 * (g ^ n)⁻¹) : G ⧸ H₀))
        (fun a b hab => by
          have hm : a⁻¹ * b ∈ Ug (g ^ n) := lr_m hab; rcases hm.2 with ⟨u, hu, hue⟩
          have hue' : (g ^ n)⁻¹ * u * ((g ^ n)⁻¹)⁻¹ = a.1⁻¹ * b.1 := hue; apply qeq.mpr
          have hv : (a.1 * (g ^ n)⁻¹)⁻¹ * (b.1 * (g ^ n)⁻¹) = u := by
            have : g ^ n * (a.1⁻¹ * b.1) * (g ^ n)⁻¹ = u := by rw [← hue']; group
            rw [← this]; group
          rw [hv]; exact hZle hu)
    let Fn : Finset (G ⧸ H₀) := univ.image ψ
    have hFnB : ∀ x ∈ Fn, ∃ w : List G, (∀ t ∈ w, t ∈ T ∨ t⁻¹ ∈ T) ∧
        w.length ≤ L₁ * n ∧ x = mk w.prod := by
      intro x hx; rcases mem_image.mp hx with ⟨q, _, rfl⟩; refine inductionOn' q fun z => ?_
      rcases hstW n z with ⟨w, y, hw, hlen, heq⟩; refine ⟨w, hw, hlen, (qeq.mpr ?_).symm⟩
      rw [heq, inv_mul_cancel_left]; exact hZle y.2
    have hcjH : ∀ z : Z, ψ (mk z) = mk (g ^ n)⁻¹ ↔ g ^ n * z.1 * (g ^ n)⁻¹ ∈ H₀ := fun z => by
      change (mk (z.1 * (g ^ n)⁻¹) : G ⧸ H₀) = mk (g ^ n)⁻¹ ↔ _; rw [eq_comm, QuotientGroup.eq]
      have hv : ((g ^ n)⁻¹)⁻¹ * (z.1 * (g ^ n)⁻¹) = g ^ n * z.1 * (g ^ n)⁻¹ := by group
      rw [hv]
    let Ksub : Subgroup (Z ⧸ Ug (g ^ n)) :=
      { carrier := {q | ψ q = mk (g ^ n)⁻¹},
        one_mem' := (hcjH 1).mpr (by simp [H₀.one_mem]),
        mul_mem' := fun {q₁ q₂} h₁ h₂ => inductionOn₂' q₁ q₂ (fun z₁ z₂ hz₁ hz₂ => by
            have hm₁ : g ^ n * z₁.1 * (g ^ n)⁻¹ ∈ H₀ := (hcjH z₁).mp hz₁
            have hm₂ : g ^ n * z₂.1 * (g ^ n)⁻¹ ∈ H₀ := (hcjH z₂).mp hz₂
            refine (hcjH (z₁ * z₂)).mpr ?_
            have hv : g ^ n * (z₁ * z₂).1 * (g ^ n)⁻¹ =
                (g ^ n * z₁.1 * (g ^ n)⁻¹) * (g ^ n * z₂.1 * (g ^ n)⁻¹) := by
              change g ^ n * (z₁.1 * z₂.1) * (g ^ n)⁻¹ = _; group
            rw [hv]; exact H₀.mul_mem hm₁ hm₂) h₁ h₂,
        inv_mem' := fun {q₁} h₁ => inductionOn' q₁ (fun z₁ hz₁ => by
            have hm₁ : g ^ n * z₁.1 * (g ^ n)⁻¹ ∈ H₀ := (hcjH z₁).mp hz₁
            refine (hcjH z₁⁻¹).mpr ?_
            have hv : g ^ n * (z₁⁻¹).1 * (g ^ n)⁻¹ = (g ^ n * z₁.1 * (g ^ n)⁻¹)⁻¹ := by
              change g ^ n * z₁.1⁻¹ * (g ^ n)⁻¹ = _; group
            rw [hv]; exact H₀.inv_mem hm₁) h₁ }
    let _ : Fintype Ksub := Fintype.ofFinite _; have hK_le : Fintype.card Ksub ≤ B₀ := by
      have hconjH : ∀ z : Z, (mk z : Z ⧸ Ug (g ^ n)) ∈ Ksub →
          g ^ n * z.1 * (g ^ n)⁻¹ ∈ H₀ := fun z hz => (hcjH z).mp hz
      let θ : Ksub →* H₀ ⧸ Z.subgroupOf H₀ :=
        { toFun := fun k => mk
            ⟨g ^ n * (out k.1 : Z).1 * (g ^ n)⁻¹, hconjH (out k.1) (by
                have ho : (mk (out k.1) : Z ⧸ Ug (g ^ n)) = k.1 := out_eq k.1; rw [ho]; exact k.2)⟩,
          map_one' := by
            have h1 : (1 : Z)⁻¹ * out (1 : Z ⧸ Ug (g ^ n)) ∈ Ug (g ^ n) :=
              qeq.mp (out_eq (1 : Z ⧸ Ug (g ^ n))).symm
            rcases h1.2 with ⟨u, hu, hue⟩; have hue' : (g ^ n)⁻¹ * u * ((g ^ n)⁻¹)⁻¹ =
                (1 : G)⁻¹ * (out (1 : Z ⧸ Ug (g ^ n)) : Z).1 := hue
            symm; apply qeq.mpr
            change (1 : G)⁻¹ * (g ^ n * (out (1 : Z ⧸ Ug (g ^ n)) : Z).1 * (g ^ n)⁻¹) ∈ Z
            have hv : (1 : G)⁻¹ * (g ^ n * (out (1 : Z ⧸ Ug (g ^ n)) : Z).1 * (g ^ n)⁻¹) = u := by
              have h2 : (g ^ n)⁻¹ * u * g ^ n =
                  (out (1 : Z ⧸ Ug (g ^ n)) : Z).1 := by simpa using hue'
              rw [← h2]; group
            rw [hv]; exact hu,
          map_mul' := fun k₁ k₂ => by
            let z₁ : Z := out k₁.1; let z₂ : Z := out k₂.1; let z₁₂ : Z := out (k₁ * k₂).1
            have hrel : (z₁ * z₂)⁻¹ * z₁₂ ∈ Ug (g ^ n) := qeq.mp (by
              have h1 : (mk z₁ : Z ⧸ Ug (g ^ n)) = k₁.1 := out_eq k₁.1
              have h2 : (mk z₂ : Z ⧸ Ug (g ^ n)) = k₂.1 := out_eq k₂.1
              have h12 : (mk z₁₂ : Z ⧸ Ug (g ^ n)) = (k₁ * k₂).1 := out_eq (k₁ * k₂).1
              rw [mk_mul, h1, h2, h12]; rfl)
            rcases hrel.2 with ⟨u, hu, hue⟩
            have hue' : (g ^ n)⁻¹ * u * ((g ^ n)⁻¹)⁻¹ = (z₁.1 * z₂.1)⁻¹ * z₁₂.1 := hue
            have hu_eq : u = g ^ n * ((z₁.1 * z₂.1)⁻¹ * z₁₂.1) * (g ^ n)⁻¹ := by rw [← hue']; group
            symm
            apply qeq.mpr
            change (g ^ n * z₁.1 * (g ^ n)⁻¹ * (g ^ n * z₂.1 * (g ^ n)⁻¹))⁻¹ *
              (g ^ n * z₁₂.1 * (g ^ n)⁻¹) ∈ Z
            have hv : (g ^ n * z₁.1 * (g ^ n)⁻¹ * (g ^ n * z₂.1 * (g ^ n)⁻¹))⁻¹ *
                (g ^ n * z₁₂.1 * (g ^ n)⁻¹) = u := by rw [hu_eq]; group
            rw [hv]; exact hu }
      have hθ_inj : Injective θ := by
        intro k₁ k₂ heq; let z₁ : Z := out k₁.1; let z₂ : Z := out k₂.1
        have hm : (g ^ n * z₁.1 * (g ^ n)⁻¹)⁻¹ * (g ^ n * z₂.1 * (g ^ n)⁻¹) ∈ Z :=
          show (⟨g ^ n * z₁.1 * (g ^ n)⁻¹, _⟩ : H₀)⁻¹ * ⟨g ^ n * z₂.1 * (g ^ n)⁻¹, _⟩ ∈
            Z.subgroupOf H₀ from qeq.mp heq
        apply Subtype.ext
        rw [← out_eq k₁.1, ← out_eq k₂.1]; apply qeq.mpr
        refine ⟨Z.mul_mem (Z.inv_mem z₁.2) z₂.2, g ^ n * (z₁.1⁻¹ * z₂.1) * (g ^ n)⁻¹, ?_, ?_⟩
        · have hv : g ^ n * (z₁.1⁻¹ * z₂.1) * (g ^ n)⁻¹ =
              (g ^ n * z₁.1 * (g ^ n)⁻¹)⁻¹ * (g ^ n * z₂.1 * (g ^ n)⁻¹) := by group
          rw [hv]; exact hm
        · change (g ^ n)⁻¹ * (g ^ n * (z₁.1⁻¹ * z₂.1) * (g ^ n)⁻¹) * ((g ^ n)⁻¹)⁻¹ = z₁.1⁻¹ * z₂.1
          group
      let θbar : Ksub →* (H₀ ⧸ Z.subgroupOf H₀) ⧸ P₀ := (mk' P₀).comp θ
      have hθbar_inj : Injective θbar := by
        intro k₁ k₂ heq
        have hmem : θ (k₁⁻¹ * k₂) ∈ P₀ := by rw [map_mul, map_inv]; exact qeq.mp heq
        let xP : P₀ := ⟨θ (k₁⁻¹ * k₂), hmem⟩
        have hpow1 : xP ^ Fintype.card Ksub = 1 := Subtype.ext (by
          change (θ (k₁⁻¹ * k₂)) ^ Fintype.card Ksub = 1; rw [← map_pow, pow_card_eq_one, map_one])
        have hx1 : xP = 1 := pZ_tf hP₀Z Fintype.card_pos hpow1; have hθ1 : θ k₁ = θ k₂ := by
          have h0 : θ (k₁⁻¹ * k₂) = 1 := congrArg Subtype.val hx1
          rw [map_mul, map_inv, inv_mul_eq_one] at h0; exact h0
        exact hθ_inj hθ1
      exact Fintype.card_le_of_injective θbar hθbar_inj
    have hcard_le : Fintype.card (Z ⧸ Ug (g ^ n)) ≤ B₀ * Fn.card := by
      have hfib : ∀ x ∈ Fn,
          (univ.filter (fun q : Z ⧸ Ug (g ^ n) => ψ q = x)).card ≤ Fintype.card Ksub := by
        intro x hx; rcases mem_image.mp hx with ⟨q₀, _, rfl⟩; let Sfib : Finset (Z ⧸ Ug (g ^ n)) :=
          univ.filter (fun q : Z ⧸ Ug (g ^ n) => ψ q = ψ q₀)
        let f : Sfib → Ksub := fun q => ⟨q₀⁻¹ * q.1, by
          have hq : ψ q.1 = ψ q₀ := (mem_filter.mp q.2).2
          revert hq
          exact inductionOn₂' q₀ q.1 fun z₀ z hz => by
            have hm : (z₀.1 * (g ^ n)⁻¹)⁻¹ * (z.1 * (g ^ n)⁻¹) ∈ H₀ := qeq.mp hz.symm
            refine (hcjH (z₀⁻¹ * z)).mpr ?_
            have hv : g ^ n * (z₀⁻¹ * z).1 * (g ^ n)⁻¹ =
                (z₀.1 * (g ^ n)⁻¹)⁻¹ * (z.1 * (g ^ n)⁻¹) := by
              change g ^ n * (z₀.1⁻¹ * z.1) * (g ^ n)⁻¹ = _; group
            rw [hv]; exact hm⟩
        have hfinj : Injective f := fun a b h =>
          Subtype.ext (mul_left_cancel (congrArg Subtype.val h))
        have hcle := Fintype.card_le_of_injective f hfinj; rwa [Fintype.card_coe] at hcle
      have hpart : Fintype.card (Z ⧸ Ug (g ^ n)) =
          ∑ x ∈ Fn, (univ.filter (fun q : Z ⧸ Ug (g ^ n) => ψ q = x)).card := by
        simpa [Fn] using (Finset.card_eq_sum_card_image ψ univ)
      calc Fintype.card (Z ⧸ Ug (g ^ n))
          = ∑ x ∈ Fn, (univ.filter (fun q : Z ⧸ Ug (g ^ n) => ψ q = x)).card := hpart
        _ ≤ ∑ _x ∈ Fn, B₀ := sum_le_sum fun x hx => le_trans (hfib x hx) hK_le
        _ = B₀ * Fn.card := by simp [mul_comm]
    refine ⟨Fn, hFnB, ?_⟩
    convert hcard_le
  have hint_all : ∀ g : G, ∀ k : ℕ, IntQ ((ρ g : Matrix (Fin d) (Fin d) ℚ).charpoly.coeff k) := by
    intro g; by_cases hd0 : d = 0
    · subst hd0; intro k
      have hcp : (ρ g : Matrix (Fin 0) (Fin 0) ℚ).charpoly = 1 := by simp [charpoly]
      rw [hcp, coeff_one]; by_cases hk0 : k = 0
      · rw [if_pos hk0]; exact int_one
      · rw [if_neg hk0]; exact int_zero
    · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0; rcases htree_bound g with ⟨L₁, hL₁, htb⟩
      refine cpoly_int (ρ g : Matrix (Fin d) (Fin d) ℚ) fun p hp => ?_
      let _ : Fact p.Prime := ⟨hp⟩; let V : ℕ := padicValNat p d.factorial
      let K : ℕ := (d + 1) * (B₀ + 1) * (V + 1); have hK_ge : 1 ≤ K := Nat.mul_pos
        (Nat.mul_pos (Nat.succ_pos d) (Nat.succ_pos B₀)) (Nat.succ_pos V)
      let C : ℕ := 2 * L₁ * d * K
      have hC_ge : 1 ≤ C := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hL₁) hd1) hK_ge
      rcases hgrowth C hC_ge with ⟨N, hN, hNbl⟩; let X : ℕ := K * N
      have hX_pos : 0 < X := Nat.mul_pos hK_ge hN; let t : ℕ := Nat.log 2 X + 1
      have hX_lt : X < 2 ^ t := Nat.lt_pow_succ_log_self (by omega) X
      have h2t_le : 2 ^ t ≤ 2 * X := by
        rw [pow_succ']; exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (Nat.ne_of_gt hX_pos))
      have ht_big : (d + 1 : ℤ) * (V : ℤ) < (2 ^ t : ℤ) := by
        have h1 : (d + 1) * V < X := by
          have h2 : (d + 1) * (V + 1) ≤ K := by
            dsimp only [K]
            calc (d + 1) * (V + 1) = (d + 1) * 1 * (V + 1) := by ring
              _ ≤ (d + 1) * (B₀ + 1) * (V + 1) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
          have h3 : K ≤ X := Nat.le_mul_of_pos_right K hN
          have h4 : (d + 1) * V < (d + 1) * (V + 1) := by nlinarith
          omega
        exact_mod_cast lt_trans h1 hX_lt
      refine ⟨t, ht_big, fun j hj htr_ne => ?_⟩
      have hjI : 1 ≤ j ∧ j ≤ d := Finset.mem_Icc.mp hj; let n : ℕ := j * 2 ^ t
      have hn1 : 1 ≤ n := Nat.mul_pos hjI.1 (Nat.two_pow_pos t)
      have hpow_eq : (ρ g : Matrix (Fin d) (Fin d) ℚ) ^ n = mat (g ^ n) := by
        rw [← Units.val_pow_eq_pow_val, ← map_pow]; rfl
      have hDn_tr : IntQ ((mg (g ^ n) : ℚ) * ((ρ g : Matrix (Fin d) (Fin d) ℚ) ^ n).trace) := by
        rw [hpow_eq]; change IntQ ((mg (g ^ n) : ℚ) * ∑ i : Fin d, mat (g ^ n) i i); rw [mul_sum]
        refine int_sum univ _ fun i _ => ?_
        have hmg_ne : (mg (g ^ n) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hmgP (g ^ n)))
        dsimp only [mat]; rw [← mul_assoc, mul_inv_cancel₀ hmg_ne, one_mul]
        exact isIntRat_intCast _
      let en : ℕ := padicValNat p (mg (g ^ n))
      have hv_tr : -(en : ℤ) ≤ padicValRat p (((ρ g : Matrix (Fin d) (Fin d) ℚ) ^ n).trace) := by
        have hmg_ne : (mg (g ^ n) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hmgP (g ^ n)))
        have h0 : 0 ≤ padicValRat p
            ((mg (g ^ n) : ℚ) * ((ρ g : Matrix (Fin d) (Fin d) ℚ) ^ n).trace) :=
          padicValRat_nonneg_of_isIntRat p hDn_tr
        rw [padicValRat.mul hmg_ne (show ((ρ g : Matrix (Fin d) (Fin d) ℚ) ^ n).trace ≠ 0
          from htr_ne), padicValRat.of_nat] at h0
        change -(padicValNat p (mg (g ^ n)) : ℤ) ≤ _; linarith
      rcases htb n hn1 with ⟨Fn, hFn_w, hFnC⟩; have hrad : L₁ * n ≤ C * N := by
        calc L₁ * n = L₁ * (j * 2 ^ t) := rfl
          _ ≤ L₁ * (d * (2 * X)) := Nat.mul_le_mul_left L₁ (Nat.mul_le_mul hjI.2 h2t_le)
          _ = C * N := by dsimp only [C, X]; ring
      have hFn_lt : Fn.card < 2 ^ N := hNbl Fn fun x hx => by
        rcases hFn_w x hx with ⟨w, hw, hlen, hxeq⟩; exact ⟨w, hw, le_trans hlen hrad, hxeq⟩
      have h2eL : 2 ^ en < 2 ^ (B₀ + N) := by
        have h2p : 2 ^ en ≤ p ^ en := Nat.pow_le_pow_left hp.two_le en
        have hpdvd : p ^ en ≤ mg (g ^ n) := Nat.le_of_dvd (hmgP (g ^ n)) pow_padicValNat_dvd
        have hB2 : B₀ ≤ 2 ^ B₀ := le_of_lt (Nat.lt_two_pow_self)
        calc 2 ^ en ≤ p ^ en := h2p
          _ ≤ mg (g ^ n) := hpdvd
          _ ≤ B₀ * Fn.card := hFnC
          _ < B₀ * 2 ^ N := Nat.mul_lt_mul_of_pos_left hFn_lt hB0p
          _ ≤ 2 ^ B₀ * 2 ^ N := Nat.mul_le_mul_right _ hB2
          _ = 2 ^ (B₀ + N) := (pow_add 2 B₀ N).symm
      have hen_lt : en < B₀ + N := (Nat.pow_lt_pow_iff_right (by omega)).mp h2eL
      have hen_le : en ≤ (B₀ + 1) * N := by
        have : B₀ + N ≤ B₀ * N + N := Nat.add_le_add_right (Nat.le_mul_of_pos_right B₀ hN) N
        rw [← Nat.add_one_mul] at this; omega
      have hmnL : (d + 1) * en ≤ 2 ^ t := by
        have h1 : (d + 1) * en ≤ (d + 1) * ((B₀ + 1) * N) := Nat.mul_le_mul_left (d + 1) hen_le
        have h2 : (d + 1) * ((B₀ + 1) * N) ≤ X := by
          dsimp only [X, K]
          calc (d + 1) * ((B₀ + 1) * N) = (d + 1) * (B₀ + 1) * 1 * N := by ring
            _ ≤ (d + 1) * (B₀ + 1) * (V + 1) * N :=
              Nat.mul_le_mul_right N (Nat.mul_le_mul_left _ (Nat.succ_pos V))
        exact le_trans (le_trans h1 h2) (le_of_lt hX_lt)
      have hmnZ : -(2 ^ t : ℤ) ≤ -((d + 1 : ℤ) * (en : ℤ)) := by
        have : (d + 1 : ℤ) * (en : ℤ) ≤ (2 ^ t : ℤ) := by exact_mod_cast hmnL
        omega
      have hmul_v : -((d + 1 : ℤ) * (en : ℤ)) ≤
          (d + 1 : ℤ) * padicValRat p (((ρ g : Matrix (Fin d) (Fin d) ℚ) ^ n).trace) := by
        have := mul_le_mul_of_nonneg_left hv_tr (show (0 : ℤ) ≤ (d + 1 : ℤ) by omega); linarith
      exact le_trans hmnZ hmul_v
  let Tfin : Finset G := hTfin.toFinset; let Tsym : Finset G := Tfin ∪ Tfin.image Inv.inv
  have hTsg : ∀ g : G, ∃ w : List G, (∀ t ∈ w, t ∈ Tsym) ∧ w.prod = g := fun g => by
    rcases s_wd hTgen g with ⟨w, hw, hprod⟩; refine ⟨w, fun t ht => ?_, hprod⟩
    rcases hw t ht with h | h
    · exact mem_union_left _ (hTfin.mem_toFinset.mpr h)
    · exact mem_union_right _ (mem_image.mpr ⟨t⁻¹, hTfin.mem_toFinset.mpr h, inv_inv t⟩)
  rcases bs_lat Tsym hTsg d ρ hint_all with ⟨L, hL, hL_inv⟩
  rcases lat_den hL with ⟨ML, hMLp, hMLi⟩
  rcases hL.2 with ⟨DL, hDLp, hDLm⟩; let MT : ℕ := ∏ t ∈ Tsym, mg t
  have hMTp : 0 < MT := prod_pos fun t _ => hmgP t; let scale : ℕ := MT * ML
  have hscP : 0 < scale := Nat.mul_pos hMTp hMLp
  let Z₁ : Subgroup G :=
    { carrier := {x | ∃ hx : x ∈ Z, ∃ v ∈ L, ι ⟨x, hx⟩ = (scale : ℚ) • v},
      one_mem' := ⟨Z.one_mem, 0, L.zero_mem, by rw [smul_zero]; exact hι_one⟩,
      mul_mem' := fun {x y} ⟨hx, vx, hvx, hex⟩ ⟨hy, vy, hvy, hey⟩ =>
        ⟨Z.mul_mem hx hy, vx + vy, L.add_mem hvx hvy, by
          change ι (⟨x, hx⟩ * ⟨y, hy⟩) = _; rw [hι_mul, hex, hey, smul_add]⟩,
      inv_mem' := fun {x} ⟨hx, vx, hvx, hex⟩ => ⟨Z.inv_mem hx, -vx, L.neg_mem hvx, by
          have h0 : ι (⟨x, hx⟩ * ⟨x, hx⟩⁻¹) = 0 := by rw [mul_inv_cancel, hι_one]
          rw [hι_mul] at h0; change ι (⟨x, hx⟩⁻¹) = _
          rw [eq_neg_of_add_eq_zero_right h0, hex, smul_neg]⟩ }
  have hZ₁_le : Z₁ ≤ Z := fun _ ⟨hx, _⟩ => hx
  have hZ1t : ∀ t ∈ Tsym, ∀ x ∈ Z₁, t * x * t⁻¹ ∈ Z₁ := by
    intro t ht x hxZ₁; rcases hxZ₁ with ⟨hx, v, hv, hex⟩
    have hdvd : mg t ∣ MT := dvd_prod_of_mem mg ht; rcases hdvd with ⟨q, hq⟩
    have hqint : ∀ i : Fin d, IntQ (((q * ML : ℕ) : ℚ) * v i) := fun i => by
      rw [Nat.cast_mul, mul_assoc]; exact i_ml ⟨(q : ℤ), by simp⟩ (hMLi v hv i)
    rcases hιsurj (fun i => ((q * ML : ℕ) : ℚ) * v i) hqint with ⟨w, hw⟩
    have hxw : (⟨x, hx⟩ : Z) = w ^ mg t := hι_inj (by
      rw [hex, hι_pow, hw]; ext i
      simp only [Pi.smul_apply, smul_eq_mul, scale, hq]
      push_cast; ring)
    have hcjZ : t * x * t⁻¹ ∈ Z := by
      have hx_eq : x = w.1 ^ mg t := by
        simpa [SubmonoidClass.coe_pow] using congrArg Subtype.val hxw
      rw [hx_eq]; exact hmgc t w
    refine ⟨hcjZ, (mat t).mulVec v, hL_inv t v hv, ?_⟩
    have h0 : ι (⟨x, hx⟩ : Z) = (scale : ℚ) • v := hex
    have hconjZ1 : t * x ^ 1 * t⁻¹ ∈ Z := by simpa using hcjZ
    have h1 := hmsp t ⟨x, hx⟩ 1 Nat.one_pos hconjZ1
    have hsub : (⟨t * x * t⁻¹, hcjZ⟩ : Z) = ⟨t * x ^ 1 * t⁻¹, hconjZ1⟩ := Subtype.ext (by simp)
    rw [hsub]
    have h2 : ι ⟨t * x ^ 1 * t⁻¹, hconjZ1⟩ = (mat t).mulVec (ι ⟨x, hx⟩) := by simpa using h1.symm
    rw [h2, h0, mulVec_smul]
  have hZ₁_norm : Z₁.Normal := by
    refine ⟨fun x hx g => ?_⟩
    rcases hTsg g with ⟨w, hw, rfl⟩
    induction w with
    | nil => simpa using hx
    | cons t ws ihw =>
      have hv : (t :: ws).prod * x * ((t :: ws).prod)⁻¹ =
          t * (ws.prod * x * ws.prod⁻¹) * t⁻¹ := by rw [List.prod_cons]; group
      rw [hv]; exact hZ1t t (hw t List.mem_cons_self) _ (ihw fun s hs =>
        hw s (List.mem_cons_of_mem t hs))
  let N₀ : ℕ := scale * DL; have hN₀_pos : 0 < N₀ := Nat.mul_pos hscP hDLp
  have hpow_mem : ∀ z : Z, z ^ N₀ ∈ Z₁.subgroupOf Z := by
    intro z
    refine ⟨(z ^ N₀).2, (DL : ℚ) • ι z, lat_int hDLm (ι z) (fun i => isIntRat_intCast _), ?_⟩
    change ι (z ^ N₀) = (scale : ℚ) • (DL : ℚ) • ι z; rw [hι_pow, smul_smul]; simp [N₀]
  have hZ₁_fin : Finite (Z ⧸ Z₁.subgroupOf Z) := by
    have hN₀_z : (N₀ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN₀_pos)
    have hN₀_pos_z : (0 : ℤ) < (N₀ : ℤ) := Nat.cast_pos.mpr hN₀_pos
    let modMap : Z ⧸ Z₁.subgroupOf Z → (Fin d → Fin N₀) := fun q =>
      fun i => ⟨(bZ.repr (ofMul (out q : Z)) i % (N₀ : ℤ)).toNat, by
        have hlt : bZ.repr (ofMul (out q : Z)) i % (N₀ : ℤ) < (N₀ : ℤ) :=
          Int.emod_lt_of_pos _ hN₀_pos_z
        have hnn : 0 ≤ bZ.repr (ofMul (out q : Z)) i % (N₀ : ℤ) := Int.emod_nonneg _ hN₀_z
        omega⟩
    refine Finite.of_injective modMap fun q₁ q₂ heq => ?_
    let z₁ : Z := out q₁; let z₂ : Z := out q₂
    have hdiv : ∀ i : Fin d, ∃ c : ℤ, bZ.repr (ofMul (z₁⁻¹ * z₂)) i = (N₀ : ℤ) * c := by
      intro i; have hmi : (bZ.repr (ofMul z₁) i % (N₀ : ℤ)).toNat =
          (bZ.repr (ofMul z₂) i % (N₀ : ℤ)).toNat := congrArg Fin.val (congrFun heq i)
      have hnn₁ := Int.emod_nonneg (bZ.repr (ofMul z₁) i) hN₀_z
      have hnn₂ := Int.emod_nonneg (bZ.repr (ofMul z₂) i) hN₀_z
      have hmod_eq : bZ.repr (ofMul z₁) i % (N₀ : ℤ) = bZ.repr (ofMul z₂) i % (N₀ : ℤ) := by
        rw [← Int.toNat_of_nonneg hnn₁, ← Int.toNat_of_nonneg hnn₂, hmi]
      have hrep : bZ.repr (ofMul (z₁⁻¹ * z₂)) i = bZ.repr (ofMul z₂) i - bZ.repr (ofMul z₁) i := by
        change bZ.repr (-ofMul z₁ + ofMul z₂) i = _
        simp [map_add, map_neg, sub_eq_add_neg, add_comm]
      rw [hrep]; exact Int.dvd_of_emod_eq_zero (by
        rw [Int.sub_emod, hmod_eq, sub_self, Int.zero_emod])
    choose fc hfc using hdiv
    let u : Z := toMul (∑ i : Fin d, fc i • bZ i); have hequ : z₁⁻¹ * z₂ = u ^ N₀ := hι_inj (by
      rw [hι_pow]; ext i
      have hci : bZ.repr (ofMul u) i = fc i := by
        simp [u, map_sum, map_smul, bZ.repr_self, Finsupp.single_apply]
      change ((bZ.repr (ofMul (z₁⁻¹ * z₂)) i : ℤ) : ℚ) = (N₀ : ℚ) * ((bZ.repr (ofMul u) i : ℤ) : ℚ)
      rw [hfc i, hci, Int.cast_mul, Int.cast_natCast])
    rw [← out_eq q₁, ← out_eq q₂]; apply qeq.mpr
    change z₁⁻¹ * z₂ ∈ Z₁.subgroupOf Z; rw [hequ]; exact hpow_mem u
  exact ⟨Z₁, hZ₁_le, hZ₁_norm, hZ₁_fin⟩

private theorem isCommensurated_of_finite_index {G : Type*} [Group G] {H H₀ : Subgroup G}
    (hle : H₀ ≤ H) (hfin : Finite (H ⧸ H₀.subgroupOf H)) (_ : IsPolycyclicByFinite H)
    (hcomm : IsCommensurated H) : IsCommensurated H₀ := fun g => by
  have hc : IsCommensurable H₀ H := ⟨Finite.of_surjective (fun _ : Unit => mk 1) fun q =>
    inductionOn' q fun a => ⟨(), qeq.mpr ⟨by simp, hle (by simp)⟩⟩,
    inf_comm H₀ H ▸ f_sinf H H₀ hfin⟩
  exact cm_tr hc (cm_tr (hcomm g) (cm_cj H H₀ g (cm_sy hc)))

private theorem cfib_le {G : Type*} [Group G] {H H₀ : Subgroup G}
    [DecidableEq (G ⧸ H)] (hle : H₀ ≤ H) (hfin : Finite (H ⧸ H₀.subgroupOf H))
    (F : Finset (G ⧸ H₀)) :
    let π : G ⧸ H₀ → G ⧸ H := fun q => liftOn' q (fun g => (mk g : G ⧸ H))
        (fun _ _ h => qeq.mpr (hle (lr_m h)))
    F.card ≤ @Fintype.card (H ⧸ H₀.subgroupOf H) (Fintype.ofFinite _) * (F.image π).card := by
  intro π; let _ : Fintype (H ⧸ H₀.subgroupOf H) := Fintype.ofFinite _; have hfib : ∀ y ∈ F.image π,
      (F.filter (fun x => π x = y)).card ≤ Fintype.card (H ⧸ H₀.subgroupOf H) := by
    intro y hy; rcases mem_image.mp hy with ⟨x₀, _, rfl⟩; let g₀ : G := out x₀
    have hg₀ : (mk g₀ : G ⧸ H₀) = x₀ := out_eq x₀
    let Sfib : Finset (G ⧸ H₀) := F.filter (fun x => π x = π x₀)
    let f : Sfib → H ⧸ H₀.subgroupOf H := fun x => mk ⟨g₀⁻¹ * out x.1, by
        have hox : (mk (out x.1) : G ⧸ H₀) = x.1 := out_eq x.1
        have heq : π (mk (out x.1)) = π (mk g₀) := by rw [hox, hg₀]; exact (mem_filter.mp x.2).2
        exact qeq.mp heq.symm⟩
    have hfinj : Injective f := by
      intro a b hab; have h1 : f a = f b := hab
      have hm : (g₀⁻¹ * out a.1)⁻¹ * (g₀⁻¹ * out b.1) ∈ H₀ :=
        show (⟨g₀⁻¹ * out a.1, _⟩ : H)⁻¹ * ⟨g₀⁻¹ * out b.1, _⟩ ∈ H₀.subgroupOf H from qeq.mp h1
      have hm' : (out a.1)⁻¹ * out b.1 ∈ H₀ := by
        have hv : (out a.1)⁻¹ * out b.1 = (g₀⁻¹ * out a.1)⁻¹ * (g₀⁻¹ * out b.1) := by group
        rw [hv]; exact hm
      apply Subtype.ext
      have ha : (mk (out a.1) : G ⧸ H₀) = a.1 := out_eq a.1
      have hb : (mk (out b.1) : G ⧸ H₀) = b.1 := out_eq b.1; rw [← ha, ← hb]; exact qeq.mpr hm'
    have hcle := Fintype.card_le_of_injective f hfinj; rwa [Fintype.card_coe] at hcle
  calc F.card = ∑ y ∈ F.image π, (F.filter (fun x => π x = y)).card :=
        Finset.card_eq_sum_card_image π F
    _ ≤ ∑ _y ∈ F.image π, Fintype.card (H ⧸ H₀.subgroupOf H) := sum_le_sum hfib
    _ = Fintype.card (H ⧸ H₀.subgroupOf H) * (F.image π).card := by simp [mul_comm]

private theorem hasSubexponentialCosetGrowth_of_finite_index {G : Type*} [Group G]
    {H H₀ : Subgroup G} {T : Set G} (hle : H₀ ≤ H) (hfin : Finite (H ⧸ H₀.subgroupOf H))
    (hgrowth : HasSubexponentialCosetGrowth H T) : HasSubexponentialCosetGrowth H₀ T := by
  intro C hC; let _ : Fintype (H ⧸ H₀.subgroupOf H) := Fintype.ofFinite _
  let I : ℕ := Fintype.card (H ⧸ H₀.subgroupOf H); have hI_pos : 0 < I := Fintype.card_pos
  rcases hgrowth (C * (I + 1)) (Nat.mul_pos hC (Nat.succ_pos I)) with ⟨n₀, hn₀, hball⟩
  refine ⟨(I + 1) * n₀, Nat.mul_pos (Nat.succ_pos I) hn₀, fun F hF => ?_⟩
  let π : G ⧸ H₀ → G ⧸ H := fun q => liftOn' q (fun g => (mk g : G ⧸ H))
      (fun _ _ h => qeq.mpr (hle (lr_m h)))
  have hle_card : F.card ≤ I * (F.image π).card := cfib_le hle hfin F
  have him_lt : (F.image π).card < 2 ^ n₀ := hball (F.image π) fun y hy => by
    rcases mem_image.mp hy with ⟨x, hx, rfl⟩; rcases hF x hx with ⟨w, hw, hlen, rfl⟩
    exact ⟨w, hw, by rw [mul_assoc]; exact hlen, rfl⟩
  have hI2 : I ≤ 2 ^ I := le_of_lt Nat.lt_two_pow_self; have hexp : I + n₀ ≤ (I + 1) * n₀ := by
    rw [Nat.add_one_mul]; exact Nat.add_le_add_right (Nat.le_mul_of_pos_right I hn₀) n₀
  calc F.card ≤ I * (F.image π).card := hle_card
    _ < I * 2 ^ n₀ := Nat.mul_lt_mul_of_pos_left him_lt hI_pos
    _ ≤ 2 ^ I * 2 ^ n₀ := Nat.mul_le_mul_right _ hI2
    _ = 2 ^ (I + n₀) := (pow_add 2 I n₀).symm
    _ ≤ 2 ^ ((I + 1) * n₀) := Nat.pow_le_pow_right (by omega) hexp

private theorem hasSubexponentialCosetGrowth_quotient {G : Type*} [Group G]
    {H N : Subgroup G} {T : Set G} [N.Normal] (hNle : N ≤ H)
    (hgrowth : HasSubexponentialCosetGrowth H T) :
    HasSubexponentialCosetGrowth (H.map (mk' N)) ((mk' N) '' T) := by
  intro C hC; rcases hgrowth C hC with ⟨n, hn, hball⟩; let π : G →* G ⧸ N := mk' N
  let Hbar : Subgroup (G ⧸ N) := H.map π; let liftCos : (G ⧸ N) ⧸ Hbar → G ⧸ H := fun q => liftOn' q
      (fun x => liftOn' x (fun g => (mk g : G ⧸ H)) (fun _ _ h => qeq.mpr (hNle (lr_m h))))
      (fun x y h => inductionOn₂' x y (fun a b hab => by
        rcases lr_m (H := Hbar) hab with ⟨u, hu, hue⟩
        have hrel : u⁻¹ * (a⁻¹ * b) ∈ N := qeq.mp hue; apply qeq.mpr
        have hv : a⁻¹ * b = u * (u⁻¹ * (a⁻¹ * b)) := by group
        rw [hv]; exact H.mul_mem hu (hNle hrel)) h)
  have hlift_inj : Injective liftCos := fun q₁ q₂ hq => inductionOn₂' q₁ q₂ (fun x y hxy =>
      inductionOn₂' x y (fun a b hab => qeq.mpr ⟨a⁻¹ * b, qeq.mp hab, map_mul π a⁻¹ b ▸ by
          change π a⁻¹ * π b = (π a)⁻¹ * π b; rw [map_inv]⟩) hxy) hq
  let _ : DecidableEq (G ⧸ H) := Classical.decEq (G ⧸ H); refine ⟨n, hn, fun F hF => ?_⟩
  have hcard : (F.image liftCos).card = F.card := Finset.card_image_of_injective F hlift_inj
  rw [← hcard]; refine hball (F.image liftCos) fun y hy => ?_
  rcases mem_image.mp hy with ⟨x, hx, rfl⟩; rcases hF x hx with ⟨wbar, hwbar, hlen, rfl⟩
  have hlift_list : ∀ wb : List (G ⧸ N), (∀ s ∈ wb, s ∈ π '' T ∨ s⁻¹ ∈ π '' T) →
      ∃ w : List G, (∀ t ∈ w, t ∈ T ∨ t⁻¹ ∈ T) ∧ w.length = wb.length ∧ π w.prod = wb.prod := by
    intro wb
    induction wb with
    | nil => intro _; exact ⟨[], fun _ h => False.elim (List.not_mem_nil h), rfl, map_one π⟩
    | cons s sb ih =>
      intro hs; rcases ih (fun r hr => hs r (List.mem_cons_of_mem s hr)) with ⟨w, hw, hwl, hwp⟩
      rcases hs s List.mem_cons_self with ⟨t, ht, rfl⟩ | ⟨t, ht, hte⟩
      · refine ⟨t :: w, fun r hr => ?_, by simp [hwl], by simp [map_mul, hwp]⟩
        rcases List.mem_cons.mp hr with rfl | h
        · exact Or.inl ht
        · exact hw r h
      · have hs_eq : π t⁻¹ = s := by rw [map_inv, hte, inv_inv]
        refine ⟨t⁻¹ :: w, fun r hr => ?_, by simp [hwl], by simp [map_mul, hs_eq, hwp]⟩
        rcases List.mem_cons.mp hr with rfl | h
        · exact Or.inr (by simpa using ht)
        · exact hw r h
  rcases hlift_list wbar hwbar with ⟨w, hw, hwl, hwp⟩; refine ⟨w, hw, hwl ▸ hlen, ?_⟩
  rw [← hwp]; rfl

private theorem isCommensurated_quotient {G : Type*} [Group G] {H N : Subgroup G}
    [N.Normal] (hHpoly : IsPolycyclicByFinite H) (hcomm : IsCommensurated H) :
    IsCommensurated (H.map (mk' N)) := by
  let π : G →* G ⧸ N := mk' N; let Hbar : Subgroup (G ⧸ N) := H.map π
  have hHbar_poly : IsPolycyclicByFinite Hbar := by
    have hsurj : Surjective (show H ⧸ N.subgroupOf H →* Hbar from lift (N.subgroupOf H)
            { toFun := fun x => ⟨π x.1, x.1, x.2, rfl⟩
              map_one' := Subtype.ext (map_one π)
              map_mul' := fun a b => Subtype.ext (map_mul π a.1 b.1) }
            (fun x hx => Subtype.ext ((eq_one_iff x.1).mpr hx))) := by
      rintro ⟨_, g, hg, rfl⟩; exact ⟨mk ⟨g, hg⟩, rfl⟩
    have hinj : Injective (show H ⧸ N.subgroupOf H →* Hbar from lift (N.subgroupOf H)
            { toFun := fun x => ⟨π x.1, x.1, x.2, rfl⟩
              map_one' := Subtype.ext (map_one π)
              map_mul' := fun a b => Subtype.ext (map_mul π a.1 b.1) }
            (fun x hx => Subtype.ext ((eq_one_iff x.1).mpr hx))) := by
      intro q₁ q₂ hq; refine inductionOn₂' q₁ q₂ (fun a b hab => ?_) hq
      have hrel : a.1⁻¹ * b.1 ∈ N := qeq.mp (congrArg Subtype.val hab); exact qeq.mpr hrel
    exact pbf_cg (ofBijective _ ⟨hinj, hsurj⟩) (pbf_qt hHpoly (N.subgroupOf H))
  intro gbar; refine inductionOn' gbar fun g => ?_
  let Hg : Subgroup G := H.map (conj g).toMonoidHom
  let Hbarg : Subgroup (G ⧸ N) := Hbar.map (conj (π g)).toMonoidHom
  let _ : Finite (H ⧸ (H ⊓ Hg).subgroupOf H) := (hcomm g).1
  have hsurj : Surjective (fun q : H ⧸ (H ⊓ Hg).subgroupOf H => liftOn' q
          (fun x => (mk ⟨π x.1, x.1, x.2, rfl⟩ : Hbar ⧸ (Hbar ⊓ Hbarg).subgroupOf Hbar))
          (fun a b h => by
            rcases lr_s h with ⟨hH, u, hu, hue⟩; apply qeq.mpr
            refine ⟨⟨a.1⁻¹ * b.1, hH,
                by change π (a.1⁻¹ * b.1) = (π a.1)⁻¹ * π b.1; simp⟩,
              π u, ⟨u, hu, rfl⟩, ?_⟩
            change π g * π u * (π g)⁻¹ = (π a.1)⁻¹ * π b.1
            have hue' : g * u * g⁻¹ = a.1⁻¹ * b.1 := hue
            rw [← map_inv, ← map_mul, ← map_mul, hue', map_mul, map_inv])) := by
    intro q; refine inductionOn' q fun y => ?_
    rcases y.2 with ⟨x, hx, hxy⟩; refine ⟨mk ⟨x, hx⟩, ?_⟩
    change (mk (⟨π x, x, hx, rfl⟩ : Hbar) : Hbar ⧸ (Hbar ⊓ Hbarg).subgroupOf Hbar) = mk y
    exact congrArg mk (Subtype.ext hxy)
  exact comm_lfin Hbar hHbar_poly (π g) (Finite.of_surjective _ hsurj)

/-- Subexponential commensurator normalization theorem: if `G` is generated by a finite set `T`,
`H ≤ G` is a commensurated polycyclic-by-finite subgroup, and `G ⧸ H` has subexponential ball
growth with respect to `T`, then `H` contains a finite-index subgroup `H' ≤ H` that is normal in
`G`. -/
theorem commensurated_polycyclicByFinite_virtually_normal.{u} {G : Type u} [Group G]
    (H : Subgroup G) (T : Set G) (hTfin : T.Finite) (hTgen : closure T = ⊤)
    (hHpoly : IsPolycyclicByFinite H) (hHcomm : IsCommensurated H)
    (hgrowth : HasSubexponentialCosetGrowth H T) :
    ∃ H' : Subgroup G, H' ≤ H ∧ H'.Normal ∧ Finite (H ⧸ H'.subgroupOf H) := by
  have hmain : ∀ (h : ℕ) {G : Type u} [Group G] (H : Subgroup G) (T : Set G),
      T.Finite → closure T = ⊤ → HasHirschLength H h →
      IsCommensurated H → HasSubexponentialCosetGrowth H T →
      ∃ H' : Subgroup G, H' ≤ H ∧ H'.Normal ∧ Finite (H ⧸ H'.subgroupOf H) := by
    intro h
    induction h using Nat.strong_induction_on with
    | h h ih =>
      intro G _ H T hTfin hTgen hHh hHcomm hgrowth
      have hHpoly : IsPolycyclicByFinite H := pbf_of_hl hHh
      rcases pZ_core hHpoly with ⟨P, _, hPfin, hPZ⟩; let _ : Finite (H ⧸ P) := hPfin
      let H₀ : Subgroup G := P.map H.subtype
      have hH₀_le : H₀ ≤ H := by rintro _ ⟨x, _, rfl⟩; exact x.2
      have hH₀_sub : H₀.subgroupOf H = P := by
        ext x
        exact ⟨fun ⟨_, hy, hye⟩ => (show _ = x from Subtype.ext hye) ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
      have hH₀_fin : Finite (H ⧸ H₀.subgroupOf H) := hH₀_sub.symm ▸ hPfin
      let _ : Finite (H ⧸ H₀.subgroupOf H) := hH₀_fin
      let eP : P ≃* H₀ := equivMapOfInjective P H.subtype Subtype.val_injective
      have hH₀Z : PlZ H₀ := pZ_eqv eP hPZ; rcases hl_sub hHh P with ⟨hP, _, hPh, _⟩
      have hPh_eq : hP = h := hl_uq (hl_fin P hPh) hHh
      have hH₀h : HasHirschLength H₀ h := hl_cg eP (hPh_eq ▸ hPh)
      have hH0p : IsPolycyclicByFinite H₀ := pbf_of_hl hH₀h; by_cases hh0 : h = 0
      · have _ : Finite H₀ := (hl_zero hH₀h).mp hh0; let _ : Fintype H₀ := Fintype.ofFinite H₀
        have hH₀_bot : H₀ = ⊥ := by
          rw [eq_bot_iff]; intro x hx
          have h1 : (⟨x, hx⟩ : H₀) = 1 := pZ_tf hH₀Z Fintype.card_pos pow_card_eq_one
          exact mem_bot.mpr (congrArg Subtype.val h1)
        refine ⟨H₀, hH₀_le, ?_, hH₀_fin⟩
        rw [hH₀_bot]; infer_instance
      · have hH₀_nt : Nontrivial H₀ := by
          by_contra hnot; rw [not_nontrivial_iff_subsingleton] at hnot
          exact hh0 ((hl_zero hH₀h).mpr Finite.of_subsingleton)
        have hH₀_comm : IsCommensurated H₀ :=
          isCommensurated_of_finite_index hH₀_le hH₀_fin hHpoly hHcomm
        have hH₀_gr : HasSubexponentialCosetGrowth H₀ T :=
          hasSubexponentialCosetGrowth_of_finite_index hH₀_le hH₀_fin hgrowth
        rcases ex_cab H₀ hH₀Z hH0p hH₀_nt hH₀_comm with
          ⟨Z, hZ_le, hZ_ne, hZ_norm, hZ_ab, hZ_tf, hZ_comm⟩
        rcases norm_ab H₀ Z T hTfin hTgen hH0p hZ_le hZ_norm hZ_ab hZ_tf hZ_comm hH₀_gr with
          ⟨Z₁, hZ₁_le, hZ₁_norm, hZ₁_fin⟩
        let _ : Z₁.Normal := hZ₁_norm; let _ : Finite (Z ⧸ Z₁.subgroupOf Z) := hZ₁_fin
        have hZ₁_le_H₀ : Z₁ ≤ H₀ := le_trans hZ₁_le hZ_le; let Z₁H : Subgroup H₀ := Z₁.subgroupOf H₀
        have _ : Z₁H.Normal := ⟨fun x hx g => hZ₁_norm.conj_mem x.1 hx g.1⟩
        rcases hl_sub hH₀h Z₁H with ⟨h₁, _, h₁h, _⟩; have hh₁_pos : 0 < h₁ := by
          by_contra h0; have hh₁0 : h₁ = 0 := by omega
          have hZ₁H_fin : Finite Z₁H := (hl_zero h₁h).mp hh₁0
          have hZ₁_fin' : Finite (Z₁.subgroupOf Z) := Finite.of_injective
            (fun x : Z₁.subgroupOf Z => (⟨⟨x.1.1, hZ_le x.1.2⟩, x.2⟩ : Z₁H))
            (fun a b hab => Subtype.ext (Subtype.ext (congrArg (fun t : Z₁H => t.1.1) hab)))
          let _ : Finite (Z₁.subgroupOf Z) := hZ₁_fin'
          have _ : Finite ((Z₁.subgroupOf Z) ⧸ (⊥ : Subgroup Z).subgroupOf (Z₁.subgroupOf Z)) :=
            Finite.of_surjective (fun x : Z₁.subgroupOf Z => mk x)
              (fun q => inductionOn' q fun x => ⟨x, rfl⟩)
          have hZbot_fin : Finite (Z ⧸ (⊥ : Subgroup Z)) :=
            f_twr (G := Z) (A := ⊥) (B := Z₁.subgroupOf Z) bot_le
          have _ : Finite Z := Finite.of_injective (fun z : Z => (mk z : Z ⧸ (⊥ : Subgroup Z)))
            (fun a b hab => by
              have h1 : a⁻¹ * b = 1 := mem_bot.mp (qeq.mp hab); exact inv_mul_eq_one.mp h1)
          let _ : Fintype Z := Fintype.ofFinite Z; apply hZ_ne
          rw [eq_bot_iff]; intro z hz
          have hpow : (⟨z, hz⟩ : Z) ^ Fintype.card Z = 1 := pow_card_eq_one
          have hpow' : z ^ Fintype.card Z = 1 := by
            have h1 := congrArg Subtype.val hpow; rwa [SubmonoidClass.coe_pow] at h1
          exact mem_bot.mpr (hZ_tf z hz (Fintype.card Z) Fintype.card_pos hpow')
        rcases hl_pbf (pbf_qt hH0p Z₁H) with ⟨h₂, h₂h⟩
        have hsum : h = h₁ + h₂ := hl_add Z₁H hH₀h h₁h h₂h; let π : G →* G ⧸ Z₁ := mk' Z₁
        let Hbar : Subgroup (G ⧸ Z₁) := H₀.map π
        let fQ : H₀ ⧸ Z₁H →* Hbar := lift Z₁H
          { toFun := fun x => ⟨π x.1, x.1, x.2, rfl⟩
            map_one' := Subtype.ext (map_one π)
            map_mul' := fun a b => Subtype.ext (map_mul π a.1 b.1) }
          (fun x hx => Subtype.ext ((eq_one_iff x.1).mpr hx))
        let eQ : (H₀ ⧸ Z₁H) ≃* Hbar := ofBijective fQ
          ⟨fun q₁ q₂ hq => inductionOn₂' q₁ q₂ (fun a b hab => by
            have h1 : (mk a.1 : G ⧸ Z₁) = mk b.1 := congrArg Subtype.val hab
            exact qeq.mpr ((@QuotientGroup.eq G _ Z₁ a.1 b.1).mp h1)) hq,
           fun ⟨_, g, hg, rfl⟩ => ⟨mk ⟨g, hg⟩, rfl⟩⟩
        have hHbar_h : HasHirschLength Hbar h₂ := hl_cg eQ h₂h; let Tbar : Set (G ⧸ Z₁) := π '' T
        have hTbar_gen : closure Tbar = ⊤ := by
          rw [eq_top_iff]; intro q _; refine inductionOn' q fun g => ?_
          have hg : g ∈ closure T := hTgen ▸ mem_top g
          exact closure_induction (p := fun g _ => π g ∈ closure Tbar)
            (fun t ht => subset_closure ⟨t, ht, rfl⟩)
            (by rw [map_one]; exact Subgroup.one_mem _)
            (fun _ _ _ _ h₁ h₂ => by rw [map_mul]; exact Subgroup.mul_mem _ h₁ h₂)
            (fun _ _ h₁ => by rw [map_inv]; exact Subgroup.inv_mem _ h₁) hg
        rcases ih h₂ (by omega) Hbar Tbar (hTfin.image π) hTbar_gen hHbar_h
          (isCommensurated_quotient hH0p hH₀_comm)
          (hasSubexponentialCosetGrowth_quotient hZ₁_le_H₀ hH₀_gr) with
          ⟨K', hK'_le, hK'_norm, hK'_fin⟩
        let _ : K'.Normal := hK'_norm; let _ : Finite (Hbar ⧸ K'.subgroupOf Hbar) := hK'_fin
        let H' : Subgroup G := K'.comap π; have hH'_le_H₀ : H' ≤ H₀ := by
          intro g hg; rcases hK'_le hg with ⟨y, hy, hye⟩; have hrel : y⁻¹ * g ∈ Z₁ := qeq.mp hye
          have hv : g = y * (y⁻¹ * g) := by group
          rw [hv]; exact H₀.mul_mem hy (hZ₁_le_H₀ hrel)
        have hH'_norm : H'.Normal := ⟨fun x hx g => by
          change π (g * x * g⁻¹) ∈ K'; rw [map_mul, map_mul, map_inv]
          exact hK'_norm.conj_mem (π x) hx (π g)⟩
        have _ : Finite (H₀ ⧸ H'.subgroupOf H₀) := Finite.of_injective
          (fun q : H₀ ⧸ H'.subgroupOf H₀ => liftOn' q (fun x => (mk ⟨π x.1, x.1, x.2, rfl⟩ :
                Hbar ⧸ K'.subgroupOf Hbar))
              (fun a b hab => by
                have hm : π (a.1⁻¹ * b.1) ∈ K' := lr_s hab; apply qeq.mpr
                change (π a.1)⁻¹ * π b.1 ∈ K'; rwa [← map_inv, ← map_mul]))
          (fun q₁ q₂ hq => inductionOn₂' q₁ q₂ (fun a b hab => by
            have h1 : (mk (⟨π a.1, a.1, a.2, rfl⟩ : Hbar) :
                Hbar ⧸ K'.subgroupOf Hbar) = mk ⟨π b.1, b.1, b.2, rfl⟩ := hab
            have hm : (π a.1)⁻¹ * π b.1 ∈ K' := (@QuotientGroup.eq Hbar _ (K'.subgroupOf Hbar)
                ⟨π a.1, a.1, a.2, rfl⟩ ⟨π b.1, b.1, b.2, rfl⟩).mp h1
            apply qeq.mpr
            change π (a.1⁻¹ * b.1) ∈ K'; rwa [map_mul, map_inv]) hq)
        have _ : Finite ((H₀.subgroupOf H) ⧸ (H'.subgroupOf H).subgroupOf (H₀.subgroupOf H)) :=
          Finite.of_surjective
            (fun q : H₀ ⧸ H'.subgroupOf H₀ => liftOn' q (fun x => (mk ⟨⟨x.1, hH₀_le x.2⟩, x.2⟩ :
                  (H₀.subgroupOf H) ⧸ (H'.subgroupOf H).subgroupOf (H₀.subgroupOf H)))
                (fun _ _ hab => qeq.mpr (lr_s hab)))
            (fun q => inductionOn' q fun x => ⟨mk ⟨x.1.1, x.2⟩, rfl⟩)
        have hH'_fin : Finite (H ⧸ H'.subgroupOf H) :=
          f_twr (G := H) (A := H'.subgroupOf H) (B := H₀.subgroupOf H)
            (fun _ hx => hH'_le_H₀ hx)
        exact ⟨H', le_trans hH'_le_H₀ hH₀_le, hH'_norm, hH'_fin⟩
  rcases hl_pbf hHpoly with ⟨h, hHh⟩; exact hmain h H T hTfin hTgen hHh hHcomm hgrowth

private theorem bh_neum {Q : Type*} [Group Q] :
    ∀ (t : ℕ) (C : Fin t → Subgroup Q) (reps : Fin t → Finset Q),
      (∀ q : Q, ∃ i : Fin t, ∃ g ∈ reps i, g⁻¹ * q ∈ C i) →
      ∃ i : Fin t, Finite (Q ⧸ C i)
  | 0, _, _, hcov => by rcases hcov 1 with ⟨i, _⟩; exact Fin.elim0 i
  | t + 1, C, reps, hcov => by
    let il : Fin (t + 1) := Fin.last t; by_cases hfin : Finite (Q ⧸ C il)
    · exact ⟨il, hfin⟩
    · have hinf : Infinite (Q ⧸ C il) := not_finite_iff_infinite.mp hfin
      let bad : Finset (Q ⧸ C il) := (reps il).image (fun g => (mk g : Q ⧸ C il))
      have hex : ∃ x : Q, (mk x : Q ⧸ C il) ∉ bad := by
        by_contra hall
        have hsurj : Surjective (fun b : bad => b.1) := fun q => inductionOn' q fun x => ⟨⟨mk x, by
            by_contra hnot; exact hall ⟨x, hnot⟩⟩, rfl⟩
        exact i_fn hinf (Finite.of_surjective _ hsurj)
      rcases hex with ⟨x, hx⟩; have hx_miss : ∀ g ∈ reps il, g⁻¹ * x ∉ C il := fun g hg hmem =>
        hx (mem_image.mpr ⟨g, hg, qeq.mpr hmem⟩)
      let reps' : Fin t → Finset Q := fun i => reps i.castSucc ∪ (reps il).biUnion (fun g =>
          (reps i.castSucc).image (fun r => g * x⁻¹ * r))
      rcases bh_neum t (fun i => C i.castSucc) reps' (fun q => by
        rcases hcov q with ⟨i, g, hg, hmem⟩
        refine Fin.lastCases (fun hgl hml => ?_) (fun j hgj hmj =>
          ⟨j, g, mem_union_left _ hgj, hmj⟩) i hg hmem
        rcases hcov (x * g⁻¹ * q) with ⟨k, r, hr, hrmem⟩
        refine Fin.lastCases (fun hrl hmrl => ?_) (fun j hrj hmrj => ?_) k hr hrmem
        · exfalso
          have h1 : r⁻¹ * x ∈ C il := by
            have hv : r⁻¹ * x = (r⁻¹ * (x * g⁻¹ * q)) * (g⁻¹ * q)⁻¹ := by group
            rw [hv]; exact (C il).mul_mem hmrl ((C il).inv_mem hml)
          exact hx_miss r hrl h1
        · refine ⟨j, g * x⁻¹ * r, mem_union_right _ (mem_biUnion.mpr
            ⟨g, hgl, mem_image_of_mem _ hrj⟩), ?_⟩
          have hv : (g * x⁻¹ * r)⁻¹ * q = r⁻¹ * (x * g⁻¹ * q) := by group
          rw [hv]; exact hmrj) with ⟨j, hj⟩
      exact ⟨j.castSucc, hj⟩

private def wCd {s : ℕ} : List (Fin s) → ℕ
  | [] => 0
  | a :: u => a.1 * s ^ u.length + wCd u

private theorem wdCode_lt {s : ℕ} (hs : 0 < s) : ∀ u : List (Fin s), wCd u < s ^ u.length
  | [] => by simp [wCd]
  | a :: u => by
    have ih := wdCode_lt hs u; have ha : a.1 + 1 ≤ s := a.2
    have hpow : 0 < s ^ u.length := Nat.pow_pos hs
    calc a.1 * s ^ u.length + wCd u
        < a.1 * s ^ u.length + s ^ u.length := Nat.add_lt_add_left ih _
      _ = (a.1 + 1) * s ^ u.length := by ring
      _ ≤ s * s ^ u.length := Nat.mul_le_mul_right _ ha
      _ = s ^ (a :: u).length := by simp [pow_succ']

private theorem wordCode_append {s : ℕ} :
    ∀ u v : List (Fin s), wCd (u ++ v) = wCd u * s ^ v.length + wCd v
  | [], v => by simp [wCd]
  | a :: u, v => by
    simp only [List.cons_append, wCd, List.length_append, wordCode_append u v, pow_add]; ring

private theorem wdC_inj {s : ℕ} (hs : 0 < s) :
    ∀ {u v : List (Fin s)}, u.length = v.length → wCd u = wCd v → u = v
  | [], [], _, _ => rfl
  | a :: u, b :: v, hlen, hcode => by
    have hlu : u.length = v.length := Nat.succ.inj hlen; simp only [wCd, hlu] at hcode
    have hu := wdCode_lt hs u; have hv := wdCode_lt hs v; rw [hlu] at hu; have hab : a.1 = b.1 := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := Nat.mul_le_mul_right (s ^ v.length) hlt; nlinarith
      · have := Nat.mul_le_mul_right (s ^ v.length) hgt; nlinarith
    have hce : wCd u = wCd v := by rw [hab] at hcode; omega
    exact List.cons_eq_cons.mpr ⟨Fin.ext hab, wdC_inj hs hlu hce⟩

private def fixWds (s : ℕ) : ℕ → Finset (List (Fin s))
  | 0 => {[]}
  | n + 1 => (univ : Finset (Fin s)).biUnion (fun a => (fixWds s n).image (List.cons a))

private theorem mem_fW {s : ℕ} : ∀ {n : ℕ} {u : List (Fin s)}, u ∈ fixWds s n ↔ u.length = n
  | 0, [] => by simp [fixWds]
  | 0, _ :: _ => by simp [fixWds]
  | n + 1, [] => by simp [fixWds]
  | n + 1, a :: u => by
    simp only [fixWds, mem_biUnion, mem_univ, true_and, mem_image,
      List.cons.injEq, List.length_cons, Nat.add_right_cancel_iff]
    exact ⟨fun ⟨_, v, hv, h1, h2⟩ => h2 ▸ mem_fW.mp hv,
      fun h => ⟨a, u, mem_fW.mpr h, rfl, rfl⟩⟩

private def emitWd {s : ℕ} {α : Type*} (nxt : α → Fin s) (sh : α → α) : α → ℕ → List (Fin s)
  | _, 0 => []
  | u, k + 1 => nxt u :: emitWd nxt sh (sh u) k

private theorem emitWord_add {s : ℕ} {α : Type*} (nxt : α → Fin s) (sh : α → α) :
    ∀ (k₁ k₂ : ℕ) (u : α),
      emitWd nxt sh u (k₁ + k₂) = emitWd nxt sh u k₁ ++ emitWd nxt sh (sh^[k₁] u) k₂
  | 0, k₂, u => by simp [emitWd]
  | k₁ + 1, k₂, u => by
    rw [Nat.succ_add, emitWd, emitWd, List.cons_append,
      emitWord_add nxt sh k₁ k₂ (sh u), iterate_succ_apply]

/-- Justin's linear-growth theorem: every infinite finitely generated group of linear ball growth
contains a finite-index normal infinite-cyclic subgroup. -/
theorem linearGrowth_virtually_int {Q : Type*} [Group Q] [Infinite Q]
    (T : Set Q) (hTfin : T.Finite) (hTgen : closure T = ⊤)
    (hlin : HasLinearCosetGrowth (⊥ : Subgroup Q) T) :
    ∃ C₀ : Subgroup Q, C₀.Normal ∧ Finite (Q ⧸ C₀) ∧ Nonempty (C₀ ≃* Multiplicative ℤ) := by
  let _ : DecidableEq Q := Classical.decEq Q; let Tfin : Finset Q := hTfin.toFinset
  let Tsym : Finset Q := Tfin ∪ Tfin.image Inv.inv; let s : ℕ := Fintype.card Tsym
  let eS : Fin s ≃ Tsym := (Fintype.equivFin Tsym).symm; let gen : Fin s → Q := fun a => (eS a).1
  have hgen_mem : ∀ a : Fin s, gen a ∈ T ∨ (gen a)⁻¹ ∈ T := fun a => by
    rcases mem_union.mp (eS a).2 with h | h
    · exact Or.inl (hTfin.mem_toFinset.mp h)
    · rcases mem_image.mp h with ⟨t, ht, hte⟩
      exact Or.inr (by change (eS a).1⁻¹ ∈ T; rw [← hte, inv_inv]; exact hTfin.mem_toFinset.mp ht)
  let ev : List (Fin s) → Q := fun u => (u.map gen).prod
  have hev_app : ∀ u v : List (Fin s), ev (u ++ v) = ev u * ev v := fun u v => by
    simp [ev, List.map_append, List.prod_append]
  have hex_word : ∀ q : Q, ∃ n : ℕ, ∃ u : List (Fin s), u.length = n ∧ ev u = q := fun q => by
    rcases s_wd hTgen q with ⟨w, hw, rfl⟩
    have hlift : ∀ w' : List Q, (∀ t ∈ w', t ∈ T ∨ t⁻¹ ∈ T) →
        ∃ u : List (Fin s), u.length = w'.length ∧ ev u = w'.prod := by
      intro w'
      induction w' with
      | nil => intro _; exact ⟨[], rfl, rfl⟩
      | cons t ws ih =>
        intro hws; have htS : t ∈ Tsym := by
          rcases hws t List.mem_cons_self with h | h
          · exact mem_union_left _ (hTfin.mem_toFinset.mpr h)
          · exact mem_union_right _ (mem_image.mpr ⟨t⁻¹, hTfin.mem_toFinset.mpr h, inv_inv t⟩)
        rcases ih (fun r hr => hws r (List.mem_cons_of_mem t hr)) with ⟨u, hl, hp⟩
        refine ⟨eS.symm ⟨t, htS⟩ :: u, by simp [hl], ?_⟩
        simp [ev, gen, hp]
    rcases hlift w hw with ⟨u, _, hp⟩; exact ⟨u.length, u, rfl, hp⟩
  have hs_pos : 0 < s := by
    by_contra h0; have hs0 : s = 0 := by omega
    rcases exists_ne (1 : Q) with ⟨q, hq⟩; rcases hex_word q with ⟨_, u, _, rfl⟩
    rcases u with _ | ⟨a, _⟩
    · exact hq rfl
    · exact Fin.elim0 (Fin.cast hs0 a)
  let dlen : Q → ℕ := fun q => @Nat.find _ (Classical.decPred _) (hex_word q)
  have hdlen_le : ∀ u : List (Fin s), dlen (ev u) ≤ u.length := fun u =>
    @Nat.find_min' _ (Classical.decPred _) (hex_word (ev u)) u.length ⟨u, rfl, rfl⟩
  let gset : Q → Finset (List (Fin s)) := fun q => (fixWds s (dlen q)).filter (fun u => ev u = q)
  have hgset_ne : ∀ q : Q, (gset q).Nonempty := fun q => by
    rcases @Nat.find_spec _ (Classical.decPred _) (hex_word q) with ⟨u, hl, hp⟩
    exact ⟨u, mem_filter.mpr ⟨mem_fW.mpr hl, hp⟩⟩
  have hgeo_ex : ∀ q : Q, ∃ u ∈ gset q,
      wCd u = ((gset q).image wCd).min' ((hgset_ne q).image wCd) :=
    fun q => mem_image.mp (Finset.min'_mem _ ((hgset_ne q).image wCd))
  let geo : Q → List (Fin s) := fun q => Classical.choose (hgeo_ex q)
  have hglen : ∀ q : Q, (geo q).length = dlen q := fun q =>
    mem_fW.mp (mem_filter.mp (Classical.choose_spec (hgeo_ex q)).1).1
  have hgev : ∀ q : Q,
    ev (geo q) = q := fun q => (mem_filter.mp (Classical.choose_spec (hgeo_ex q)).1).2
  have hgmin : ∀ (q : Q) (u : List (Fin s)), u.length = dlen q → ev u = q →
      wCd (geo q) ≤ wCd u := fun q u hl hp => by
    rw [(Classical.choose_spec (hgeo_ex q)).2]; exact Finset.min'_le _ (wCd u)
      (mem_image_of_mem wCd (mem_filter.mpr ⟨mem_fW.mpr hl, hp⟩))
  have hginf : ∀ (q : Q) (a u b : List (Fin s)), geo q = a ++ u ++ b → geo (ev u) = u := by
    intro q a u b heq; let u' : List (Fin s) := geo (ev u); have hq_ev : ev (a ++ u' ++ b) = q := by
      rw [hev_app, hev_app, hgev (ev u), ← hev_app, ← hev_app, ← heq, hgev q]
    have hlen_ge : u.length ≤ u'.length := by
      have h1 := hdlen_le (a ++ u' ++ b); rw [hq_ev, ← hglen q, heq] at h1
      simp only [List.length_append] at h1; omega
    have hlen_eq : u'.length = u.length := le_antisymm (hglen (ev u) ▸ hdlen_le u) hlen_ge
    have hcode_le : wCd u' ≤ wCd u :=
      hgmin (ev u) u (by rw [← hglen (ev u), hlen_eq]) rfl
    have hcode_ge : wCd u ≤ wCd u' := by
      have h1 : wCd (a ++ u ++ b) ≤ wCd (a ++ u' ++ b) := by
        rw [← heq]; exact hgmin q (a ++ u' ++ b)
          (by rw [← hglen q, heq]; simp [List.length_append, hlen_eq]) hq_ev
      simp only [wordCode_append, hlen_eq] at h1; have hpb : 0 < s ^ b.length := Nat.pow_pos hs_pos
      by_contra hlt; have : (wCd u' + 1) * s ^ b.length ≤ wCd u * s ^ b.length :=
        Nat.mul_le_mul_right _ (by omega)
      nlinarith
    exact wdC_inj hs_pos hlen_eq (le_antisymm hcode_le hcode_ge)
  rcases hlin with ⟨M₀, hM₀⟩; let M : ℕ := M₀ + 1
  have hball : ∀ (n : ℕ), 1 ≤ n → ∀ F : Finset Q, (∀ q ∈ F, dlen q ≤ n) → F.card ≤ M * n := by
    intro n hn F hF; let _ : DecidableEq (Q ⧸ (⊥ : Subgroup Q)) := Classical.decEq _
    let mkB : Q → Q ⧸ (⊥ : Subgroup Q) := mk
    have hmk_inj : Injective mkB := fun a b hab => inv_mul_eq_one.mp (mem_bot.mp (qeq.mp hab))
    rw [← Finset.card_image_of_injective F hmk_inj]
    refine le_trans (hM₀ n hn (F.image mkB) fun x hx => ?_)
      (Nat.mul_le_mul_right n (Nat.le_succ M₀))
    rcases mem_image.mp hx with ⟨q, hq, rfl⟩; exact ⟨(geo q).map gen, fun t ht => by
      rcases List.mem_map.mp ht with ⟨a, _, rfl⟩; exact hgen_mem a,
      by rw [List.length_map, hglen]; exact hF q hq, by rw [show ((geo q).map gen).prod = q
        from hgev q]⟩
  let sphere : ℕ → Finset Q := fun n => ((fixWds s n).image ev).filter (fun q => dlen q = n)
  have hsph : ∀ n q, q ∈ sphere n ↔ dlen q = n := fun n q => by
    simp only [sphere, mem_filter, mem_image, mem_fW]
    exact ⟨fun h => h.2, fun h => ⟨⟨geo q, hglen q ▸ h, hgev q⟩, h⟩⟩
  have hex_small_sphere : ∃ m : ℕ, M + 1 ≤ m ∧ (sphere m).card ≤ M := by
    let I : Finset ℕ := Finset.Icc (M + 1) (M + M ^ 2 + 1); by_contra hall
    have hbig : ∀ m ∈ I, M + 1 ≤ (sphere m).card := fun m hm => by
      have hm1 : M + 1 ≤ m := (Finset.mem_Icc.mp hm).1; by_contra hlt; exact hall ⟨m, hm1, by omega⟩
    let U : Finset Q := I.biUnion sphere
    have hdisj : (I : Set ℕ).PairwiseDisjoint sphere := fun m₁ _ m₂ _ hne =>
      Finset.disjoint_left.mpr fun q h₁ h₂ =>
        hne (((hsph m₁ q).mp h₁).symm.trans ((hsph m₂ q).mp h₂))
    have hU_lb : (M ^ 2 + 1) * (M + 1) ≤ U.card := by
      have hcard_I : I.card = M ^ 2 + 1 := by simp [I]; omega
      calc (M ^ 2 + 1) * (M + 1) = ∑ _m ∈ I, (M + 1) := by simp [hcard_I]
        _ ≤ ∑ m ∈ I, (sphere m).card := sum_le_sum hbig
        _ = U.card := (Finset.card_biUnion hdisj).symm
    have hU_ub : U.card ≤ M * (M + M ^ 2 + 1) :=
      hball (M + M ^ 2 + 1) (by nlinarith) U fun q hq => by
        rcases mem_biUnion.mp hq with ⟨m, hm, hqm⟩
        rw [(hsph m q).mp hqm]; exact (Finset.mem_Icc.mp hm).2
    nlinarith
  rcases hex_small_sphere with ⟨m₀, hm₀_ge, hm₀_card⟩
  let extP : ℕ → List (Fin s) → Prop := fun N u =>
    ∃ (q : Q) (a b : List (Fin s)), geo q = a ++ u ++ b ∧ N ≤ b.length
  let Wext : ℕ → ℕ → Finset (List (Fin s)) :=
    fun n N => @filter _ (extP N) (Classical.decPred _) (fixWds s n)
  have hWemem : ∀ n N u, u ∈ Wext n N ↔ u.length = n ∧ extP N u := fun n N u => by
    simp only [Wext, mem_filter, mem_fW]
  have hWanti : ∀ n {N₁ N₂}, N₁ ≤ N₂ → Wext n N₂ ⊆ Wext n N₁ := fun n {N₁ N₂} hle u hu => by
      rcases (hWemem n N₂ u).mp hu with ⟨hl, q, a, b, hq, hb⟩
      exact (hWemem n N₁ u).mpr ⟨hl, q, a, b, hq, le_trans hle hb⟩
  let Winf : ℕ → Finset (List (Fin s)) := fun n =>
    @filter _ (fun u => ∀ N, extP N u) (Classical.decPred _) (fixWds s n)
  have hWmem : ∀ n u, u ∈ Winf n ↔ u.length = n ∧ ∀ N, extP N u := fun n u => by
    simp only [Winf, mem_filter, mem_fW]
  have hWstab : ∀ n : ℕ, ∃ N₀ : ℕ, Wext n N₀ = Winf n := by
    intro n; let bad : Finset (List (Fin s)) := fixWds s n \ Winf n
    have hbad : ∀ u ∈ bad, ∃ N : ℕ, ¬ extP N u := fun u hu => by
      rcases mem_sdiff.mp hu with ⟨hfw, hni⟩; rw [hWmem, not_and] at hni
      have hnot := hni (mem_fW.mp hfw)
      by_contra hall; exact hnot fun N => by by_contra hN; exact hall ⟨N, hN⟩
    choose fN hfN using hbad
    let N₀ : ℕ := bad.attach.sup (fun u => fN u.1 u.2)
    refine ⟨N₀, Finset.Subset.antisymm (fun u hu => ?_) (fun u hu => ?_)⟩
    · rcases (hWemem n N₀ u).mp hu with ⟨hl, _⟩; by_contra hni
      have hub : u ∈ bad := mem_sdiff.mpr ⟨mem_fW.mpr hl, hni⟩
      have hle : fN u hub ≤ N₀ := le_sup (f := fun v : {x // x ∈ bad} => fN v.1 v.2)
        (mem_attach bad ⟨u, hub⟩)
      exact hfN u hub ((hWemem n (fN u hub) u).mp (hWanti n hle hu)).2
    · rcases (hWmem n u).mp hu with ⟨hl, hall⟩; exact (hWemem n N₀ u).mpr ⟨hl, hall N₀⟩
  have hWcard : ∀ n : ℕ, (Winf n).card ≤ (sphere n).card := by
    intro n; have hmaps : ∀ u ∈ Winf n, ev u ∈ sphere n := fun u hu => by
      rcases (hWmem n u).mp hu with ⟨hl, hall⟩; rcases hall 0 with ⟨q, a, b, hq, _⟩
      have hgu : geo (ev u) = u := hginf q a u b hq
      exact (hsph n (ev u)).mpr (by rw [← hglen (ev u), hgu, hl])
    have hinj : Set.InjOn ev (Winf n : Set (List (Fin s))) := fun u₁ h₁ u₂ h₂ heq => by
      rcases ((hWmem n u₁).mp h₁).2 0 with ⟨q₁, a₁, b₁, hq₁, _⟩
      rcases ((hWmem n u₂).mp h₂).2 0 with ⟨q₂, a₂, b₂, hq₂, _⟩
      rw [← hginf q₁ a₁ u₁ b₁ hq₁, ← hginf q₂ a₂ u₂ b₂ hq₂, heq]
    exact Finset.card_le_card_of_injOn ev hmaps hinj
  have htake : ∀ n u, u ∈ Winf (n + 1) → u.take n ∈ Winf n := fun n u hu => by
    rcases (hWmem (n + 1) u).mp hu with ⟨hl, hall⟩
    refine (hWmem n (u.take n)).mpr ⟨by simp [hl], fun N => ?_⟩
    rcases hall N with ⟨q, a, b, hq, hb⟩; refine ⟨q, a, u.drop n ++ b, ?_, by simp; omega⟩
    rw [hq, List.append_assoc a (u.take n), ← List.append_assoc (u.take n), List.take_append_drop,
      ← List.append_assoc]
  have htsurj : ∀ n : ℕ,
      Surjective (fun w : Winf (n + 1) => (⟨w.1.take n, htake n w.1 w.2⟩ : Winf n)) := by
    intro n ⟨u, hu⟩; rcases hWstab (n + 1) with ⟨N₁, hN₁⟩
    rcases (hWmem n u).mp hu with ⟨hl, hall⟩; rcases hall (N₁ + 1) with ⟨q, a, b, hq, hb⟩
    rcases b with _ | ⟨c, b'⟩
    · simp at hb
    · have hw : u ++ [c] ∈ Winf (n + 1) := by
        rw [← hN₁, hWemem]; refine ⟨by simp [hl], q, a, b', ?_, by simp at hb; omega⟩
        rw [hq]; simp [List.append_assoc]
      refine ⟨⟨u ++ [c], hw⟩, Subtype.ext ?_⟩
      simp [hl]
  have hWmono : ∀ n : ℕ, (Winf n).card ≤ (Winf (n + 1)).card := fun n => by
    have hc := Fintype.card_le_of_surjective _ (htsurj n); simpa only [Fintype.card_coe] using hc
  have hex_r : ∃ r : ℕ, (Winf (r + 1)).card = (Winf r).card ∧ (Winf r).card ≤ M := by
    by_contra hno; have hgrow : ∀ k : ℕ, k ≤ m₀ → k ≤ (Winf k).card := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ihk =>
        intro hk; have h1 := ihk (by omega); have h2 := hWmono k
        have hle_m : (Winf k).card ≤ (Winf m₀).card := by
          have hmon : ∀ a b, a ≤ b → (Winf a).card ≤ (Winf b).card := by
            intro a b hab
            induction hab with
            | refl => exact le_rfl
            | @step b' _ ihb => exact le_trans ihb (hWmono b')
          exact hmon k m₀ (by omega)
        have hwm : (Winf m₀).card ≤ M := le_trans (hWcard m₀) hm₀_card
        have hne : (Winf (k + 1)).card ≠ (Winf k).card := fun he => hno ⟨k, he, le_trans hle_m hwm⟩
        omega
    have h1 := hgrow m₀ le_rfl; have h2 := le_trans (hWcard m₀) hm₀_card; omega
  rcases hex_r with ⟨r, hr_eq, _⟩; rcases hWstab (r + 1) with ⟨N₀, hN₀⟩
  let tkMp : Winf (r + 1) → Winf r := fun w => ⟨w.1.take r, htake r w.1 w.2⟩
  have htbij : Bijective tkMp := by
    have hsurj : Surjective tkMp := htsurj r
    have hcard : Fintype.card (Winf (r + 1)) = Fintype.card (Winf r) := by
      simp only [Fintype.card_coe, hr_eq]
    exact (Fintype.bijective_iff_surjective_and_card tkMp).mpr ⟨hsurj, hcard⟩
  have hdrop1 : ∀ w ∈ Winf (r + 1), w.drop 1 ∈ Winf r := fun w hw => by
    rcases (hWmem (r + 1) w).mp hw with ⟨hl, hall⟩; rcases w with _ | ⟨c, v⟩
    · simp at hl
    · refine (hWmem r v).mpr ⟨by simpa using hl, fun N => ?_⟩
      rcases hall N with ⟨q, a, b, hq, hb⟩
      exact ⟨q, a ++ [c], b, by simpa [List.append_assoc] using hq, hb⟩
  have hlastx : ∀ u : Winf r, ∃ c : Fin s, u.1 ++ [c] ∈ Winf (r + 1) := fun u => by
    rcases htbij.2 u with ⟨⟨w, hw⟩, hwu⟩; have hwl : w.length = r + 1 := ((hWmem (r + 1) w).mp hw).1
    have hwt : w.take r = u.1 := congrArg Subtype.val hwu
    have hdl : (w.drop r).length = 1 := by simp [hwl]
    rcases hwd : w.drop r with _ | ⟨c, rest⟩
    · rw [hwd] at hdl; simp at hdl
    · have hr0 : rest = [] := by rw [hwd] at hdl; simpa using hdl
      subst hr0; refine ⟨c, ?_⟩
      have heqw : u.1 ++ [c] = w := by rw [← hwt, ← hwd, List.take_append_drop]
      rwa [heqw]
  let nxt : Winf r → Fin s := fun u => Classical.choose (hlastx u)
  have hnxtm : ∀ u : Winf r,
    u.1 ++ [nxt u] ∈ Winf (r + 1) := fun u => Classical.choose_spec (hlastx u)
  have hnxtu : ∀ (u : Winf r) (c : Fin s), u.1 ++ [c] ∈ Winf (r + 1) → c = nxt u := by
    intro u c hmem; have hul : u.1.length = r := ((hWmem r u.1).mp u.2).1
    have hteq : tkMp ⟨u.1 ++ [c], hmem⟩ = tkMp ⟨u.1 ++ [nxt u], hnxtm u⟩ :=
      Subtype.ext (by simp [tkMp, hul])
    have hweq : u.1 ++ [c] = u.1 ++ [nxt u] := congrArg Subtype.val (htbij.1 hteq)
    exact List.singleton_injective (List.append_cancel_left hweq)
  let sh : Winf r → Winf r := fun u => ⟨(u.1 ++ [nxt u]).drop 1, hdrop1 _ (hnxtm u)⟩
  have hemit : ∀ (k : ℕ) (q : Q) (a : List (Fin s)) (u : Winf r) (y b : List (Fin s)),
      y.length = k → N₀ ≤ b.length → geo q = a ++ u.1 ++ y ++ b →
      y = emitWd nxt sh u k := by
    intro k
    induction k with
    | zero =>
      intro _ _ _ y _ hy _ _; exact List.eq_nil_of_length_eq_zero hy
    | succ k ihk =>
      intro q a u y b hy hb hq; rcases y with _ | ⟨c, y'⟩
      · simp at hy
      · have huc : u.1 ++ [c] ∈ Winf (r + 1) := by
          have hul : u.1.length = r := ((hWmem r u.1).mp u.2).1; rw [← hN₀, hWemem]
          refine ⟨by simp [hul], q, a, y' ++ b, ?_, by simp; omega⟩
          rw [hq]; simp [List.append_assoc]
        have hce : c = nxt u := hnxtu u c huc; subst hce
        have hsplit : ∃ d : Fin s, u.1 ++ [nxt u] = d :: (sh u).1 := by
          rcases huc_eq : u.1 ++ [nxt u] with _ | ⟨d, rest⟩
          · simp at huc_eq
          · exact ⟨d, by change d :: rest = d :: ((u.1 ++ [nxt u]).drop 1); rw [huc_eq]; rfl⟩
        rcases hsplit with ⟨d, hd⟩; have hq' : geo q = (a ++ [d]) ++ (sh u).1 ++ y' ++ b := by
          have h1 : a ++ u.1 ++ (nxt u :: y') ++ b = a ++ (u.1 ++ [nxt u]) ++ y' ++ b := by
            simp [List.append_assoc]
          rw [hq, h1, hd]; simp [List.append_assoc]
        rw [emitWd, ihk q (a ++ [d]) (sh u) y' b (Nat.succ.inj hy) hb hq']
  let L : ℕ := (Winf r).card
  have hper0 : ∀ u : Winf r, ∃ (au pu : ℕ), au ≤ L ∧ 1 ≤ pu ∧ pu ≤ L + 1 ∧
      sh^[pu] (sh^[au] u) = sh^[au] u := by
    intro u; have hcard_lt : Fintype.card (Winf r) < Fintype.card (Fin (L + 1)) := by
      simp [Fintype.card_coe, L]
    rcases Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (L + 1) => sh^[i.1] u) hcard_lt
      with ⟨i, j, hij, heq⟩
    wlog hlt : i.1 < j.1 generalizing i j
    · exact this j i hij.symm heq.symm (by have : i.1 ≠ j.1 := fun h => hij (Fin.ext h); omega)
    refine ⟨i.1, j.1 - i.1, by omega, by omega, by omega, ?_⟩
    rw [← iterate_add_apply, show j.1 - i.1 + i.1 = j.1 by omega, heq]
  choose fau fpu hper using hper0
  let hev_pow : ∀ (v : Winf r) (p : ℕ), sh^[p] v = v →
      ∀ m : ℕ, ev (emitWd nxt sh v (p * m)) = (ev (emitWd nxt sh v p)) ^ m := by
    intro v p hp m
    induction m with
    | zero => simp [emitWd, ev]
    | succ m ihm =>
      have hiter : ∀ k : ℕ, sh^[p * k] v = v := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih => rw [Nat.mul_succ, add_comm, iterate_add_apply, ih, hp]
      rw [Nat.mul_succ, emitWord_add, hiter m, hev_app, ihm, pow_succ]
  let Bsmall : Finset Q := ((Finset.range (r + L + N₀ + 1)).biUnion (fixWds s)).image ev
  let R₂ : Finset Q := (Winf r).attach.biUnion (fun u => ((Finset.range (L + 2)).biUnion (fun rem =>
      (fixWds s N₀).image (fun b => ev (emitWd nxt sh (sh^[fau u] u) rem) * ev b))))
  let pairs : Finset (Winf r × Q) := (Winf r).attach ×ˢ R₂; let kp : ℕ := Fintype.card pairs
  let eP : Fin kp ≃ pairs := (Fintype.equivFin pairs).symm
  let Cfam : Fin (kp + 1) → Subgroup Q := Fin.cases ⊥ (fun i => let ug : Winf r × Q := (eP i).1
    zpowers (ug.2⁻¹ * ev (emitWd nxt sh (sh^[fau ug.1] ug.1) (fpu ug.1)) * ug.2))
  let rfam : Fin (kp + 1) → Finset Q := Fin.cases Bsmall (fun i => let ug : Winf r × Q := (eP i).1
    {ev ug.1.1 * ev (emitWd nxt sh ug.1 (fau ug.1)) * ug.2})
  have hcov : ∀ q : Q, ∃ i : Fin (kp + 1), ∃ g ∈ rfam i, g⁻¹ * q ∈ Cfam i := by
    intro q; by_cases hsm : dlen q ≤ r + L + N₀
    · refine ⟨0, q, ?_, by simp [Cfam]⟩
      exact mem_image.mpr ⟨geo q, mem_biUnion.mpr
        ⟨dlen q, mem_range.mpr (by omega), mem_fW.mpr (hglen q)⟩, hgev q⟩
    · let w : List (Fin s) := geo q; have hwl : w.length = dlen q := hglen q
      let u0 : List (Fin s) := w.take r; let mid : List (Fin s) := (w.drop r).take (dlen q - r - N₀)
      let b : List (Fin s) := (w.drop r).drop (dlen q - r - N₀)
      have hwSp : w = u0 ++ mid ++ b := by
        simp only [u0, mid, b, List.append_assoc, List.take_append_drop]
      have hu0_l : u0.length = r := by simp [u0, hwl]; omega
      have hmid_l : mid.length = dlen q - r - N₀ := by simp [mid, hwl]
      have hb_l : b.length = N₀ := by simp [b, hwl]; omega
      have hu0_mem : u0 ∈ Winf r := by
        have hmid_pos : 1 ≤ mid.length := by omega
        rcases hmid_eq : mid with _ | ⟨c, mid'⟩
        · rw [hmid_eq] at hmid_pos; simp at hmid_pos
        · have huc : u0 ++ [c] ∈ Winf (r + 1) := by
            rw [← hN₀, hWemem]; refine ⟨by simp [hu0_l], q, [], mid' ++ b, ?_, by simp [hb_l]⟩
            change w = [] ++ (u0 ++ [c]) ++ (mid' ++ b); rw [hwSp, hmid_eq]
            simp [List.append_assoc]
          have ht := htake r (u0 ++ [c]) huc; simpa [hu0_l] using ht
      let u : Winf r := ⟨u0, hu0_mem⟩; have hmid_emit : mid = emitWd nxt sh u mid.length :=
        hemit mid.length q [] u mid b rfl (by omega) (by simpa [List.append_assoc] using hwSp)
      rcases hper u with ⟨hau_le, hpu_pos, hpu_le, hpu_fix⟩; let au : ℕ := fau u
      let pu : ℕ := fpu u; let vu : Winf r := sh^[au] u; let K : ℕ := mid.length - au
      let m : ℕ := K / pu; let rem : ℕ := K % pu
      have hmid_sum : mid.length = au + (pu * m + rem) := by
        have hdm : pu * m + rem = K := Nat.div_add_mod K pu
        have hau_mid : au ≤ mid.length := by change fau u ≤ mid.length; omega
        omega
      have hmid_ev : ev mid = ev (emitWd nxt sh u au) *
          (ev (emitWd nxt sh vu pu)) ^ m * ev (emitWd nxt sh vu rem) := by
        conv_lhs => rw [hmid_emit, hmid_sum, emitWord_add, emitWord_add]
        rw [hev_app, hev_app, hev_pow vu pu hpu_fix m]
        have hiter : ∀ k : ℕ, sh^[pu * k] vu = vu := by
          intro k
          induction k with
          | zero => rfl
          | succ k ih => rw [Nat.mul_succ, add_comm, iterate_add_apply, ih, hpu_fix]
        rw [hiter m, mul_assoc]
      let g₂ : Q := ev (emitWd nxt sh vu rem) * ev b; have hrmL : rem < L + 2 := by
        have : rem < pu := Nat.mod_lt K hpu_pos
        change rem < L + 2; change fpu u ≤ L + 1 at hpu_le; omega
      have hg₂_mem : g₂ ∈ R₂ := mem_biUnion.mpr ⟨u, mem_attach _ u, mem_biUnion.mpr
          ⟨rem, mem_range.mpr hrmL, mem_image_of_mem _ (mem_fW.mpr hb_l)⟩⟩
      have hp_mem : (u, g₂) ∈ pairs := mem_product.mpr ⟨mem_attach _ u, hg₂_mem⟩
      let idx : Fin kp := eP.symm ⟨(u, g₂), hp_mem⟩; let g₁ : Q := ev u.1 * ev (emitWd nxt sh u au)
      refine ⟨idx.succ, g₁ * g₂, ?_, ?_⟩
      · have heidx : (eP idx).1 = (u, g₂) := congrArg Subtype.val (eP.apply_symm_apply _)
        change g₁ * g₂ ∈ ({ev (eP idx).1.1.1 *
          ev (emitWd nxt sh (eP idx).1.1 (fau (eP idx).1.1)) * (eP idx).1.2} : Finset Q)
        rw [heidx]; exact mem_singleton_self _
      · have heidx : (eP idx).1 = (u, g₂) := congrArg Subtype.val (eP.apply_symm_apply _)
        have hq_eq : q = g₁ * (ev (emitWd nxt sh vu pu)) ^ m * g₂ := by
          have h1 : ev w = q := hgev q
          rw [← h1, hwSp, hev_app, hev_app, hmid_ev]; dsimp only [g₁, g₂, u]
          simp only [mul_assoc]
        let cu : Q := ev (emitWd nxt sh vu pu)
        have hcjpow : (g₂⁻¹ * cu * g₂) ^ m = g₂⁻¹ * cu ^ m * g₂ := by
          induction m with
          | zero => simp
          | succ k ih => rw [pow_succ, pow_succ, ih]; group
        have hdiff : (g₁ * g₂)⁻¹ * q = (g₂⁻¹ * cu * g₂) ^ m := by
          rw [hq_eq, hcjpow]; dsimp only [cu]; group
        change (g₁ * g₂)⁻¹ * q ∈ Cfam idx.succ; simp only [Cfam, Fin.cases_succ, heidx]; rw [hdiff]
        exact mem_zpowers_iff.mpr ⟨(m : ℤ), zpow_natCast _ m⟩
  rcases bh_neum (kp + 1) Cfam rfam hcov with ⟨i₀, hi₀_fin⟩
  refine Fin.cases (fun hbot_fin => ?_) (fun idx hC_fin => ?_) i₀ hi₀_fin
  · exfalso
    let _ : Finite (Q ⧸ (⊥ : Subgroup Q)) := hbot_fin
    have hQfin : Finite Q := Finite.of_injective (fun q : Q => (mk q : Q ⧸ (⊥ : Subgroup Q)))
      (fun a b hab => inv_mul_eq_one.mp (mem_bot.mp (qeq.mp hab)))
    exact i_fn ‹Infinite Q› hQfin
  · let C : Subgroup Q := Cfam idx.succ; let _ : Finite (Q ⧸ C) := hC_fin
    let ug : Winf r × Q := (eP idx).1
    let x₀ : Q := ug.2⁻¹ * ev (emitWd nxt sh (sh^[fau ug.1] ug.1) (fpu ug.1)) * ug.2
    have hC_cyc : IsZCyc C := ⟨⟨x₀, mem_zpowers x₀⟩, fun y => by
      rcases mem_zpowers_iff.mp y.2 with ⟨m, hm⟩
      exact ⟨m, Subtype.ext (by change x₀ ^ m = y.1; exact hm)⟩⟩
    rcases zcyc_iff C hC_cyc with hCfin | hCe
    · exfalso
      let _ : Finite C := hCfin
      have _ : Finite (C ⧸ (⊥ : Subgroup Q).subgroupOf C) :=
        Finite.of_surjective (fun c : C => mk c) (fun q => inductionOn' q fun c => ⟨c, rfl⟩)
      have _ : Finite (Q ⧸ (⊥ : Subgroup Q)) := f_twr (G := Q) (A := ⊥) (B := C) bot_le
      have hQfin : Finite Q := Finite.of_injective (fun q : Q => (mk q : Q ⧸ (⊥ : Subgroup Q)))
        (fun a b hab => inv_mul_eq_one.mp (mem_bot.mp (qeq.mp hab)))
      exact i_fn ‹Infinite Q› hQfin
    · rcases hCe with ⟨eC⟩; let C₀ : Subgroup Q := C.normalCore
      have hC₀_le : C₀ ≤ C := normalCore_le C; have hC₀_fin : Finite (Q ⧸ C₀) := f_ncr C
      let _ : Finite (Q ⧸ C₀) := hC₀_fin
      let Lsub : Subgroup (Multiplicative ℤ) := (C₀.subgroupOf C).map eC.toMonoidHom
      rcases sub_int Lsub with hLbot | ⟨_, ⟨eL⟩⟩
      · exfalso
        have hC₀_bot : C₀ = ⊥ := by
          rw [eq_bot_iff]; intro x hx
          have hmem : eC ⟨x, hC₀_le hx⟩ ∈ Lsub := ⟨⟨x, hC₀_le hx⟩, hx, rfl⟩
          rw [hLbot, mem_bot] at hmem
          have h1 : (⟨x, hC₀_le hx⟩ : C) = 1 := eC.injective (hmem.trans (map_one eC).symm)
          exact mem_bot.mpr (congrArg Subtype.val h1)
        let _ : Finite (Q ⧸ (⊥ : Subgroup Q)) := hC₀_bot ▸ hC₀_fin
        have hQfin : Finite Q := Finite.of_injective (fun q : Q => (mk q : Q ⧸ (⊥ : Subgroup Q)))
          (fun a b hab => inv_mul_eq_one.mp (mem_bot.mp (qeq.mp hab)))
        exact i_fn ‹Infinite Q› hQfin
      · let eC₀ : C₀ ≃* Lsub := (MulEquiv.mk
            { toFun := fun x => ⟨⟨x.1, hC₀_le x.2⟩, x.2⟩, invFun := fun y => ⟨y.1.1, y.2⟩,
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }
            fun _ _ => rfl : C₀ ≃* C₀.subgroupOf C).trans
            (eC.subgroupMap (C₀.subgroupOf C))
        exact ⟨C₀, normalCore_normal C, hC₀_fin, ⟨eC₀.trans eL⟩⟩

private theorem subexp_lin {G : Type*} [Group G]
    {H : Subgroup G} {T : Set G} (hlin : HasLinearCosetGrowth H T) :
    HasSubexponentialCosetGrowth H T := by
  rcases hlin with ⟨M, hM⟩; have hsq_lt : ∀ k : ℕ, 1 ≤ k → k * k < 2 ^ (2 * k) := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _; by_cases hk0 : k = 0
      · subst hk0; norm_num
      · have h1 := ih (by omega); have h2 : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
          rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring
        have h3 : (k + 1) * (k + 1) ≤ 4 * (k * k) := by
          have hk1 : 1 ≤ k := by omega
          nlinarith
        omega
  intro C hC; let K : ℕ := (M + 1) * C; have hK : 1 ≤ K := Nat.mul_pos (Nat.succ_pos M) hC
  refine ⟨4 * K, by omega, fun F hF => ?_⟩
  have h1 : F.card ≤ M * (C * (4 * K)) := hM (C * (4 * K)) (Nat.mul_pos hC (by omega)) F hF
  have h2 : M * (C * (4 * K)) ≤ (2 * K) * (2 * K) := by
    have hmc : M * C ≤ K := by dsimp only [K]; exact Nat.mul_le_mul_right C (Nat.le_succ M)
    calc M * (C * (4 * K)) = (M * C) * (4 * K) := by ring
      _ ≤ K * (4 * K) := Nat.mul_le_mul_right _ hmc
      _ = (2 * K) * (2 * K) := by ring
  have h3 : (2 * K) * (2 * K) < 2 ^ (4 * K) := by
    simpa [← mul_assoc] using hsq_lt (2 * K) (by omega)
  omega

private theorem lin_fin {G : Type*} [Group G]
    {H H₀ : Subgroup G} {T : Set G} (hle : H₀ ≤ H) (hfin : Finite (H ⧸ H₀.subgroupOf H))
    (hlin : HasLinearCosetGrowth H T) : HasLinearCosetGrowth H₀ T := by
  let _ : Fintype (H ⧸ H₀.subgroupOf H) := Fintype.ofFinite _; rcases hlin with ⟨M, hM⟩
  refine ⟨Fintype.card (H ⧸ H₀.subgroupOf H) * M, fun n hn F hF => ?_⟩
  let π : G ⧸ H₀ → G ⧸ H := fun q => liftOn' q (fun g => (mk g : G ⧸ H))
      (fun _ _ h => qeq.mpr (hle (lr_m h)))
  calc F.card ≤ Fintype.card (H ⧸ H₀.subgroupOf H) * (F.image π).card :=
        cfib_le hle hfin F
    _ ≤ Fintype.card (H ⧸ H₀.subgroupOf H) * (M * n) :=
        Nat.mul_le_mul_left _ (hM n hn (F.image π) fun y hy => by
          rcases mem_image.mp hy with ⟨x, hx, rfl⟩; rcases hF x hx with ⟨w, hw, hlen, rfl⟩
          exact ⟨w, hw, hlen, rfl⟩)
    _ = Fintype.card (H ⧸ H₀.subgroupOf H) * M * n := (mul_assoc _ _ _).symm

private theorem schr_fg {K : Type*} [Group K] {S : Set K} (hSfin : S.Finite) (hSgen : closure S = ⊤)
    (G₀ : Subgroup K) [Finite (K ⧸ G₀)] :
    ∃ S₀ : Set G₀, S₀.Finite ∧ closure S₀ = ⊤ := by
  let _ : Fintype (K ⧸ G₀) := Fintype.ofFinite (K ⧸ G₀); let q1 : K ⧸ G₀ := mk 1
  let rep : K ⧸ G₀ → K := fun q => if q = q1 then 1 else out q
  have hrep_mk : ∀ q : K ⧸ G₀, (mk (rep q) : K ⧸ G₀) = q := fun q => by
    by_cases hq : q = q1
    · subst hq; simp [rep, q1]
    · simp [rep, hq, out_eq]
  have hrep_one : rep q1 = 1 := by simp [rep]
  let Ssym : Finset K := hSfin.toFinset ∪ hSfin.toFinset.image Inv.inv
  have hsch_mem : ∀ (q : K ⧸ G₀) (s : K), (rep (mk (s * rep q)))⁻¹ * (s * rep q) ∈ G₀ := fun q s =>
    qeq.mp (hrep_mk (mk (s * rep q)))
  let sch : K ⧸ G₀ → K → G₀ := fun q s => ⟨(rep (mk (s * rep q)))⁻¹ * (s * rep q), hsch_mem q s⟩
  let S₀fin : Finset G₀ := univ.biUnion (fun q : K ⧸ G₀ => Ssym.image (sch q))
  refine ⟨(S₀fin : Set G₀), S₀fin.finite_toSet, ?_⟩
  let C : Subgroup G₀ := closure (S₀fin : Set G₀)
  have hstep : ∀ w : List K, (∀ s ∈ w, s ∈ Ssym) → ∃ c ∈ C, w.prod = rep (mk w.prod) * c.1 := by
    intro w
    induction w with
    | nil =>
      intro _; exact ⟨1, C.one_mem, by simp [show (mk 1 : K ⧸ G₀) = q1 from rfl, hrep_one]⟩
    | cons s ws ih =>
      intro hws; rcases ih (fun r hr => hws r (List.mem_cons_of_mem s hr)) with ⟨c₂, hc₂, hce₂⟩
      let q : K ⧸ G₀ := mk ws.prod; let g₁ : G₀ := sch q s
      have hg₁ : g₁ ∈ C := subset_closure (mem_coe.mpr (mem_biUnion.mpr ⟨q, mem_univ q,
          mem_image_of_mem _ (hws s List.mem_cons_self)⟩))
      refine ⟨g₁ * c₂, C.mul_mem hg₁ hc₂, ?_⟩
      have hq_eq : (mk ((s :: ws).prod) : K ⧸ G₀) = mk (s * rep q) := by
        rw [List.prod_cons, hce₂]; exact qeq.mpr (by
          have hv : (s * (rep q * c₂.1))⁻¹ * (s * rep q) = c₂.1⁻¹ := by group
          rw [hv]; exact G₀.inv_mem c₂.2)
      rw [hq_eq, List.prod_cons, hce₂]
      change s * (rep q * c₂.1) = rep (mk (s * rep q)) * (g₁.1 * c₂.1); dsimp only [g₁, sch]; group
  exact eq_top_iff.mpr fun g _ => by
    rcases s_wd hSgen g.1 with ⟨w, hw, hwp⟩; have hwS : ∀ s ∈ w, s ∈ Ssym := fun s hs => by
      rcases hw s hs with h | h
      · exact mem_union_left _ (hSfin.mem_toFinset.mpr h)
      · exact mem_union_right _ (mem_image.mpr ⟨s⁻¹, hSfin.mem_toFinset.mpr h, inv_inv s⟩)
    rcases hstep w hwS with ⟨c, hc, hce⟩
    have hq_eq : (mk g.1 : K ⧸ G₀) = q1 := qeq.mpr (by simp [G₀.inv_mem g.2])
    rw [hwp, hq_eq, hrep_one, one_mul] at hce; have hgc : g = c := Subtype.ext hce; exact hgc ▸ hc

private theorem lin_sub {K : Type*} [Group K]
    {S : Set K} (hSgen : closure S = ⊤) {H G₀ : Subgroup K} (hHG : H ≤ G₀)
    {S₀ : Set G₀} (hS₀fin : S₀.Finite) (hlin : HasLinearCosetGrowth H S) :
    HasLinearCosetGrowth (H.subgroupOf G₀) S₀ := by
  let S₀f : Finset G₀ := hS₀fin.toFinset; let S₀sym : Finset G₀ := S₀f ∪ S₀f.image Inv.inv
  have hword : ∀ u : G₀, ∃ w : List K, (∀ s ∈ w, s ∈ S ∨ s⁻¹ ∈ S) ∧ w.prod = u.1 :=
    fun u => s_wd hSgen u.1
  choose fw hfw using hword
  let L : ℕ := S₀sym.sup (fun u => (fw u).length) + 1; have hL_pos : 1 ≤ L := Nat.succ_pos _
  have hexpand : ∀ w₀ : List G₀, (∀ u ∈ w₀, u ∈ S₀ ∨ u⁻¹ ∈ S₀) →
      ∃ w : List K, (∀ s ∈ w, s ∈ S ∨ s⁻¹ ∈ S) ∧ w.length ≤ L * w₀.length ∧ w.prod = w₀.prod.1 := by
    intro w₀
    induction w₀ with
    | nil => intro _; exact ⟨[], fun _ h => False.elim (List.not_mem_nil h), by simp, rfl⟩
    | cons u us ih =>
      intro hus; rcases ih (fun v hv => hus v (List.mem_cons_of_mem u hv)) with ⟨w₂, hw₂, hl₂, hp₂⟩
      have huS : u ∈ S₀sym := by
        rcases hus u List.mem_cons_self with h | h
        · exact mem_union_left _ (hS₀fin.mem_toFinset.mpr h)
        · exact mem_union_right _ (mem_image.mpr ⟨u⁻¹, hS₀fin.mem_toFinset.mpr h, inv_inv u⟩)
      have hul : (fw u).length ≤ L :=
        le_trans (le_sup (f := fun v => (fw v).length) huS) (Nat.le_succ _)
      refine ⟨fw u ++ w₂, fun s hs => ?_, ?_, ?_⟩
      · rcases List.mem_append.mp hs with h | h
        · exact (hfw u).1 s h
        · exact hw₂ s h
      · rw [List.length_append, List.length_cons, Nat.mul_succ, add_comm (L * us.length) L]
        exact Nat.add_le_add hul hl₂
      · rw [List.prod_append, (hfw u).2, hp₂]; rfl
  rcases hlin with ⟨M, hM⟩; let _ := hHG
  let emb : G₀ ⧸ H.subgroupOf G₀ → K ⧸ H := fun q => liftOn' q (fun g => (mk g.1 : K ⧸ H))
      (fun _ _ h => qeq.mpr (lr_s h))
  have hemb_inj : Injective emb := fun q₁ q₂ hq => inductionOn₂' q₁ q₂ (fun a b hab => by
      have h1 : (mk a.1 : K ⧸ H) = mk b.1 := hab
      exact qeq.mpr ((@QuotientGroup.eq K _ H a.1 b.1).mp h1)) hq
  refine ⟨M * L, fun n hn F hF => ?_⟩
  rw [← Finset.card_image_of_injective F hemb_inj]
  calc (F.image emb).card ≤ M * (L * n) := hM (L * n) (Nat.mul_pos hL_pos hn) (F.image emb)
        (fun y hy => by
          rcases mem_image.mp hy with ⟨x, hx, rfl⟩; rcases hF x hx with ⟨w₀, hw₀, hl₀, rfl⟩
          rcases hexpand w₀ hw₀ with ⟨w, hw, hlw, hpw⟩
          exact ⟨w, hw, le_trans hlw (Nat.mul_le_mul_left L hl₀), by
            change (mk w₀.prod.1 : K ⧸ H) = mk w.prod; rw [hpw]⟩)
    _ = M * L * n := (mul_assoc M L n).symm

private theorem lin_orbs {K : Type*} [Group K] {H : Subgroup K} {S : Set K} (hSgen : closure S = ⊤)
    (hlin : HasLinearCosetGrowth H S) (L : Subgroup K) (hLfg : Group.FG L) :
    Set.Finite {o : MulAction.orbitRel.Quotient L (K ⧸ H) |
      Infinite {x : K ⧸ H // (mk'' x : MulAction.orbitRel.Quotient L (K ⧸ H)) = o}} := by
  let Orb := MulAction.orbitRel.Quotient L (K ⧸ H)
  rcases hlin with ⟨M, hM⟩; rcases Group.fg_iff.mp hLfg with ⟨SL, hSL_cl, hSL_fin⟩
  let UL : Finset L := hSL_fin.toFinset ∪ hSL_fin.toFinset.image Inv.inv
  choose fw hfw using fun x : K => s_wd hSgen x
  let μ : ℕ := UL.sup (fun u => (fw u.1).length) + 1; have hμ_pos : 1 ≤ μ := Nat.succ_pos _
  let cdist : K ⧸ H → ℕ := fun x => (fw (out x)).length
  have hball : ∀ (x : K ⧸ H) (R : ℕ), (∃ w : List K, (∀ s ∈ w, s ∈ S ∨ s⁻¹ ∈ S) ∧ w.length ≤ R ∧
        x = mk w.prod) ↔
      ∃ w : List K, (∀ s ∈ w, s ∈ S ∨ s⁻¹ ∈ S) ∧ w.length ≤ R ∧ x = mk w.prod := fun _ _ => Iff.rfl
  let inBall : ℕ → K ⧸ H → Prop := fun R x =>
    ∃ w : List K, (∀ s ∈ w, s ∈ S ∨ s⁻¹ ∈ S) ∧ w.length ≤ R ∧ x = mk w.prod
  have _ := hball
  have hx_inBall : ∀ x : K ⧸ H, inBall (cdist x) x := fun x => ⟨fw (out x), (hfw _).1, le_rfl, by
      rw [(hfw _).2]; exact (out_eq x).symm⟩
  have hstep_ball : ∀ u ∈ UL, ∀ {R x}, inBall R x → inBall (R + μ) (u • x) := by
    intro u hu R x ⟨w, hw, hlw, hxe⟩; have hul : (fw u.1).length ≤ μ :=
      le_trans (le_sup (f := fun v : L => (fw v.1).length) hu) (Nat.le_succ _)
    refine ⟨fw u.1 ++ w, fun s hs => ?_, ?_, ?_⟩
    · rcases List.mem_append.mp hs with h | h
      · exact (hfw u.1).1 s h
      · exact hw s h
    · rw [List.length_append, add_comm R μ]; exact Nat.add_le_add hul hlw
    · rw [List.prod_append, (hfw u.1).2, hxe]; rfl
  let InfSet : Set Orb := {o : Orb | Infinite {x : K ⧸ H // (mk'' x : Orb) = o}}
  have hfin_bound : ∀ Fo : Finset Orb, (↑Fo : Set Orb) ⊆ InfSet → Fo.card ≤ 2 * (M + 1) * μ := by
    intro Fo hFo; by_cases hne : Fo.Nonempty
    · let R₀ : ℕ := Fo.sup (fun o => cdist (out o)) + 1; have hR₀_pos : 1 ≤ R₀ := Nat.succ_pos _
      have hgrow : ∀ o ∈ Fo, ∀ k : ℕ, ∃ A : Finset (K ⧸ H),
          A.card = k + 1 ∧ (∀ x ∈ A, (mk'' x : Orb) = o) ∧
          (∀ x ∈ A, inBall (R₀ + k * μ) x) := by
        intro o ho k; let x₀ : K ⧸ H := out o; have hx₀_o : (mk'' x₀ : Orb) = o := out_eq o
        have hx₀_b : inBall R₀ x₀ := by
          rcases hx_inBall x₀ with ⟨w, hw, hlw, hxe⟩; exact ⟨w, hw, le_trans hlw (le_trans
            (le_sup (f := fun o' => cdist (out o')) ho) (Nat.le_succ _)), hxe⟩
        induction k with
        | zero =>
          exact ⟨{x₀}, card_singleton x₀, fun x hx =>
              by rw [mem_singleton.mp hx]; exact hx₀_o,
            fun x hx => by rw [mem_singleton.mp hx]; simpa using hx₀_b⟩
        | succ k ihk =>
          rcases ihk with ⟨A, hAc, hAo, hAb⟩
          have hoinf : Infinite {x : K ⧸ H // (mk'' x : Orb) = o} := hFo ho
          have hex_out : ∃ y : K ⧸ H, (mk'' y : Orb) = o ∧ y ∉ A := by
            by_contra hall; let Asub : Finset (K ⧸ H) := A.filter (fun x => (mk'' x : Orb) = o)
            have hsurj : Surjective (fun a : Asub => (⟨a.1, (mem_filter.mp a.2).2⟩ :
                  {x : K ⧸ H // (mk'' x : Orb) = o})) := fun ⟨y, hy⟩ =>
              ⟨⟨y, mem_filter.mpr ⟨by by_contra hna; exact hall ⟨y, hy, hna⟩, hy⟩⟩, rfl⟩
            exact i_fn hoinf (Finite.of_surjective _ hsurj)
          rcases hex_out with ⟨y, hyo, hyA⟩; rcases exact' (hyo.trans hx₀_o.symm) with ⟨l, hlx⟩
          rcases s_wd hSL_cl l with ⟨wl, hwl, rfl⟩; by_cases hx₀A : x₀ ∈ A
          · have hwalk : ∀ ws : List L, (∀ u ∈ ws, u ∈ SL ∨ u⁻¹ ∈ SL) →
                ws.prod • x₀ ∉ A → ∃ z ∈ A, ∃ u ∈ UL, u • z ∉ A := by
              intro ws
              induction ws with
              | nil => intro _ hnot; exact False.elim (hnot (by simpa using hx₀A))
              | cons u us ihw =>
                intro hus hnot; by_cases hin : us.prod • x₀ ∈ A
                · have huU : u ∈ UL := by
                    rcases hus u List.mem_cons_self with h | h
                    · exact mem_union_left _ (hSL_fin.mem_toFinset.mpr h)
                    · exact mem_union_right _
                        (mem_image.mpr ⟨u⁻¹, hSL_fin.mem_toFinset.mpr h, inv_inv u⟩)
                  exact ⟨us.prod • x₀, hin, u, huU, by simpa [List.prod_cons, mul_smul] using hnot⟩
                · exact ihw (fun v hv => hus v (List.mem_cons_of_mem u hv)) hin
            have hnot_wl : wl.prod • x₀ ∉ A := by have hlx' : wl.prod • x₀ = y := hlx; rwa [hlx']
            rcases hwalk wl hwl hnot_wl with ⟨z, hzA, u, huU, huzA⟩
            refine ⟨insert (u • z) A, Finset.card_insert_of_notMem huzA ▸
                by rw [hAc],
              fun x hx => ?_, fun x hx => ?_⟩
            · rcases mem_insert.mp hx with rfl | h
              · rw [← hAo z hzA]; exact sound' ⟨u, rfl⟩
              · exact hAo x h
            · rcases mem_insert.mp hx with rfl | h
              · rw [Nat.succ_mul, ← add_assoc]; exact hstep_ball u huU (hAb z hzA)
              · rcases hAb x h with ⟨w, hw, hlw, hxe⟩
                exact ⟨w, hw, le_trans hlw (by rw [Nat.succ_mul]; omega), hxe⟩
          · refine ⟨insert x₀ A, Finset.card_insert_of_notMem hx₀A ▸
                by rw [hAc],
              fun x hx => ?_, fun x hx => ?_⟩
            · rcases mem_insert.mp hx with rfl | h
              · exact hx₀_o
              · exact hAo x h
            · rcases mem_insert.mp hx with rfl | h
              · rcases hx₀_b with ⟨w, hw, hlw, hxe⟩; exact ⟨w, hw, le_trans hlw (by omega), hxe⟩
              · rcases hAb x h with ⟨w, hw, hlw, hxe⟩
                exact ⟨w, hw, le_trans hlw (by rw [Nat.succ_mul]; omega), hxe⟩
      choose fA hfA using fun (o : Fo) => hgrow o.1 o.2 R₀
      let F : Finset (K ⧸ H) := Fo.attach.biUnion fA
      have hdisj : (Fo.attach : Set Fo).PairwiseDisjoint fA := fun o₁ _ o₂ _ hne =>
        Finset.disjoint_left.mpr fun x h₁ h₂ =>
          hne (Subtype.ext (((hfA o₁).2.1 x h₁).symm.trans ((hfA o₂).2.1 x h₂)))
      have hFc : F.card = Fo.card * (R₀ + 1) := by
        rw [Finset.card_biUnion hdisj]
        calc ∑ o ∈ Fo.attach, (fA o).card = ∑ _o ∈ Fo.attach, (R₀ + 1) :=
              sum_congr rfl fun o _ => (hfA o).1
          _ = Fo.card * (R₀ + 1) := by simp
      let n : ℕ := R₀ + R₀ * μ; have hFub : F.card ≤ M * n := hM n (by omega) F fun x hx => by
        rcases mem_biUnion.mp hx with ⟨o, _, hxo⟩; exact (hfA o).2.2 x hxo
      have hn_le : M * n ≤ 2 * (M + 1) * μ * R₀ := by
        have h1 : M ≤ M + 1 := Nat.le_succ M; have h2 : 1 + μ ≤ 2 * μ := by omega
        calc M * n = M * ((1 + μ) * R₀) := by dsimp only [n]; ring
          _ ≤ (M + 1) * ((2 * μ) * R₀) := Nat.mul_le_mul h1 (Nat.mul_le_mul_right R₀ h2)
          _ = 2 * (M + 1) * μ * R₀ := by ring
      have hcomb : Fo.card * (R₀ + 1) ≤ 2 * (M + 1) * μ * R₀ := by omega
      have hlt : Fo.card * R₀ ≤ 2 * (M + 1) * μ * R₀ :=
        le_trans (Nat.mul_le_mul_left _ (Nat.le_succ R₀)) hcomb
      exact Nat.le_of_mul_le_mul_right hlt hR₀_pos
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  by_contra hinf_set
  rcases (Set.not_finite.mp hinf_set).exists_subset_card_eq (2 * (M + 1) * μ + 1)
    with ⟨Fo, hFo, hFc⟩
  have hle := hfin_bound Fo hFo; omega

private theorem lin_tower {K : Type*} [Group K]
    {H H₀ : Subgroup K} {S : Set K} (hSfin : S.Finite) (hSgen : closure S = ⊤)
    (hlin : HasLinearCosetGrowth H S) (hH₀le : H₀ ≤ H) (hH₀fin : Finite (H ⧸ H₀.subgroupOf H))
    (U : Subgroup K) (hU : H₀ ≤ U) :
    Finite (K ⧸ U) ∨ Finite (U ⧸ H₀.subgroupOf U) := by
  by_cases hKU : Finite (K ⧸ U)
  · exact Or.inl hKU
  · right
    by_contra hUH; have hKU_inf : Infinite (K ⧸ U) := not_finite_iff_infinite.mp hKU
    have hUH_inf : Infinite (U ⧸ H₀.subgroupOf U) := not_finite_iff_infinite.mp hUH
    rcases lin_fin hH₀le hH₀fin hlin with ⟨M, hM⟩; let M' : ℕ := M + 1
    rcases (@Set.infinite_univ (U ⧸ H₀.subgroupOf U) hUH_inf).exists_subset_card_eq (M' + 1)
      with ⟨Fu, _, hFuc⟩
    let eFu : Fin (M' + 1) ≃ Fu :=
      (Fintype.equivFinOfCardEq ((Fintype.card_coe Fu).trans hFuc)).symm
    let urep : Fin (M' + 1) → U := fun i => out (eFu i).1
    choose fw hfw using fun i : Fin (M' + 1) => s_wd hSgen (urep i).1
    let Ru : ℕ := univ.sup (fun i : Fin (M' + 1) => (fw i).length) + 1
    have hRu_pos : 1 ≤ Ru := Nat.succ_pos _; let N : ℕ := (M' + 1) * Ru
    have hex_dU : ∀ q : K ⧸ U, ∃ n : ℕ, ∃ w : List K,
        (∀ s ∈ w, s ∈ S ∨ s⁻¹ ∈ S) ∧ w.length = n ∧ q = mk w.prod := fun q =>
      inductionOn' q fun g => by
        rcases s_wd hSgen g with ⟨w, hw, rfl⟩; exact ⟨w.length, w, hw, rfl, rfl⟩
    let dU : K ⧸ U → ℕ := fun q => @Nat.find _ (Classical.decPred _) (hex_dU q)
    have hex_far : ∃ q : K ⧸ U, N ≤ dU q := by
      let Ssym : Finset K := hSfin.toFinset ∪ hSfin.toFinset.image Inv.inv
      let eS : Fin (Fintype.card Ssym) ≃ Ssym := (Fintype.equivFin Ssym).symm
      let Bfin : Finset (K ⧸ U) := ((Finset.range N).biUnion (fixWds (Fintype.card Ssym))).image
          (fun u => (mk (u.map (fun a => (eS a).1)).prod : K ⧸ U))
      by_contra hall; have hsurj : Surjective (fun b : Bfin => b.1) := fun q => by
        have hlt : dU q < N := by by_contra hge; exact hall ⟨q, by omega⟩
        rcases @Nat.find_spec _ (Classical.decPred _) (hex_dU q) with ⟨w, hw, hwl, hqe⟩
        have hlift : ∀ ws : List K, (∀ s ∈ ws, s ∈ S ∨ s⁻¹ ∈ S) →
            ∃ u : List (Fin (Fintype.card Ssym)), u.length = ws.length ∧
              (u.map (fun a => (eS a).1)).prod = ws.prod := by
          intro ws
          induction ws with
          | nil => intro _; exact ⟨[], rfl, rfl⟩
          | cons s rs ih =>
            intro hs; have hsS : s ∈ Ssym := by
              rcases hs s List.mem_cons_self with h | h
              · exact mem_union_left _ (hSfin.mem_toFinset.mpr h)
              · exact mem_union_right _ (mem_image.mpr ⟨s⁻¹, hSfin.mem_toFinset.mpr h, inv_inv s⟩)
            rcases ih (fun r hr => hs r (List.mem_cons_of_mem s hr)) with ⟨u, hl, hp⟩
            exact ⟨eS.symm ⟨s, hsS⟩ :: u, by simp [hl], by simp [hp]⟩
        rcases hlift w hw with ⟨u, hul, hup⟩; refine ⟨⟨q, mem_image.mpr ⟨u, mem_biUnion.mpr
          ⟨dU q, mem_range.mpr hlt, mem_fW.mpr (hul.trans hwl)⟩, ?_⟩⟩, rfl⟩
        rw [hup, hqe]
      exact i_fn hKU_inf (Finite.of_surjective _ hsurj)
    rcases hex_far with ⟨qfar, hqfar⟩; rcases @Nat.find_spec _ (Classical.decPred _) (hex_dU qfar)
      with ⟨wfar, hwfar, hwlfar, hqefar⟩
    have hwlf : N ≤ wfar.length := hwlfar.symm ▸ hqfar
    let wk : Fin (N + 1) → List K := fun k => wfar.drop (wfar.length - k.1)
    have hwk_len : ∀ k : Fin (N + 1), (wk k).length = k.1 := fun k => by
      have _ : k.1 ≤ wfar.length := le_trans (Nat.le_of_lt_succ k.2) hwlf; simp [wk]; omega
    have hwk_mem : ∀ (k : Fin (N + 1)) s, s ∈ wk k → s ∈ S ∨ s⁻¹ ∈ S :=
      fun k s hs => hwfar s (List.mem_of_mem_drop hs)
    have hwkD : ∀ k : Fin (N + 1), dU (mk (wk k).prod) = k.1 := fun k => by
      apply le_antisymm
      · exact @Nat.find_min' _ (Classical.decPred _) (hex_dU _) k.1 ⟨wk k, hwk_mem k, hwk_len k,
          rfl⟩
      · by_contra hlt; rcases @Nat.find_spec _ (Classical.decPred _) (hex_dU (mk (wk k).prod))
          with ⟨v, hv, hvl, hve⟩
        let pre : List K := wfar.take (wfar.length - k.1)
        have hrel : ((wk k).prod)⁻¹ * v.prod ∈ U := qeq.mp hve
        have hq' : qfar = mk (pre ++ v).prod := by
          rw [hqefar, List.prod_append]; have hsplit : wfar.prod = pre.prod * (wk k).prod := by
            conv_lhs => rw [← List.take_append_drop (wfar.length - k.1) wfar, List.prod_append]
          rw [hsplit]; apply qeq.mpr
          have hv' : (pre.prod * (wk k).prod)⁻¹ * (pre.prod * v.prod) =
              ((wk k).prod)⁻¹ * v.prod := by group
          rw [hv']; exact hrel
        have hmin := @Nat.find_min' _ (Classical.decPred _) (hex_dU qfar) (pre ++ v).length
          ⟨pre ++ v, fun s hs => by
            rcases List.mem_append.mp hs with h | h
            · exact hwfar s (List.mem_of_mem_take h)
            · exact hv s h, rfl, hq'⟩
        have hk_le : k.1 ≤ wfar.length := le_trans (Nat.le_of_lt_succ k.2) hwlf
        have hpl : pre.length = wfar.length - k.1 := by simp [pre]
        have hvl' : v.length < k.1 := by
          have : dU (mk (wk k).prod) < k.1 := by omega
          rw [hvl]; exact this
        have hmin' : wfar.length ≤ (pre ++ v).length := hwlfar.symm ▸ hmin
        rw [List.length_append, hpl] at hmin'; omega
    let pts : Fin (M' + 1) × Fin (N + 1) → K ⧸ H₀ := fun ik => mk ((wk ik.2).prod * (urep ik.1).1)
    have hpts_inj : Injective pts := by
      intro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ heq
      have hrel₀ : ((wk k₁).prod * (urep i₁).1)⁻¹ * ((wk k₂).prod * (urep i₂).1) ∈ H₀ := qeq.mp heq
      have hrelU : ((wk k₁).prod)⁻¹ * (wk k₂).prod ∈ U := by
        have hv : ((wk k₁).prod)⁻¹ * (wk k₂).prod =
            (urep i₁).1 * (((wk k₁).prod * (urep i₁).1)⁻¹ * ((wk k₂).prod * (urep i₂).1)) *
              (urep i₂).1⁻¹ := by group
        rw [hv]; exact U.mul_mem (U.mul_mem (urep i₁).2 (hU hrel₀)) (U.inv_mem (urep i₂).2)
      have hqU : (mk (wk k₁).prod : K ⧸ U) = mk (wk k₂).prod := qeq.mpr hrelU
      have hkeq : k₁ = k₂ := Fin.ext (by rw [← hwkD k₁, ← hwkD k₂, hqU]); subst hkeq
      have hrel_u : (urep i₁)⁻¹ * urep i₂ ∈ H₀.subgroupOf U := by
        change (urep i₁).1⁻¹ * (urep i₂).1 ∈ H₀; have hv : (urep i₁).1⁻¹ * (urep i₂).1 =
            ((wk k₁).prod * (urep i₁).1)⁻¹ * ((wk k₁).prod * (urep i₂).1) := by group
        rw [hv]; exact hrel₀
      have hqu : (eFu i₁).1 = (eFu i₂).1 := by
        have h1 : (mk (urep i₁) : U ⧸ H₀.subgroupOf U) = (eFu i₁).1 := out_eq _
        have h2 : (mk (urep i₂) : U ⧸ H₀.subgroupOf U) = (eFu i₂).1 := out_eq _
        rw [← h1, ← h2]; exact qeq.mpr hrel_u
      exact Prod.ext (eFu.injective (Subtype.ext hqu)) rfl
    let F : Finset (K ⧸ H₀) := univ.image pts; have hFc : F.card = (M' + 1) * (N + 1) := by
      rw [Finset.card_image_of_injective _ hpts_inj]; simp
    have hFub : F.card ≤ M * (N + Ru) := hM (N + Ru) (by omega) F fun x hx => by
      rcases mem_image.mp hx with ⟨⟨i, k⟩, _, rfl⟩; have hul : (fw i).length ≤ Ru :=
        le_trans (le_sup (f := fun j => (fw j).length) (mem_univ i)) (Nat.le_succ _)
      refine ⟨wk k ++ fw i, fun s hs => ?_, ?_, ?_⟩
      · rcases List.mem_append.mp hs with h | h
        · exact hwk_mem k s h
        · exact (hfw i).1 s h
      · rw [List.length_append, hwk_len k]; exact Nat.add_le_add (Nat.le_of_lt_succ k.2) hul
      · dsimp only [pts]; rw [List.prod_append, (hfw i).2]
    have hNdef : N = (M' + 1) * Ru := rfl; have hMdef : M' = M + 1 := rfl
    nlinarith

private def cmSub {G : Type*} [Group G] (A : Subgroup G)
    (_hApoly : IsPolycyclicByFinite A) : Subgroup G where
  carrier := {g : G | IsCommensurable A (A.map (conj g).toMonoidHom)}
  one_mem' := by
    have hf : Finite (A ⧸ (A ⊓ A).subgroupOf A) := Finite.of_surjective
      (fun _ : Unit => mk 1) fun q => inductionOn' q fun a =>
        ⟨(), qeq.mpr ⟨by simp, by simp⟩⟩
    have h1 : A.map (conj (1 : G)).toMonoidHom = A := by ext x; simp
    change IsCommensurable A (A.map (conj (1 : G)).toMonoidHom); rw [h1]; exact ⟨hf, hf⟩
  mul_mem' := fun {g₁ g₂} h₁ h₂ => by
    have hm : A.map (conj (g₁ * g₂)).toMonoidHom =
        (A.map (conj g₂).toMonoidHom).map (conj g₁).toMonoidHom := by
      rw [map_mul, MulEquiv.toMonoidHom_eq_coe, Subgroup.map_map]; rfl
    change IsCommensurable A (A.map (conj (g₁ * g₂)).toMonoidHom)
    rw [hm]; exact cm_tr h₁ (cm_cj _ _ g₁ h₂)
  inv_mem' := fun {g} h => by
    have h1 := cm_cj _ _ g⁻¹ (cm_sy h)
    rwa [Subgroup.map_map, show (conj g⁻¹).toMonoidHom.comp (conj g).toMonoidHom =
        MonoidHom.id G by ext x; change g⁻¹ * (g * x * g⁻¹) * (g⁻¹)⁻¹ = x; group,
      Subgroup.map_id] at h1

private theorem le_commensuratorSubgroup {K : Type*} [Group K] (H : Subgroup K)
    (hHpoly : IsPolycyclicByFinite H) : H ≤ cmSub H hHpoly := by
  intro h hh; have heq : H.map (conj h).toMonoidHom = H := by
    ext x
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ H.mul_mem (H.mul_mem hh hy) (H.inv_mem hh),
      fun hx => ⟨h⁻¹ * x * h, H.mul_mem (H.mul_mem (H.inv_mem hh) hx) hh, by group⟩⟩
  refine comm_lfin H hHpoly h ?_
  rw [heq, inf_idem]; exact Finite.of_surjective (fun _ : Unit => (mk 1 : H ⧸ H.subgroupOf H))
    (fun q => inductionOn' q fun x => ⟨(), qeq.mpr (by simp)⟩)

private theorem mem_commensuratorSubgroup_of_finite_orbit {K : Type*} [Group K]
    (H : Subgroup K) (hHpoly : IsPolycyclicByFinite H) (g : K)
    (hfin : Finite {x : K ⧸ H // (mk'' x : MulAction.orbitRel.Quotient H (K ⧸ H)) = mk'' (mk g)}) :
    g ∈ cmSub H hHpoly := by
  let _ := hfin
  let Hg := H.map (conj g).toMonoidHom; refine comm_lfin H hHpoly g ?_
  refine Finite.of_injective (fun q : H ⧸ (H ⊓ Hg).subgroupOf H => liftOn' q
        (fun h => (⟨mk (h.1 * g), sound' ⟨h, rfl⟩⟩ :
          {x : K ⧸ H // (mk'' x : MulAction.orbitRel.Quotient H (K ⧸ H)) = mk'' (mk g)}))
        (fun a b hab => Subtype.ext (by
          rcases (lr_s hab).2 with ⟨u, hu, hue⟩; have hue' : g * u * g⁻¹ = a.1⁻¹ * b.1 := hue
          apply qeq.mpr
          have hv : (a.1 * g)⁻¹ * (b.1 * g) = u := by
            have : u = g⁻¹ * (a.1⁻¹ * b.1) * g := by rw [← hue']; group
            rw [this]; group
          rw [hv]; exact hu)))
    (fun q₁ q₂ hq => inductionOn₂' q₁ q₂ (fun a b hab => by
      have h1 : (mk (a.1 * g) : K ⧸ H) = mk (b.1 * g) := congrArg Subtype.val hab
      have hm : (a.1 * g)⁻¹ * (b.1 * g) ∈ H := qeq.mp h1
      exact qeq.mpr ⟨H.mul_mem (H.inv_mem a.2) b.2, (a.1 * g)⁻¹ * (b.1 * g), hm, by
          change g * ((a.1 * g)⁻¹ * (b.1 * g)) * g⁻¹ = a.1⁻¹ * b.1; group⟩) hq)

/-- Virtual-fiber rigidity under linear coset growth and infinitely many double cosets
(answering Question 1.7 of Azuelos, 2024, negatively for all polycyclic-by-finite subgroups with
linear-growth Schreier graphs): if `K` is generated by a finite set `S`, `H ≤ K` is
polycyclic-by-finite with infinitely many double cosets `H g H`, and `K ⧸ H` has linear ball growth
with respect to `S`, then `H` is a virtual fiber subgroup of `K` and `K` is polycyclic-by-finite. -/
theorem virtualFiber_of_linearCosetGrowth_of_infiniteDoubleCosets {K : Type*} [Group K]
    (H : Subgroup K) (S : Set K) (hSfin : S.Finite) (hSgen : closure S = ⊤)
    (hHpoly : IsPolycyclicByFinite H) (hlin : HasLinearCosetGrowth H S)
    (hdc : HasInfiniteDoubleCosets H) :
    IsVirtualFiber H ∧ IsPolycyclicByFinite K := by
  let G₀ : Subgroup K := cmSub H hHpoly; have hHG₀ : H ≤ G₀ := le_commensuratorSubgroup H hHpoly
  have hG₀H_inf : Infinite (G₀ ⧸ H.subgroupOf G₀) := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    let Orb := MulAction.orbitRel.Quotient H (K ⧸ H)
    have hinf_fin := lin_orbs hSgen hlin H (pbf_fg hHpoly)
    let InfSet : Set Orb := {o : Orb | Infinite {x : K ⧸ H // (mk'' x : Orb) = o}}
    let _ : Finite InfSet := hinf_fin.to_subtype; let _ : Finite (G₀ ⧸ H.subgroupOf G₀) := hfin
    have hsurj : Surjective (Sum.elim (fun q : G₀ ⧸ H.subgroupOf G₀ => liftOn' q
              (fun g => (mk'' (mk g.1 : K ⧸ H) : Orb))
              (fun a b h => by
                have hq : (mk a.1 : K ⧸ H) = mk b.1 := qeq.mpr (lr_s h); rw [hq]))
          (fun o : InfSet => o.1)) := by
      intro o; by_cases hio : o ∈ InfSet
      · exact ⟨Sum.inr ⟨o, hio⟩, rfl⟩
      · have hfo : Finite {x : K ⧸ H // (mk'' x : Orb) = o} := not_infinite_iff_finite.mp hio
        refine inductionOn' o (fun x hfx => ?_) hfo
        refine inductionOn' x (fun g hfg => ?_) hfx
        have hgG₀ : g ∈ G₀ := mem_commensuratorSubgroup_of_finite_orbit H hHpoly g hfg
        exact ⟨Sum.inl (mk ⟨g, hgG₀⟩), rfl⟩
    exact i_fn hdc (Finite.of_surjective _ hsurj)
  have hHfin_self : Finite (H ⧸ H.subgroupOf H) :=
    Finite.of_surjective (fun _ : Unit => (mk 1 : H ⧸ H.subgroupOf H))
      (fun q => inductionOn' q fun x => ⟨(), qeq.mpr (by simp)⟩)
  have hKG₀_fin : Finite (K ⧸ G₀) :=
    (lin_tower hSfin hSgen hlin le_rfl hHfin_self G₀ hHG₀).resolve_right
      (fun hf => i_fn hG₀H_inf hf)
  let _ : Finite (K ⧸ G₀) := hKG₀_fin
  rcases schr_fg hSfin hSgen G₀ with ⟨S₀, hS₀fin, hS₀gen⟩; let H₀ : Subgroup G₀ := H.subgroupOf G₀
  have hlin₀ : HasLinearCosetGrowth H₀ S₀ := lin_sub hSgen hHG₀ hS₀fin hlin
  let eH : H ≃* H₀ :=
    { toFun := fun x => ⟨⟨x.1, hHG₀ x.2⟩, x.2⟩,
      invFun := fun y => ⟨y.1.1, y.2⟩, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl }
  have hH0p : IsPolycyclicByFinite H₀ := pbf_cg eH hHpoly
  have hH₀comm : IsCommensurated H₀ := by
    intro g; let _ : Finite (H ⧸ (H ⊓ H.map (conj g.1).toMonoidHom).subgroupOf H) := (g.2).1
    refine comm_lfin H₀ hH0p g ?_
    refine Finite.of_surjective
      (fun q : H ⧸ (H ⊓ H.map (conj g.1).toMonoidHom).subgroupOf H => liftOn' q
          (fun x => (mk (eH x) : H₀ ⧸ (H₀ ⊓ H₀.map (conj g).toMonoidHom).subgroupOf H₀))
          (fun a b h => by
            rcases (lr_s h).2 with ⟨u, hu, hue⟩; exact qeq.mpr ⟨(lr_s h).1, eH ⟨u, hu⟩, hu,
              Subtype.ext (show g.1 * u * g.1⁻¹ = a.1⁻¹ * b.1 from hue)⟩))
      (fun q => inductionOn' q fun y => ⟨mk (eH.symm y), by
        change mk (eH (eH.symm y)) = mk y; rw [eH.apply_symm_apply]⟩)
  rcases commensurated_polycyclicByFinite_virtually_normal H₀ S₀ hS₀fin hS₀gen hH0p hH₀comm
    (subexp_lin hlin₀) with ⟨H₁, hH₁le, hH₁N, hH₁fin⟩
  let _ : H₁.Normal := hH₁N; let _ : Finite (H₀ ⧸ H₁.subgroupOf H₀) := hH₁fin
  let Q := G₀ ⧸ H₁; let π : G₀ →* Q := mk' H₁
  have _ : Infinite Q := Infinite.of_surjective (fun q : Q => liftOn' q (fun g => (mk g : G₀ ⧸ H₀))
      (fun _ _ h => qeq.mpr (hH₁le (lr_m h))))
    (fun q => inductionOn' q fun g => ⟨π g, rfl⟩)
  let TQ : Set Q := π '' S₀; have hTQ_gen : closure TQ = ⊤ := by
    rw [eq_top_iff]; intro q _; refine inductionOn' q fun g => ?_
    have hg : g ∈ closure S₀ := hS₀gen ▸ mem_top g
    exact closure_induction (p := fun g _ => π g ∈ closure TQ)
      (fun t ht => subset_closure ⟨t, ht, rfl⟩)
      (by rw [map_one]; exact Subgroup.one_mem _)
      (fun _ _ _ _ h₁ h₂ => by rw [map_mul]; exact Subgroup.mul_mem _ h₁ h₂)
      (fun _ _ h₁ => by rw [map_inv]; exact Subgroup.inv_mem _ h₁) hg
  have hTQ_lin : HasLinearCosetGrowth (⊥ : Subgroup Q) TQ := by
    rcases lin_fin hH₁le hH₁fin hlin₀ with ⟨M₁, hM₁⟩
    let unbot : Q ⧸ (⊥ : Subgroup Q) → Q := fun q => liftOn' q id (fun a b h =>
        inv_mul_eq_one.mp (mem_bot.mp (lr_m (H := (⊥ : Subgroup Q)) h)))
    have hunbot_inj : Injective unbot := fun q₁ q₂ hq => inductionOn₂' q₁ q₂ (fun a b hab => by
        have h : a = b := hab; rw [h]) hq
    refine ⟨M₁, fun n hn F hF => ?_⟩
    rw [← Finset.card_image_of_injective F hunbot_inj]
    refine hM₁ n hn (F.image unbot) fun y hy => ?_
    rcases mem_image.mp hy with ⟨x, hx, rfl⟩; rcases hF x hx with ⟨wq, hwq, hlwq, rfl⟩
    have hlift : ∀ wb : List Q, (∀ s ∈ wb, s ∈ TQ ∨ s⁻¹ ∈ TQ) →
        ∃ w : List G₀, (∀ t ∈ w,
          t ∈ S₀ ∨ t⁻¹ ∈ S₀) ∧ w.length = wb.length ∧ π w.prod = wb.prod := by
      intro wb
      induction wb with
      | nil => intro _; exact ⟨[], fun _ h => False.elim (List.not_mem_nil h), rfl, map_one π⟩
      | cons s sb ih =>
        intro hs; rcases ih (fun r hr => hs r (List.mem_cons_of_mem s hr)) with ⟨w, hw, hl, hp⟩
        rcases hs s List.mem_cons_self with ⟨t, ht, rfl⟩ | ⟨t, ht, hte⟩
        · exact ⟨t :: w, fun r hr => (List.mem_cons.mp hr).elim (fun e => e ▸ Or.inl ht) (hw r),
            by simp [hl], by simp [map_mul, hp]⟩
        · have hse : π t⁻¹ = s := by rw [map_inv, hte, inv_inv]
          exact ⟨t⁻¹ :: w, fun r hr => (List.mem_cons.mp hr).elim
            (fun e => e ▸ Or.inr (by simpa using ht)) (hw r),
            by simp [hl], by simp [map_mul, hse, hp]⟩
    rcases hlift wq hwq with ⟨w, hw, hl, hp⟩; exact ⟨w, hw, hl ▸ hlwq, hp.symm⟩
  rcases linearGrowth_virtually_int TQ (hS₀fin.image π) hTQ_gen hTQ_lin
    with ⟨C₀, hC₀N, hC₀fin, ⟨eC₀⟩⟩
  let _ : C₀.Normal := hC₀N; let _ : Finite (Q ⧸ C₀) := hC₀fin
  let K₁ : Subgroup G₀ := C₀.comap π; have hH₁K₁ : H₁ ≤ K₁ := fun x hx => by
    change (mk x : Q) ∈ C₀; rw [(eq_one_iff x).mpr hx]; exact C₀.one_mem
  have _ : Finite (G₀ ⧸ K₁) := Finite.of_injective
    (fun q : G₀ ⧸ K₁ => liftOn' q (fun g => (mk (π g) : Q ⧸ C₀)) (fun a b h => qeq.mpr (by
        have hm : π (a⁻¹ * b) ∈ C₀ := lr_m (H := K₁) h; rwa [map_mul, map_inv] at hm)))
    (fun q₁ q₂ hq => inductionOn₂' q₁ q₂ (fun a b hab => by
      have h1 : (mk (π a) : Q ⧸ C₀) = mk (π b) := hab; have hm : (π a)⁻¹ * π b ∈ C₀ := qeq.mp h1
      apply qeq.mpr; change π (a⁻¹ * b) ∈ C₀; rwa [map_mul, map_inv]) hq)
  let K' : Subgroup K := K₁.map G₀.subtype; let H' : Subgroup K := H₁.map G₀.subtype
  have hH'H : H' ≤ H := by rintro _ ⟨x, hx, rfl⟩; exact hH₁le hx
  have hH'K' : H' ≤ K' := map_mono hH₁K₁; have _ : Finite (G₀ ⧸ K'.subgroupOf G₀) := by
    have heq : K'.subgroupOf G₀ = K₁ := by
      ext x; exact ⟨fun ⟨y, hy, hye⟩ => (show y = x from Subtype.ext hye) ▸ hy,
        fun hx => ⟨x, hx, rfl⟩⟩
    rwa [heq]
  have hK'fin : Finite (K ⧸ K') :=
    f_twr (G := K) (A := K') (B := G₀) (by rintro _ ⟨x, _, rfl⟩; exact x.2)
  have hH'fin : Finite (H ⧸ H'.subgroupOf H) := Finite.of_surjective
      (fun q : H₀ ⧸ H₁.subgroupOf H₀ => liftOn' q (fun y => (mk (eH.symm y) : H ⧸ H'.subgroupOf H))
          (fun a b h => qeq.mpr ⟨a⁻¹ * b, lr_s h, rfl⟩))
      (fun q => inductionOn' q fun x => ⟨mk (eH x), rfl⟩)
  have hH'K'N : (H'.subgroupOf K').Normal := ⟨fun x hx g => by
    rcases hx with ⟨u, hu, hux⟩; rcases g.2 with ⟨v, _, hvg⟩
    refine ⟨v * u * v⁻¹, hH₁N.conj_mem u hu v, ?_⟩
    change v.1 * u.1 * v.1⁻¹ = g.1 * x.1 * g.1⁻¹; have hu' : u.1 = x.1 := hux
    have hv' : v.1 = g.1 := hvg; rw [hu', hv']⟩
  let _ : (H'.subgroupOf K').Normal := hH'K'N
  have hK'G₀ : K' ≤ G₀ := by rintro _ ⟨u, _, rfl⟩; exact u.2
  let fKC : K' ⧸ H'.subgroupOf K' →* C₀ := lift (H'.subgroupOf K')
    { toFun := fun x => ⟨π ⟨x.1, hK'G₀ x.2⟩, by
        rcases x.2 with ⟨u, hu, hux⟩; have heu : (⟨x.1, hK'G₀ x.2⟩ : G₀) = u := Subtype.ext hux.symm
        rw [heu]; exact hu⟩
      map_one' := Subtype.ext (map_one π)
      map_mul' := fun a b => Subtype.ext (map_mul π ⟨a.1, hK'G₀ a.2⟩ ⟨b.1, hK'G₀ b.2⟩) }
    (fun x hx => Subtype.ext (by
      rcases hx with ⟨u, hu, hux⟩; have heu : (⟨x.1, hK'G₀ x.2⟩ : G₀) = u := Subtype.ext hux.symm
      change (mk (⟨x.1, hK'G₀ x.2⟩ : G₀) : Q) = 1; rw [heu]; exact (eq_one_iff u).mpr hu))
  have hfKC_bij : Bijective fKC := ⟨fun q₁ q₂ hq => inductionOn₂' q₁ q₂ (fun a b hab => by
      have h1 : π ⟨a.1, _⟩ = π ⟨b.1, _⟩ := congrArg Subtype.val hab
      exact qeq.mpr ⟨_, qeq.mp h1, rfl⟩) hq,
     fun ⟨q, hq⟩ => inductionOn' q (fun g hg => ⟨mk ⟨g.1, g, hg, rfl⟩, rfl⟩) hq⟩
  let eKC : (K' ⧸ H'.subgroupOf K') ≃* Multiplicative ℤ := (ofBijective fKC hfKC_bij).trans eC₀
  have hvf : IsVirtualFiber H := ⟨K', H', hH'H, hH'K', hK'fin, hH'fin, hH'K'N, ⟨eKC⟩⟩
  have hH'poly : IsPolycyclicByFinite (H'.subgroupOf K') := pbf_cg
      { toFun := fun x => ⟨⟨x.1.1, hH'K' x.2⟩, x.2⟩
        invFun := fun y => ⟨⟨y.1.1, hH'H y.2⟩, y.2⟩, left_inv := fun _ => rfl
        right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl }
      (pbf_sub hHpoly (H'.subgroupOf H))
  rcases hl_pbf hH'poly with ⟨h', hh'⟩; have hK'h : HasHirschLength K' (h' + 1) :=
    hl_ext (H'.subgroupOf K') hh' (hl_cg eKC.symm hl_int)
  let _ : Finite (K ⧸ K') := hK'fin
  exact ⟨hvf, pbf_of_hl (hl_fin K' hK'h)⟩

private theorem lZ_w {G : Type*} [Group G] {H : Subgroup G} {S : Set G}
    {c : ℕ} {f : G ⧸ H → ℤ} (hlip : ∀ s ∈ S, ∀ x : G ⧸ H, |f (s • x) - f x| ≤ (c : ℤ)) :
    ∀ (w : List G), (∀ t ∈ w, t ∈ S ∨ t⁻¹ ∈ S) → ∀ x : G ⧸ H,
      |f (w.prod • x) - f x| ≤ (c : ℤ) * (w.length : ℤ)
  | [], _, x => by simp
  | t :: ws, hws, x => by
    have ih := lZ_w hlip ws (fun r hr => hws r (List.mem_cons_of_mem t hr)) x
    have ht : |f (t • (ws.prod • x)) - f (ws.prod • x)| ≤ (c : ℤ) := by
      rcases hws t List.mem_cons_self with h | h
      · exact hlip t h (ws.prod • x)
      · have h1 := hlip t⁻¹ h (t • (ws.prod • x)); rw [inv_smul_smul, abs_sub_comm] at h1; exact h1
    rw [List.prod_cons, mul_smul, List.length_cons, Nat.cast_succ, mul_add, mul_one]
    have hsplit : f (t • (ws.prod • x)) - f x =
        (f (t • (ws.prod • x)) - f (ws.prod • x)) + (f (ws.prod • x) - f x) := by ring
    rw [hsplit]; exact le_trans (abs_add_le _ _) (by linarith)

private theorem lin_lipZ {G : Type*} [Group G]
    {H : Subgroup G} {S : Set G} (hlip : HasLipschitzZEmbedding H S) :
    HasLinearCosetGrowth H S := by
  rcases hlip with ⟨c, f, hinj, hstep⟩; let x₀ : G ⧸ H := mk 1
  refine ⟨2 * c + 1, fun n hn F hF => ?_⟩
  have hbd : ∀ x : F, |f x.1 - f x₀| ≤ (c : ℤ) * (n : ℤ) := fun ⟨x, hx⟩ => by
    rcases hF x hx with ⟨w, hw, hlw, rfl⟩; have h1 := lZ_w hstep w hw x₀
    have hsx : w.prod • x₀ = mk w.prod := by
      change (mk (w.prod * 1) : G ⧸ H) = mk w.prod; rw [mul_one]
    rw [hsx] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hlw) (Nat.cast_nonneg c))
  let idx : F → Fin ((2 * c + 1) * n) := fun x => ⟨(f x.1 - (f x₀ - (c : ℤ) * (n : ℤ))).toNat, by
      rcases abs_le.mp (hbd x) with ⟨hlo, hhi⟩
      have hcn : ((c * n : ℕ) : ℤ) = (c : ℤ) * (n : ℤ) := Nat.cast_mul c n; rw [← hcn] at hlo hhi ⊢
      have h1 : (f x.1 - (f x₀ - ((c * n : ℕ) : ℤ))).toNat < 2 * (c * n) + 1 := by omega
      have h2 : 2 * (c * n) + 1 ≤ (2 * c + 1) * n := by
        calc 2 * (c * n) + 1 ≤ 2 * (c * n) + n := Nat.add_le_add_left hn _
          _ = (2 * c + 1) * n := by ring
      omega⟩
  have hidx_inj : Injective idx := fun a b hab => by
    have hv := congrArg Fin.val hab; rcases abs_le.mp (hbd a) with ⟨hla, _⟩
    rcases abs_le.mp (hbd b) with ⟨hlb, _⟩
    have hnn_a : 0 ≤ f a.1 - (f x₀ - (c : ℤ) * (n : ℤ)) := by omega
    have hnn_b : 0 ≤ f b.1 - (f x₀ - (c : ℤ) * (n : ℤ)) := by omega
    have hfe : f a.1 = f b.1 := by
      have e1 := Int.toNat_of_nonneg hnn_a; have e2 := Int.toNat_of_nonneg hnn_b
      dsimp only [idx] at hv; omega
    exact Subtype.ext (hinj hfe)
  have hc := Fintype.card_le_of_injective idx hidx_inj
  simpa only [Fintype.card_coe, Fintype.card_fin] using hc

private theorem no_dc_comm {K : Type*} [Group K] (H : Subgroup K) (hHpoly : IsPolycyclicByFinite H)
    (hndc : ¬ HasInfiniteDoubleCosets H)
    (hinf : Infinite ((cmSub H hHpoly) ⧸ H.subgroupOf (cmSub H hHpoly))) : False := by
  let G₀ := cmSub H hHpoly; let Orb := MulAction.orbitRel.Quotient H (K ⧸ H)
  have _ : Finite Orb := not_infinite_iff_finite.mp hndc; let QG := G₀ ⧸ H.subgroupOf G₀
  let orbOf : QG → Orb := fun q => liftOn' q (fun g => (mk'' (mk g.1 : K ⧸ H) : Orb))
    (fun a b h => by
      have he : (mk a.1 : K ⧸ H) = mk b.1 := qeq.mpr (lr_s h); rw [he])
  have hfib_fin : ∀ o : Orb, Finite {q : QG // orbOf q = o} := fun o => by
    by_cases hex : ∃ q₀ : QG, orbOf q₀ = o
    · rcases hex with ⟨q₀, rfl⟩; refine inductionOn' q₀ fun g₀ => ?_
      let Hg₀ := H.map (conj g₀.1).toMonoidHom
      let _ : Finite (H ⧸ (H ⊓ Hg₀).subgroupOf H) := (g₀.2).1
      have horb_fin : Finite {x : K ⧸ H // (mk'' x : Orb) = mk'' (mk g₀.1)} := Finite.of_surjective
          (fun r : H ⧸ (H ⊓ Hg₀).subgroupOf H => liftOn' r
              (fun h => (⟨mk (h.1 * g₀.1), sound' ⟨h, rfl⟩⟩ : {x : K ⧸ H // (mk'' x : Orb) =
                  mk'' (mk g₀.1)}))
              (fun a b hab => Subtype.ext (by
                rcases (lr_s hab).2 with ⟨u, hu, hue⟩
                have hue' : g₀.1 * u * g₀.1⁻¹ = a.1⁻¹ * b.1 := hue; apply qeq.mpr
                have hv : (a.1 * g₀.1)⁻¹ * (b.1 * g₀.1) = u := by
                  have : u = g₀.1⁻¹ * (a.1⁻¹ * b.1) * g₀.1 := by rw [← hue']; group
                  rw [this]; group
                rw [hv]; exact hu)))
          (fun ⟨x, hx⟩ => by
            rcases exact' hx with ⟨h, rfl⟩; exact ⟨mk h, rfl⟩)
      let _ := horb_fin
      exact Finite.of_injective (fun q : {q : QG // orbOf q = orbOf (mk g₀)} =>
          (⟨mk (out q.1 : G₀).1, by
            have ho : (mk (out q.1) : QG) = q.1 := out_eq q.1
            have h1 := q.2; rw [← ho] at h1; exact h1⟩ :
            {x : K ⧸ H // (mk'' x : Orb) = mk'' (mk g₀.1)}))
        (fun a b hab => Subtype.ext (by
          have h1 : (mk (out a.1 : G₀).1 : K ⧸ H) = mk (out b.1 : G₀).1 := congrArg Subtype.val hab
          have hm : (out a.1 : G₀).1⁻¹ * (out b.1 : G₀).1 ∈ H := qeq.mp h1
          have ha : (mk (out a.1) : QG) = a.1 := out_eq a.1
          have hb : (mk (out b.1) : QG) = b.1 := out_eq b.1; rw [← ha, ← hb]; exact qeq.mpr hm))
    · have _ : IsEmpty {q : QG // orbOf q = o} := ⟨fun ⟨q, hq⟩ => hex ⟨q, hq⟩⟩; infer_instance
  have _ : Finite (Σ o : Orb, {q : QG // orbOf q = o}) := Finite.instSigma
  have hQGf : Finite QG := Finite.of_surjective
    (fun p : Σ o : Orb, {q : QG // orbOf q = o} => p.2.1)
    (fun q => ⟨⟨orbOf q, ⟨q, rfl⟩⟩, rfl⟩)
  exact i_fn hinf hQGf

private theorem comm_fin {K : Type*} [Group K]
    {H P : Subgroup K} (hHpoly : IsPolycyclicByFinite H) (hPpoly : IsPolycyclicByFinite P)
    (hle : P ≤ H) (hfin : Finite (H ⧸ P.subgroupOf H)) (g : K)
    (hg : g ∈ cmSub P hPpoly) : g ∈ cmSub H hHpoly := by
  let _ := hfin
  let Pg := P.map (conj g).toMonoidHom; let Hg := H.map (conj g).toMonoidHom
  let _ : Finite (P ⧸ (P ⊓ Pg).subgroupOf P) := hg.1
  have _ : Finite ((P.subgroupOf H) ⧸ ((P ⊓ Pg).subgroupOf H).subgroupOf (P.subgroupOf H)) :=
    Finite.of_surjective
      (fun q : P ⧸ (P ⊓ Pg).subgroupOf P => liftOn' q (fun x => mk ⟨⟨x.1, hle x.2⟩, x.2⟩)
          (fun _ _ h => qeq.mpr (lr_s h)))
      (fun q => inductionOn' q fun x => ⟨mk ⟨x.1.1, x.2⟩, rfl⟩)
  have _ : Finite (H ⧸ (P ⊓ Pg).subgroupOf H) :=
    f_twr (G := H) (A := (P ⊓ Pg).subgroupOf H) (B := P.subgroupOf H) (fun _ hx => hx.1)
  have hsub : P ⊓ Pg ≤ H ⊓ Hg := fun _ ⟨h1, h2⟩ => ⟨hle h1, map_mono hle h2⟩
  refine comm_lfin H hHpoly g (Finite.of_surjective (fun q : H ⧸ (P ⊓ Pg).subgroupOf H =>
      liftOn' q (fun x => (mk x : H ⧸ (H ⊓ Hg).subgroupOf H))
        (fun _ _ h => qeq.mpr (hsub (lr_s h))))
    (fun q => inductionOn' q fun x => ⟨mk x, rfl⟩))

private theorem ncomm_orb {K : Type*} [Group K]
    {H P : Subgroup K} (hPpoly : IsPolycyclicByFinite P) (hPH : P ≤ H) (g : K)
    (hinf : Infinite {x : K ⧸ H // (mk'' x : MulAction.orbitRel.Quotient P (K ⧸ H)) =
        mk'' (mk g)}) :
    g ∉ cmSub P hPpoly := by
  intro hg; let Pg := P.map (conj g).toMonoidHom; let _ : Finite (P ⧸ (P ⊓ Pg).subgroupOf P) := hg.1
  have hsurj : Surjective (fun q : P ⧸ (P ⊓ Pg).subgroupOf P => liftOn' q
          (fun p => (⟨mk (p.1 * g), sound' ⟨p, rfl⟩⟩ :
            {x : K ⧸ H // (mk'' x : MulAction.orbitRel.Quotient P (K ⧸ H)) = mk'' (mk g)}))
          (fun a b h => Subtype.ext (by
            rcases (lr_s h).2 with ⟨u, hu, hue⟩; have hue' : g * u * g⁻¹ = a.1⁻¹ * b.1 := hue
            apply qeq.mpr
            have hv : (a.1 * g)⁻¹ * (b.1 * g) = u := by
              have : u = g⁻¹ * (a.1⁻¹ * b.1) * g := by rw [← hue']; group
              rw [this]; group
            rw [hv]; exact hPH hu))) := fun ⟨x, hx⟩ => by
    rcases exact' hx with ⟨p, rfl⟩; exact ⟨mk p, rfl⟩
  exact i_fn hinf (Finite.of_surjective _ hsurj)

private def zIcc (a b : ℤ) : Finset ℤ :=
  (Finset.range (b - a + 1).toNat).image (fun k : ℕ => a + (k : ℤ))

private theorem mem_zIcc {a b x : ℤ} : x ∈ zIcc a b ↔ a ≤ x ∧ x ≤ b := by
  simp only [zIcc, mem_image, mem_range]; refine ⟨fun ⟨k, hk, hkx⟩ => ⟨by omega,
      by omega⟩,
    fun ⟨h1, h2⟩ => ⟨(x - a).toNat, by omega, by omega⟩⟩

private theorem card_zIcc (a b : ℤ) : (zIcc a b).card = (b - a + 1).toNat := by
  dsimp only [zIcc]; rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), card_range]

private theorem exit_pig {Mdc Lp C₁ : ℕ} (hLp : 1 ≤ Lp) (orb : Fin Mdc → ℤ → ℤ)
    (horb_lip : ∀ (t : Fin Mdc) (a : ℤ), |orb t (a + 1) - orb t a| ≤ (Lp : ℤ))
    (tf : ℕ → Fin Mdc) (af : ℕ → ℤ)
    (hstep : ∀ k : ℕ, |orb (tf (k + 1)) (af (k + 1)) - orb (tf k) (af k)| ≤ (C₁ : ℤ))
    (n : ℕ) (hinj_n : ∀ k ≤ 2 * Mdc * Lp, Injective (orb (tf (n + k)))) :
    ∃ (m d : ℕ), n ≤ m ∧ 1 ≤ d ∧ d ≤ 2 * Mdc * Lp ∧
      tf (m + d) = tf m ∧ |af (m + d) - af m| ≤ (2 * (2 * Mdc * Lp * C₁) : ℕ) := by
  let _ := hLp; let K₀ : ℕ := 2 * Mdc * Lp; let R : ℕ := K₀ * C₁; let z₀ : ℤ := orb (tf n) (af n)
  let In : Finset ℤ := zIcc (z₀ - (R : ℤ)) (z₀ + (R : ℤ))
  have hIn_card : In.card = 2 * R + 1 := by rw [card_zIcc]; omega
  have hZk_mem : ∀ k : Fin (K₀ + 1), orb (tf (n + k.1)) (af (n + k.1)) ∈ In := by
    intro ⟨k, hk⟩
    have hbd : ∀ j : ℕ, |orb (tf (n + j)) (af (n + j)) - z₀| ≤ (j : ℤ) * (C₁ : ℤ) := by
      intro j
      induction j with
      | zero => simp [z₀]
      | succ j ih =>
        have hs := hstep (n + j); rw [show n + j + 1 = n + (j + 1) by omega] at hs
        have hsp : orb (tf (n + (j + 1))) (af (n + (j + 1))) - z₀ =
            (orb (tf (n + (j + 1))) (af (n + (j + 1))) - orb (tf (n + j)) (af (n + j))) +
            (orb (tf (n + j)) (af (n + j)) - z₀) := by ring
        rw [hsp, Nat.cast_succ, add_mul, one_mul]; exact le_trans (abs_add_le _ _) (by linarith)
    have hle : (k : ℤ) * (C₁ : ℤ) ≤ (R : ℤ) := by
      dsimp only [R]; push_cast; exact mul_le_mul_of_nonneg_right (by omega) (Nat.cast_nonneg C₁)
    rcases abs_le.mp (le_trans (hbd k) hle) with ⟨hlo, hhi⟩
    exact mem_zIcc.mpr ⟨by linarith, by linarith⟩
  let Bn : Finset ℤ := zIcc (z₀ - (R : ℤ) - (Lp : ℤ)) (z₀ + (R : ℤ) + (Lp : ℤ)) \ In
  have hBn_sub : In ⊆ zIcc (z₀ - (R : ℤ) - (Lp : ℤ)) (z₀ + (R : ℤ) + (Lp : ℤ)) := fun x hx => by
      rcases mem_zIcc.mp hx with ⟨h1, h2⟩; exact mem_zIcc.mpr ⟨by omega, by omega⟩
  have hBn_card : Bn.card = 2 * Lp := by
    rw [Finset.card_sdiff_of_subset hBn_sub, card_zIcc, hIn_card]; omega
  have hex_exit : ∀ k : Fin (K₀ + 1),
      ∃ j : ℕ, orb (tf (n + k.1)) (af (n + k.1) + (j : ℤ)) ∉ In := fun k => by
    by_contra hall; have hmaps : ∀ j ∈ Finset.range (2 * R + 2),
        orb (tf (n + k.1)) (af (n + k.1) + (j : ℤ)) ∈ In := fun j _ => by
      by_contra hni; exact hall ⟨j, hni⟩
    have hinj : Set.InjOn (fun j : ℕ => orb (tf (n + k.1)) (af (n + k.1) + (j : ℤ)))
        (Finset.range (2 * R + 2) : Set ℕ) := fun j₁ _ j₂ _ he => by
      have h := hinj_n k.1 (by omega) he; omega
    have hcle := Finset.card_le_card_of_injOn _ hmaps hinj; rw [card_range, hIn_card] at hcle; omega
  let jk : Fin (K₀ + 1) → ℕ := fun k => Nat.find (hex_exit k)
  have hjk_pos : ∀ k : Fin (K₀ + 1), 1 ≤ jk k := fun k => by
    by_contra h0; have hjk0 : jk k = 0 := by omega
    have hspec : orb (tf (n + k.1)) (af (n + k.1) + ((jk k : ℕ) : ℤ)) ∉ In :=
      Nat.find_spec (hex_exit k)
    rw [hjk0, Nat.cast_zero, add_zero] at hspec; exact hspec (hZk_mem k)
  have hjk_le : ∀ k : Fin (K₀ + 1), jk k ≤ 2 * R + 1 := fun k => by
    have hmaps : ∀ j ∈ Finset.range (jk k),
        orb (tf (n + k.1)) (af (n + k.1) + (j : ℤ)) ∈ In := fun j hj => by
      have hlt : j < jk k := mem_range.mp hj; by_contra hni
      exact Nat.find_min (hex_exit k) hlt hni
    have hinj : Set.InjOn (fun j : ℕ => orb (tf (n + k.1)) (af (n + k.1) + (j : ℤ)))
        (Finset.range (jk k) : Set ℕ) := fun j₁ _ j₂ _ he => by
      have h := hinj_n k.1 (by omega) he; omega
    have hcle := Finset.card_le_card_of_injOn _ hmaps hinj; rwa [card_range, hIn_card] at hcle
  let βk : Fin (K₀ + 1) → ℤ := fun k => af (n + k.1) + (jk k : ℤ) - 1
  have hexit_Bn : ∀ k : Fin (K₀ + 1), orb (tf (n + k.1)) (βk k + 1) ∈ Bn := fun k => by
    have h1 : βk k + 1 = af (n + k.1) + (jk k : ℤ) := by dsimp only [βk]; ring
    have hnot : orb (tf (n + k.1)) (βk k + 1) ∉ In := h1 ▸ Nat.find_spec (hex_exit k)
    have hprev_lt : jk k - 1 < jk k := by have := hjk_pos k; omega
    have hprev : orb (tf (n + k.1)) (βk k) ∈ In := by
      have h2 : βk k = af (n + k.1) + ((jk k - 1 : ℕ) : ℤ) := by
        have := hjk_pos k; dsimp only [βk]; omega
      rw [h2]; by_contra hni; exact Nat.find_min (hex_exit k) hprev_lt hni
    rcases mem_zIcc.mp hprev with ⟨hlo, hhi⟩
    rcases abs_le.mp (horb_lip (tf (n + k.1)) (βk k)) with ⟨hs1, hs2⟩
    exact mem_sdiff.mpr ⟨mem_zIcc.mpr ⟨by omega, by omega⟩, hnot⟩
  let tag : Fin (K₀ + 1) → Fin Mdc × Bn :=
    fun k => (tf (n + k.1), ⟨orb (tf (n + k.1)) (βk k + 1), hexit_Bn k⟩)
  have hcard_lt : Fintype.card (Fin Mdc × Bn) < Fintype.card (Fin (K₀ + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, hBn_card, Fintype.card_fin]
    have hm : Mdc * (2 * Lp) = K₀ := by dsimp only [K₀]; ring
    omega
  rcases Fintype.exists_ne_map_eq_of_card_lt tag hcard_lt with ⟨k₁, k₂, hne, hteq⟩
  wlog hlt : k₁.1 < k₂.1 generalizing k₁ k₂
  · exact this k₂ k₁ hne.symm hteq.symm (by
      have : k₁.1 ≠ k₂.1 := fun h => hne (Fin.ext h); omega)
  have htf_eq : tf (n + k₁.1) = tf (n + k₂.1) := congrArg Prod.fst hteq
  have horb_eq : orb (tf (n + k₁.1)) (βk k₁ + 1) = orb (tf (n + k₁.1)) (βk k₂ + 1) := by
    have h := congrArg (fun p : Fin Mdc × Bn => p.2.1) hteq
    dsimp only [tag] at h; rwa [← htf_eq] at h
  have hβ_eq : βk k₁ = βk k₂ := by have h := hinj_n k₁.1 (by omega) horb_eq; omega
  have h1p := hjk_pos k₁; have h1u := hjk_le k₁; have h2p := hjk_pos k₂; have h2u := hjk_le k₂
  refine ⟨n + k₁.1, k₂.1 - k₁.1, by omega, by omega, by omega, ?_, ?_⟩
  · rw [show n + k₁.1 + (k₂.1 - k₁.1) = n + k₂.1 by omega]; exact htf_eq.symm
  · rw [show n + k₁.1 + (k₂.1 - k₁.1) = n + k₂.1 by omega, abs_le]; dsimp only [βk] at hβ_eq
    have hRcast : ((2 * (2 * Mdc * Lp * C₁) : ℕ) : ℤ) = 2 * (R : ℤ) := by
      dsimp only [R, K₀]; push_cast; ring
    rw [hRcast]; constructor <;> omega

private theorem nrk1 {K : Type*} [Group K]
    (H P : Subgroup K) (S : Set K) (hSgen : closure S = ⊤)
    (hHpoly : IsPolycyclicByFinite H) (hPH : P ≤ H) (hPN : (P.subgroupOf H).Normal)
    (hPfin : Finite (H ⧸ P.subgroupOf H)) (eP : P ≃* Multiplicative ℤ)
    (c : ℕ) (f : K ⧸ H → ℤ) (hfinj : Injective f)
    (hlip : ∀ s ∈ S, ∀ x : K ⧸ H, |f (s • x) - f x| ≤ (c : ℤ))
    (g : K) (hginf : Infinite {x : K ⧸ H // (mk'' x : MulAction.orbitRel.Quotient P (K ⧸ H)) =
        mk'' (mk g)})
    (hndc : ¬ HasInfiniteDoubleCosets H) : False := by
  let _ : Finite (H ⧸ P.subgroupOf H) := hPfin
  let _ : Fintype (H ⧸ P.subgroupOf H) := Fintype.ofFinite _
  let I : ℕ := Fintype.card (H ⧸ P.subgroupOf H); have hI_pos : 1 ≤ I := Fintype.card_pos
  have hPpoly : IsPolycyclicByFinite P := pbf_of_hl (hl_cg eP.symm hl_int)
  let p₀ : P := eP.symm (ofAdd 1)
  have hp₀_gen : ∀ p : P, ∃ a : ℤ, p₀.1 ^ a = p.1 := fun p => ⟨toAdd (eP p), by
      have h : p₀ ^ toAdd (eP p) = p := eP.injective (by
        rw [map_zpow]; dsimp only [p₀]; rw [eP.apply_symm_apply]; apply toAdd.injective
        change toAdd (eP p) • (1 : ℤ) = _; exact mul_one _)
      simpa [SubgroupClass.coe_zpow] using congrArg Subtype.val h⟩
  have hp₀_inj : Injective (fun a : ℤ => p₀.1 ^ a) := fun a₁ a₂ he => by
    have hp : p₀ ^ a₁ = p₀ ^ a₂ := Subtype.ext (by simpa [SubgroupClass.coe_zpow] using he)
    have hm := congrArg (fun x => toAdd (eP x)) hp
    simp only [map_zpow, p₀, eP.apply_symm_apply] at hm; have h1 : a₁ * 1 = a₂ * 1 := hm; omega
  have hgnc : g ∉ cmSub P hPpoly := ncomm_orb hPpoly hPH g hginf
  have hcpw : ∀ (x : K) (a b : ℤ), a ≠ 0 → x * p₀.1 ^ a * x⁻¹ = p₀.1 ^ b →
      x ∈ cmSub P hPpoly := by
    intro x a b ha heq; have hb : b ≠ 0 := fun hb0 => by
      rw [hb0, zpow_zero] at heq; have h1 : p₀.1 ^ a = p₀.1 ^ (0 : ℤ) := by
        rw [zpow_zero]; have : p₀.1 ^ a = x⁻¹ * (x * p₀.1 ^ a * x⁻¹) * x := by group
        rw [this, heq]; group
      exact ha (hp₀_inj h1)
    let Px := P.map (conj x).toMonoidHom
    let L : Subgroup (Multiplicative ℤ) := ((P ⊓ Px).subgroupOf P).map eP.toMonoidHom
    have hLne : L ≠ ⊥ := fun hbot => by
      have hm : p₀ ^ b ∈ (P ⊓ Px).subgroupOf P := ⟨(p₀ ^ b).2, p₀.1 ^ a, (p₀ ^ a).2, by
        simpa [SubgroupClass.coe_zpow, MulAut.conj_apply] using heq⟩
      have hL : eP (p₀ ^ b) ∈ L := ⟨p₀ ^ b, hm, rfl⟩; rw [hbot, mem_bot] at hL
      have hp1 : p₀.1 ^ b = p₀.1 ^ (0 : ℤ) := by
        rw [zpow_zero]; simpa [SubgroupClass.coe_zpow] using congrArg Subtype.val
          (eP.injective (hL.trans (map_one eP).symm))
      exact hb (hp₀_inj hp1)
    rcases (sub_int L).resolve_left hLne with ⟨hLfin, _⟩; let _ := hLfin
    refine comm_lfin P hPpoly x (Finite.of_injective (fun q : P ⧸ (P ⊓ Px).subgroupOf P => liftOn' q
        (fun p => (mk (eP p) : Multiplicative ℤ ⧸ L))
        (fun u v h => qeq.mpr ⟨u⁻¹ * v, lr_s h, by simp⟩))
      (fun q₁ q₂ hq => inductionOn₂' q₁ q₂ (fun u v huv => by
        have h1 : (mk (eP u) : Multiplicative ℤ ⧸ L) = mk (eP v) := huv
        rcases qeq.mp h1 with ⟨w, hw, hwe⟩; have hwe' : w = u⁻¹ * v := eP.injective (by
          have hwe1 : eP w = (eP u)⁻¹ * eP v := hwe; rw [hwe1, map_mul, map_inv])
        exact qeq.mpr (hwe' ▸ hw)) hq))
  let OrbH := MulAction.orbitRel.Quotient H (K ⧸ H)
  have _ : Finite OrbH := not_infinite_iff_finite.mp hndc
  let _ : Fintype OrbH := Fintype.ofFinite OrbH; let QHP := H ⧸ P.subgroupOf H
  let idxT := QHP × OrbH × QHP; let Mdc : ℕ := Fintype.card idxT
  let eIdx : Fin Mdc ≃ idxT := (Fintype.equivFin idxT).symm
  let urep : Fin Mdc → K := fun t => let p := eIdx t; (out p.1 : H).1⁻¹ * out (out p.2.1 : K ⧸ H) *
      (out p.2.2 : H).1
  have hPdc : ∀ x : K, ∃ (t : Fin Mdc) (a b : ℤ), x = p₀.1 ^ a * urep t * p₀.1 ^ b := by
    intro x; let o : OrbH := mk'' (mk x : K ⧸ H); have ho : (mk'' (out o) : OrbH) = o := out_eq o
    rcases exact' ho.symm with ⟨h₁, hh₁⟩; let g_o : K := out (out o : K ⧸ H)
    have hgo : (mk g_o : K ⧸ H) = out o := out_eq _
    have hh₁' : (mk (h₁.1 * g_o) : K ⧸ H) = mk x := by
      have hh₁'' : h₁.1 • (out o : K ⧸ H) = mk x := hh₁; rw [← hh₁'', ← hgo]; rfl
    have hh2m : (h₁.1 * g_o)⁻¹ * x ∈ H := qeq.mp hh₁'
    let h₂ : H := ⟨(h₁.1 * g_o)⁻¹ * x, hh2m⟩; let q₁ : QHP := mk h₁⁻¹; let q₂ : QHP := mk h₂
    have hr₁ : (out q₁)⁻¹ * h₁⁻¹ ∈ P.subgroupOf H := qo_m (P.subgroupOf H) h₁⁻¹
    have hr₂ : (out q₂)⁻¹ * h₂ ∈ P.subgroupOf H := qo_m (P.subgroupOf H) h₂
    have hp1m : h₁.1 * (out q₁ : H).1 ∈ P := by
      have hm : (out q₁ : H).1⁻¹ * h₁.1⁻¹ ∈ P := hr₁
      have hv : h₁.1 * (out q₁ : H).1 = ((out q₁ : H).1⁻¹ * h₁.1⁻¹)⁻¹ := by group
      rw [hv]; exact P.inv_mem hm
    rcases hp₀_gen ⟨h₁.1 * (out q₁ : H).1, hp1m⟩ with ⟨a, ha⟩
    rcases hp₀_gen ⟨((out q₂)⁻¹ * h₂).1, hr₂⟩ with ⟨b, hb⟩; let t : Fin Mdc := eIdx.symm (q₁, o, q₂)
    refine ⟨t, a, b, ?_⟩
    have ht : eIdx t = (q₁, o, q₂) := eIdx.apply_symm_apply _
    have hurep : urep t = (out q₁ : H).1⁻¹ * g_o * (out q₂ : H).1 := by dsimp only [urep]; rw [ht]
    have hb' : p₀.1 ^ b = (out q₂ : H).1⁻¹ * ((h₁.1 * g_o)⁻¹ * x) := hb; rw [hurep, ha, hb']; group
  choose tf af bf hdec using fun n : ℕ => hPdc (g * p₀.1 ^ n * g)
  rcases s_wd hSgen p₀.1 with ⟨wp, hwp, hwp_eq⟩; let Lp : ℕ := c * wp.length + 1
  have hLp : 1 ≤ Lp := Nat.succ_pos _; let x₀ : K ⧸ H := mk 1
  let orb : Fin Mdc → ℤ → ℤ := fun t a => f ((p₀.1 ^ a * urep t) • x₀)
  have horb_lip : ∀ (t : Fin Mdc) (a : ℤ), |orb t (a + 1) - orb t a| ≤ (Lp : ℤ) := by
    intro t a
    have hsm : (p₀.1 ^ (a + 1) * urep t) • x₀ = wp.prod • ((p₀.1 ^ a * urep t) • x₀) := by
      rw [hwp_eq, ← mul_smul]; have hv : p₀.1 ^ (a + 1) * urep t = p₀.1 * (p₀.1 ^ a * urep t) := by
        rw [add_comm a 1, _root_.zpow_add, zpow_one, mul_assoc]
      rw [hv]
    dsimp only [orb]; rw [hsm]; have h1 := lZ_w hlip wp hwp ((p₀.1 ^ a * urep t) • x₀)
    have h2 : (c : ℤ) * (wp.length : ℤ) ≤ (Lp : ℤ) := by dsimp only [Lp]; push_cast; omega
    exact le_trans h1 h2
  have hZn_eq : ∀ n : ℕ, orb (tf n) (af n) = f ((g * p₀.1 ^ n * g) • x₀) := fun n => by
    have hpx : (p₀.1 ^ bf n) • x₀ = x₀ := qeq.mpr (by
      change (p₀.1 ^ bf n * 1)⁻¹ * 1 ∈ H; simp [hPH (P.zpow_mem p₀.2 (bf n))])
    have hsm : (g * p₀.1 ^ n * g) • x₀ = (p₀.1 ^ af n * urep (tf n)) • x₀ := by
      rw [hdec n, mul_smul, hpx]
    rw [hsm]
  rcases s_wd hSgen (g * p₀.1 * g⁻¹) with ⟨wgp, hwgp, hwgp_eq⟩; let C₁ : ℕ := c * wgp.length + 1
  have hZn_step : ∀ k : ℕ, |orb (tf (k + 1)) (af (k + 1)) - orb (tf k) (af k)| ≤ (C₁ : ℤ) := by
    intro k; rw [hZn_eq, hZn_eq]
    have hsm : (g * p₀.1 ^ (k + 1) * g) • x₀ = wgp.prod • ((g * p₀.1 ^ k * g) • x₀) := by
      rw [hwgp_eq, ← mul_smul]
      have hv : g * p₀.1 ^ (k + 1) * g = (g * p₀.1 * g⁻¹) * (g * p₀.1 ^ k * g) := by
        rw [pow_succ']; group
      rw [hv]
    rw [hsm]; have h1 := lZ_w hlip wgp hwgp ((g * p₀.1 ^ k * g) • x₀)
    have h2 : (c : ℤ) * (wgp.length : ℤ) ≤ (C₁ : ℤ) := by dsimp only [C₁]; push_cast; omega
    exact le_trans h1 h2
  have hZn_inj : Injective (fun n : ℕ => orb (tf n) (af n)) := by
    intro n₁ n₂ he; have he' : f ((g * p₀.1 ^ n₁ * g) • x₀) = f ((g * p₀.1 ^ n₂ * g) • x₀) := by
      rw [← hZn_eq, ← hZn_eq]; exact he
    have hxe := hfinj he'; have hrel : (p₀.1 ^ n₁ * g)⁻¹ * (p₀.1 ^ n₂ * g) ∈ H := by
      have h1 := qeq.mp hxe; have hv : (p₀.1 ^ n₁ * g)⁻¹ * (p₀.1 ^ n₂ * g) =
          (g * p₀.1 ^ n₁ * g * 1)⁻¹ * (g * p₀.1 ^ n₂ * g * 1) := by group
      rw [hv]; exact h1
    by_contra hne; let d : ℤ := (n₂ : ℤ) - (n₁ : ℤ); have hd0 : d ≠ 0 := by dsimp only [d]; omega
    have hpd_fix : g⁻¹ * p₀.1 ^ d * g ∈ H := by
      have hv : g⁻¹ * p₀.1 ^ d * g = (p₀.1 ^ n₁ * g)⁻¹ * (p₀.1 ^ n₂ * g) := by
        dsimp only [d]; rw [_root_.zpow_sub, zpow_natCast, zpow_natCast]; group
      rw [hv]; exact hrel
    let h_el : H := ⟨g⁻¹ * p₀.1 ^ d * g, hpd_fix⟩; have hpowP : h_el ^ I ∈ P.subgroupOf H := by
      have h1 : (mk h_el : H ⧸ P.subgroupOf H) ^ I = 1 := pow_card_eq_one; rw [← mk_pow] at h1
      simpa using qeq.mp h1
    have hconjP : g⁻¹ * p₀.1 ^ (d * (I : ℤ)) * g ∈ P := by
      have hv : g⁻¹ * p₀.1 ^ (d * (I : ℤ)) * g = (h_el ^ I).1 := by
        rw [SubmonoidClass.coe_pow, _root_.zpow_mul, zpow_natCast]; dsimp only [h_el]
        induction I with
        | zero => simp
        | succ m ih => rw [pow_succ (p₀.1 ^ d) m, pow_succ (g⁻¹ * p₀.1 ^ d * g) m, ← ih]; group
      rw [hv]; exact hpowP
    rcases hp₀_gen ⟨_, hconjP⟩ with ⟨b, hb⟩; have hgi : g⁻¹ ∈ cmSub P hPpoly :=
      hcpw g⁻¹ (d * (I : ℤ)) b (mul_ne_zero hd0 (by omega)) (by simpa using hb.symm)
    exact hgnc (by simpa using (cmSub P hPpoly).inv_mem hgi)
  have horb_dich : ∀ t : Fin Mdc, Injective (orb t) ∨ (Set.range (orb t)).Finite := by
    intro t; by_cases hinj : Injective (orb t)
    · exact Or.inl hinj
    · right
      have hex : ∃ m : ℕ, 1 ≤ m ∧ ∀ a : ℤ, orb t (a + (m : ℤ)) = orb t a := by
        have hne : ∃ a₁ a₂ : ℤ, a₁ ≠ a₂ ∧ orb t a₁ = orb t a₂ := by
          by_contra hall; exact hinj fun a₁ a₂ he => by by_contra h; exact hall ⟨a₁, a₂, h, he⟩
        rcases hne with ⟨a₁, a₂, hne12, he12⟩; let m : ℕ := (a₂ - a₁).natAbs
        have hm_pos : 1 ≤ m := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne12.symm)
        have hpmF : (p₀.1 ^ (m : ℤ) * urep t) • x₀ = urep t • x₀ := by
          have heq_x := hfinj he12; have hrel : (urep t)⁻¹ * p₀.1 ^ (a₂ - a₁) * urep t ∈ H := by
            have h1 := qeq.mp heq_x; have hv : (urep t)⁻¹ * p₀.1 ^ (a₂ - a₁) * urep t =
                (p₀.1 ^ a₁ * urep t * 1)⁻¹ * (p₀.1 ^ a₂ * urep t * 1) := by
              rw [_root_.zpow_sub]; group
            rw [hv]; exact h1
          have hrel_m : (urep t)⁻¹ * p₀.1 ^ (m : ℤ) * urep t ∈ H := by
            rcases Int.natAbs_eq (a₂ - a₁) with he | he
            · dsimp only [m]; rwa [← he]
            · have : (m : ℤ) = -(a₂ - a₁) := by dsimp only [m]; omega
              rw [this, _root_.zpow_neg]; have hv : (urep t)⁻¹ * (p₀.1 ^ (a₂ - a₁))⁻¹ * urep t =
                  ((urep t)⁻¹ * p₀.1 ^ (a₂ - a₁) * urep t)⁻¹ := by group
              rw [hv]; exact H.inv_mem hrel
          apply qeq.mpr
          have hv : (p₀.1 ^ (m : ℤ) * urep t * 1)⁻¹ * (urep t * 1) =
              ((urep t)⁻¹ * p₀.1 ^ (m : ℤ) * urep t)⁻¹ := by group
          change (p₀.1 ^ (m : ℤ) * urep t * 1)⁻¹ * (urep t * 1) ∈ H; rw [hv]; exact H.inv_mem hrel_m
        refine ⟨m, hm_pos, fun a => ?_⟩
        dsimp only [orb]; rw [_root_.zpow_add, mul_assoc, mul_smul, hpmF, ← mul_smul]
      rcases hex with ⟨m, hm_pos, hper⟩
      refine ((Finset.range m).finite_toSet.image (fun r : ℕ => orb t (r : ℤ))).subset ?_
      rintro _ ⟨a, rfl⟩; have hmz : (0 : ℤ) < (m : ℤ) := by omega
      let r : ℤ := a % (m : ℤ); let q : ℤ := a / (m : ℤ)
      have hstep_q : ∀ k : ℤ, orb t (r + k * (m : ℤ)) = orb t r := fun k => by
        induction k using Int.induction_on with
        | zero => simp
        | succ k ih => rw [add_mul, one_mul, ← add_assoc, hper, ih]
        | pred k ih =>
          have h1 := hper (r + (-(k : ℤ) - 1) * (m : ℤ))
          have h2 : r + (-(k : ℤ) - 1) * (m : ℤ) + (m : ℤ) = r + -(k : ℤ) * (m : ℤ) := by ring
          rw [h2, ih] at h1; exact h1.symm
      have ha_eq : a = r + q * (m : ℤ) := by
        have := Int.mul_ediv_add_emod a (m : ℤ); dsimp only [r, q]; linarith
      have hr0 : 0 ≤ r := Int.emod_nonneg a (by omega)
      have hrlt : r < (m : ℤ) := Int.emod_lt_of_pos a hmz
      refine ⟨r.toNat, mem_coe.mpr (mem_range.mpr (by omega)), ?_⟩
      change orb t (r.toNat : ℤ) = orb t a; rw [Int.toNat_of_nonneg hr0, ha_eq, hstep_q q]
  let BadZ : Set ℤ := ⋃ (t : Fin Mdc) (_ : ¬ Injective (orb t)), Set.range (orb t)
  have hBadZ_fin : BadZ.Finite := Set.finite_iUnion fun t =>
    by_cases (fun h : Injective (orb t) => by simp [h])
      (fun h => Set.finite_iUnion fun _ => (horb_dich t).resolve_left h)
  have hBadN_fin : {n : ℕ | orb (tf n) (af n) ∈ BadZ}.Finite := hBadZ_fin.preimage hZn_inj.injOn
  let Nbad : ℕ := hBadN_fin.toFinset.sup id + 1
  have hinj_from : ∀ k : ℕ, Nbad ≤ k → Injective (orb (tf k)) := fun k hk => by
    by_contra hni; have hmem : k ∈ hBadN_fin.toFinset := hBadN_fin.mem_toFinset.mpr
      (Set.mem_iUnion.mpr ⟨tf k, Set.mem_iUnion.mpr ⟨hni, af k, rfl⟩⟩)
    have hle : k ≤ hBadN_fin.toFinset.sup id := le_sup (f := id) hmem
    dsimp only [Nbad] at hk; omega
  let K₀ : ℕ := 2 * Mdc * Lp; let R : ℕ := K₀ * C₁
  have hex_n : ∀ s : ℕ, ∃ (m d : ℕ), Nbad + s ≤ m ∧ 1 ≤ d ∧ d ≤ K₀ ∧
      tf (m + d) = tf m ∧ |af (m + d) - af m| ≤ (2 * R : ℕ) := fun s =>
    exit_pig hLp orb horb_lip tf af hZn_step (Nbad + s)
      (fun k _ => hinj_from (Nbad + s + k) (by omega))
  choose fm fd hfmG hfdL hfdH hftE hfaB using hex_n
  let TagType := Fin Mdc × Fin (K₀ + 1) × zIcc (-(2 * (R : ℤ))) (2 * (R : ℤ))
  let tagN : ℕ → TagType := fun s => (tf (fm s), ⟨fd s, Nat.lt_succ_of_le (hfdH s)⟩,
      ⟨af (fm s + fd s) - af (fm s), by
        rcases abs_le.mp (hfaB s) with ⟨h1, h2⟩
        exact mem_zIcc.mpr ⟨by push_cast at h1; omega, by push_cast at h2; omega⟩⟩)
  have hbf_uniq : ∀ m₁ m₂ : ℕ, tf m₁ = tf m₂ → bf m₁ = bf m₂ → m₁ = m₂ := by
    intro m₁ m₂ hte hbe; by_contra hne; have h1 := hdec m₁; have h2 := hdec m₂
    rw [← hte, ← hbe] at h2
    have hconj : g * p₀.1 ^ ((m₂ : ℤ) - (m₁ : ℤ)) * g⁻¹ = p₀.1 ^ (af m₂ - af m₁) := by
      have hlhs : g * p₀.1 ^ ((m₂ : ℤ) - (m₁ : ℤ)) * g⁻¹ =
          (g * p₀.1 ^ m₂ * g) * (g * p₀.1 ^ m₁ * g)⁻¹ := by
        rw [_root_.zpow_sub, zpow_natCast, zpow_natCast]; group
      rw [hlhs, h1, h2, _root_.zpow_sub]; group
    exact hgnc (hcpw g _ _ (by omega) hconj)
  let _ : Finite TagType := inferInstance
  rcases Finite.exists_infinite_fiber tagN with ⟨tg, htg_inf⟩
  have _ : Nonempty {s : ℕ // tagN s = tg} := @Infinite.nonempty _ htg_inf
  let s₁ := Classical.arbitrary {s : ℕ // tagN s = tg}
  have hex_pair : ∃ s_a s_b : ℕ, tagN s_a = tg ∧ tagN s_b = tg ∧ fm s_a ≠ fm s_b := by
    let B : ℕ := fm s₁.1 + 1; have hex_big : ∃ sb : {s : ℕ // tagN s = tg}, B ≤ sb.1 := by
      by_contra hall; have hinj : Injective (fun sb : {s : ℕ // tagN s = tg} =>
          (⟨sb.1, by by_contra h; exact hall ⟨sb, by omega⟩⟩ : Fin B)) :=
        fun a b h => Subtype.ext (congrArg Fin.val h)
      exact i_fn htg_inf (Finite.of_injective _ hinj)
    rcases hex_big with ⟨sb, hsb⟩; have hge := hfmG sb.1; exact ⟨s₁.1, sb.1, s₁.2, sb.2, by omega⟩
  rcases hex_pair with ⟨sa, sb, hta, htb, hfm_ne⟩
  have htab : tagN sa = tagN sb := hta.trans htb.symm; let m₁ : ℕ := fm sa; let m₂ : ℕ := fm sb
  let d : ℕ := fd sa; have hd_pos : 1 ≤ d := hfdL sa
  have hfd_eq : fd sb = d := congrArg (fun p : TagType => p.2.1.1) htab.symm
  have hτ₁ : tf m₂ = tf m₁ := congrArg (fun p : TagType => p.1) htab.symm
  have hτ₂ : tf (m₁ + d) = tf m₁ := hftE sa; have hτ₃ : tf (m₂ + d) = tf m₁ := by
    change tf (fm sb + d) = tf m₁; rw [← hfd_eq, hftE sb]; exact hτ₁
  have he_eq : af (m₁ + d) - af m₁ = af (m₂ + d) - af m₂ := by
    have h := congrArg (fun p : TagType => p.2.2.1) htab; simpa only [tagN, hfd_eq] using h
  have ha_diff : af (m₁ + d) - af (m₂ + d) = af m₁ - af m₂ := by omega
  have hbf_ne : bf m₂ - bf m₁ ≠ 0 := fun h0 => hfm_ne (hbf_uniq m₁ m₂ hτ₁.symm (by omega))
  let u := urep (tf m₁)
  have hd1 : g * p₀.1 ^ m₁ * g = p₀.1 ^ af m₁ * u * p₀.1 ^ bf m₁ := hdec m₁
  have hd2 : g * p₀.1 ^ m₂ * g = p₀.1 ^ af m₂ * u * p₀.1 ^ bf m₂ := by
    have h := hdec m₂; rwa [hτ₁] at h
  have hd3 : g * p₀.1 ^ (m₁ + d) * g = p₀.1 ^ af (m₁ + d) * u * p₀.1 ^ bf (m₁ + d) := by
    have h := hdec (m₁ + d); rwa [hτ₂] at h
  have hd4 : g * p₀.1 ^ (m₂ + d) * g = p₀.1 ^ af (m₂ + d) * u * p₀.1 ^ bf (m₂ + d) := by
    have h := hdec (m₂ + d); rwa [hτ₃] at h
  have heq_base : (g * p₀.1 ^ m₁ * g)⁻¹ * p₀.1 ^ (af m₁ - af m₂) * (g * p₀.1 ^ m₂ * g) =
      p₀.1 ^ (bf m₂ - bf m₁) := by
    have hu1 : u = (p₀.1 ^ af m₁)⁻¹ * (g * p₀.1 ^ m₁ * g) * (p₀.1 ^ bf m₁)⁻¹ := by rw [hd1]; group
    have hu2 : u = (p₀.1 ^ af m₂)⁻¹ * (g * p₀.1 ^ m₂ * g) * (p₀.1 ^ bf m₂)⁻¹ := by rw [hd2]; group
    rw [_root_.zpow_sub, _root_.zpow_sub]
    calc (g * p₀.1 ^ m₁ * g)⁻¹ * (p₀.1 ^ af m₁ * (p₀.1 ^ af m₂)⁻¹) * (g * p₀.1 ^ m₂ * g)
        = ((p₀.1 ^ af m₁)⁻¹ * (g * p₀.1 ^ m₁ * g))⁻¹ *
          (((p₀.1 ^ af m₂)⁻¹ * (g * p₀.1 ^ m₂ * g) * (p₀.1 ^ bf m₂)⁻¹) * p₀.1 ^ bf m₂) := by group
      _ = ((p₀.1 ^ af m₁)⁻¹ * (g * p₀.1 ^ m₁ * g))⁻¹ * (u * p₀.1 ^ bf m₂) := by rw [← hu2]
      _ = ((p₀.1 ^ af m₁)⁻¹ * (g * p₀.1 ^ m₁ * g))⁻¹ *
          (((p₀.1 ^ af m₁)⁻¹ * (g * p₀.1 ^ m₁ * g) * (p₀.1 ^ bf m₁)⁻¹) * p₀.1 ^ bf m₂) := by
            rw [hu1]
      _ = p₀.1 ^ bf m₂ * (p₀.1 ^ bf m₁)⁻¹ := by group
  have heq_shift : (g * p₀.1 ^ (m₁ + d) * g)⁻¹ * p₀.1 ^ (af m₁ - af m₂) *
      (g * p₀.1 ^ (m₂ + d) * g) = p₀.1 ^ (bf (m₂ + d) - bf (m₁ + d)) := by
    rw [← ha_diff]; have hu3 : u = (p₀.1 ^ af (m₁ + d))⁻¹ * (g * p₀.1 ^ (m₁ + d) * g) *
        (p₀.1 ^ bf (m₁ + d))⁻¹ := by rw [hd3]; group
    have hu4 : u = (p₀.1 ^ af (m₂ + d))⁻¹ * (g * p₀.1 ^ (m₂ + d) * g) *
        (p₀.1 ^ bf (m₂ + d))⁻¹ := by rw [hd4]; group
    rw [_root_.zpow_sub, _root_.zpow_sub]
    calc (g * p₀.1 ^ (m₁ + d) * g)⁻¹ * (p₀.1 ^ af (m₁ + d) * (p₀.1 ^ af (m₂ + d))⁻¹) *
          (g * p₀.1 ^ (m₂ + d) * g)
        = ((p₀.1 ^ af (m₁ + d))⁻¹ * (g * p₀.1 ^ (m₁ + d) * g))⁻¹ *
          (((p₀.1 ^ af (m₂ + d))⁻¹ * (g * p₀.1 ^ (m₂ + d) * g) *
            (p₀.1 ^ bf (m₂ + d))⁻¹) * p₀.1 ^ bf (m₂ + d)) := by group
      _ = ((p₀.1 ^ af (m₁ + d))⁻¹ * (g * p₀.1 ^ (m₁ + d) * g))⁻¹ *
          (u * p₀.1 ^ bf (m₂ + d)) := by rw [← hu4]
      _ = ((p₀.1 ^ af (m₁ + d))⁻¹ * (g * p₀.1 ^ (m₁ + d) * g))⁻¹ *
          (((p₀.1 ^ af (m₁ + d))⁻¹ * (g * p₀.1 ^ (m₁ + d) * g) *
            (p₀.1 ^ bf (m₁ + d))⁻¹) * p₀.1 ^ bf (m₂ + d)) := by rw [hu3]
      _ = p₀.1 ^ bf (m₂ + d) * (p₀.1 ^ bf (m₁ + d))⁻¹ := by group
  let r₀ : K := g⁻¹ * p₀.1 ^ d * g; have hr₀_conj : r₀⁻¹ * p₀.1 ^ (bf m₂ - bf m₁) * (r₀⁻¹)⁻¹ =
      p₀.1 ^ (bf (m₂ + d) - bf (m₁ + d)) := by
    rw [← heq_base, ← heq_shift]; have h1 : g * p₀.1 ^ (m₁ + d) * g = (g * p₀.1 ^ m₁ * g) * r₀ := by
      dsimp only [r₀]; rw [pow_add]; group
    have h2 : g * p₀.1 ^ (m₂ + d) * g = (g * p₀.1 ^ m₂ * g) * r₀ := by
      dsimp only [r₀]; rw [pow_add]; group
    rw [h1, h2]; group
  have hr₀_commP : r₀ ∈ cmSub P hPpoly := by
    have hri := hcpw r₀⁻¹ (bf m₂ - bf m₁) (bf (m₂ + d) - bf (m₁ + d)) hbf_ne hr₀_conj
    simpa using (cmSub P hPpoly).inv_mem hri
  have hr₀_commH : r₀ ∈ cmSub H hHpoly := comm_fin hHpoly hPpoly hPH hPfin r₀ hr₀_commP
  let G₀ := cmSub H hHpoly; have hr₀_pow_not_H : ∀ q : ℕ, 1 ≤ q → r₀ ^ q ∉ H := by
    intro q hq hmem; let h_el : H := ⟨r₀ ^ q, hmem⟩; have hpowP : h_el ^ I ∈ P.subgroupOf H := by
      have h1 : (mk h_el : H ⧸ P.subgroupOf H) ^ I = 1 := pow_card_eq_one; rw [← mk_pow] at h1
      simpa using qeq.mp h1
    have hconjP : g⁻¹ * p₀.1 ^ ((d * (q * I) : ℕ) : ℤ) * g ∈ P := by
      have hrp : ∀ k : ℕ, r₀ ^ k = g⁻¹ * p₀.1 ^ (d * k) * g := fun k => by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, ih, Nat.mul_succ, pow_add]; dsimp only [r₀]; group
      have hv : g⁻¹ * p₀.1 ^ ((d * (q * I) : ℕ) : ℤ) * g = (h_el ^ I).1 := by
        rw [zpow_natCast, SubmonoidClass.coe_pow]; dsimp only [h_el]; rw [← pow_mul, hrp (q * I)]
      rw [hv]; exact hpowP
    rcases hp₀_gen ⟨_, hconjP⟩ with ⟨b, hb⟩; have hdqI : ((d * (q * I) : ℕ) : ℤ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos hd_pos (Nat.mul_pos hq hI_pos)))
    have hgi := hcpw g⁻¹ _ b hdqI (by simpa using hb.symm)
    exact hgnc (by simpa using (cmSub P hPpoly).inv_mem hgi)
  have hG₀_inf : Infinite (G₀ ⧸ H.subgroupOf G₀) := Infinite.of_injective
    (fun n : ℕ => (mk ((⟨r₀, hr₀_commH⟩ : G₀) ^ n) : G₀ ⧸ H.subgroupOf G₀))
    (fun n₁ n₂ he => by
      by_contra hne
      wlog hlt : n₁ < n₂ generalizing n₁ n₂
      · exact this n₂ n₁ he.symm (Ne.symm hne) (by omega)
      have hm : r₀ ^ (n₂ - n₁) ∈ H := by
        have h1 : (r₀ ^ n₁)⁻¹ * r₀ ^ n₂ ∈ H := by
          have h0 : (⟨r₀, hr₀_commH⟩ ^ n₁)⁻¹ * ⟨r₀, hr₀_commH⟩ ^ n₂ ∈ H.subgroupOf G₀ := qeq.mp he
          change ((⟨r₀, hr₀_commH⟩ ^ n₁ : G₀).1)⁻¹ * (⟨r₀, hr₀_commH⟩ ^ n₂ : G₀).1 ∈ H at h0
          simpa only [SubmonoidClass.coe_pow] using h0
        have hv : r₀ ^ (n₂ - n₁) = (r₀ ^ n₁)⁻¹ * r₀ ^ n₂ := by
          have : n₂ = n₁ + (n₂ - n₁) := by omega
          conv_rhs => rw [this, pow_add]
          group
        rw [hv]; exact h1
      exact hr₀_pow_not_H (n₂ - n₁) (by omega) hm)
  exact no_dc_comm H hHpoly hndc hG₀_inf

private theorem ab_pf {A : Type*} [Group A] (hab : ∀ x y : A, x * y = y * x)
    (hfg : Group.FG A) (m : ℕ) (hm : 1 ≤ m) :
    ∃ M : Subgroup A, (∀ a : A, a ^ m ∈ M) ∧ (∀ x ∈ M, ∃ a : A, a ^ m = x) ∧ Finite (A ⧸ M) := by
  let _ : CommGroup A := { (inferInstance : Group A) with mul_comm := hab }
  let M : Subgroup A :=
  { carrier := {x | ∃ a : A, a ^ m = x}, one_mem' := ⟨1, one_pow m⟩,
    mul_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a * b, by rw [mul_pow, ha, hb]⟩,
    inv_mem' := fun ⟨a, ha⟩ => ⟨a⁻¹, by rw [inv_pow, ha]⟩ }
  refine ⟨M, fun a => ⟨a, rfl⟩, fun _ h => h, ?_⟩
  rcases Group.fg_iff.mp hfg with ⟨SA, hcl, hfin⟩
  let Sf : Finset A := hfin.toFinset
  have hxp : ∀ x : A ⧸ M, x ^ m = 1 := fun x => inductionOn' x fun a => by
    rw [← mk_pow]; exact (eq_one_iff _).mpr ⟨a, rfl⟩
  let ev : (Sf → Fin m) → A ⧸ M := fun f => ∏ s : Sf, (mk s.1 : A ⧸ M) ^ (f s).1
  refine Finite.of_surjective ev fun q => inductionOn' q fun a => ?_
  have hC : ∀ x ∈ closure SA, (mk x : A ⧸ M) ∈ Set.range ev := fun x hx =>
    closure_induction (p := fun x _ => (mk x : A ⧸ M) ∈ Set.range ev)
      (fun s hs => ⟨fun t => if t = ⟨s, hfin.mem_toFinset.mpr hs⟩ then ⟨1 % m, Nat.mod_lt 1 hm⟩
        else ⟨0, hm⟩, by
        dsimp only [ev]; rw [Fintype.prod_eq_single ⟨s, hfin.mem_toFinset.mpr hs⟩
          fun t ht => by simp [ht]]; simp only [↓reduceIte]
        rcases eq_or_lt_of_le hm with rfl | hlt
        · simp [← hxp (mk s)]
        · rw [Nat.mod_eq_of_lt hlt, pow_one]⟩)
      ⟨fun _ => ⟨0, hm⟩, by simp [ev]⟩
      (fun _ _ _ _ ⟨f₁, e₁⟩ ⟨f₂, e₂⟩ => ⟨fun t => ⟨((f₁ t).1 + (f₂ t).1) % m, Nat.mod_lt _ hm⟩, by
        rw [mk_mul, ← e₁, ← e₂]; dsimp only [ev]; rw [← prod_mul_distrib]
        refine prod_congr rfl fun t _ => ?_; rw [← pow_add]
        conv_rhs => rw [← Nat.div_add_mod ((f₁ t).1 + (f₂ t).1) m,
          pow_add, pow_mul, hxp, one_pow, one_mul]⟩)
      (fun _ _ ⟨f, ef⟩ => ⟨fun t => ⟨(m - (f t).1) % m, Nat.mod_lt _ hm⟩, by
        rw [mk_inv, ← ef]; refine eq_inv_of_mul_eq_one_left ?_
        dsimp only [ev]; rw [← prod_mul_distrib]; refine Finset.prod_eq_one fun t _ => ?_
        rw [← pow_add]; by_cases h0 : (f t).1 = 0
        · simp [h0]
        · rw [Nat.mod_eq_of_lt (by have := (f t).2; omega),
            Nat.sub_add_cancel (le_of_lt (f t).2), hxp]⟩) hx
  exact hC a (hcl ▸ mem_top a)

private theorem inf_dc_Z_rk2 {Kb : Type*} [Group Kb]
    {Hb Ps : Subgroup Kb} {Sb : Set Kb}
    (hSb_fin : Sb.Finite) (hSbg : closure Sb = ⊤)
    (hHbp : IsPolycyclicByFinite Hb) (hPsp : IsPolycyclicByFinite Ps)
    (hHbl : HasLinearCosetGrowth Hb Sb) (hKbi : Infinite (Kb ⧸ Hb))
    (hHbdc : ¬ HasInfiniteDoubleCosets Hb)
    (hPsHl : Ps ≤ Hb) (hPsN : (Ps.subgroupOf Hb).Normal)
    (hPsF : Finite (Hb ⧸ Ps.subgroupOf Hb))
    (hPsA : ∀ a b : Ps, a * b = b * a)
    (Nstab : Kb ⧸ Hb → Subgroup Ps)
    (hNstab : ∀ x p, p ∈ Nstab x ↔ p.1 • x = x)
    (g₁ g₂ : Kb)
    (hg₁_inf : Infinite {y : Kb ⧸ Hb //
      (mk'' y : MulAction.orbitRel.Quotient Ps (Kb ⧸ Hb)) = mk'' (mk g₁)})
    (hg₂_inf : Infinite {y : Kb ⧸ Hb //
      (mk'' y : MulAction.orbitRel.Quotient Ps (Kb ⧸ Hb)) = mk'' (mk g₂)})
    (hF12 : Finite (Ps ⧸ (Nstab (mk g₁) ⊔ Nstab (mk g₂) : Subgroup Ps))) : False := by
  let _ := hPsN; let _ := hPsF; let _ := hF12
  let N₁ : Subgroup Ps := Nstab (mk g₁); let N₂ : Subgroup Ps := Nstab (mk g₂)
  have _ : (N₁ ⊔ N₂ : Subgroup Ps).Normal :=
    ⟨fun x hx y => by rwa [hPsA y x, mul_inv_cancel_right]⟩
  let iFH : Fintype (Hb ⧸ Ps.subgroupOf Hb) := Fintype.ofFinite (Hb ⧸ Ps.subgroupOf Hb)
  let I : ℕ := @Fintype.card _ iFH
  have hI_pos : 1 ≤ I := @Fintype.card_pos _ iFH ⟨mk 1⟩
  have cent_fin : ∀ (g : Kb), Infinite {y : Kb ⧸ Hb //
        (mk'' y : MulAction.orbitRel.Quotient Ps (Kb ⧸ Hb)) = mk'' (mk g)} →
      let M : Subgroup Kb :=
        { carrier := {k : Kb | ∃ p ∈ Nstab (mk g), (p ^ I).1 = k},
          one_mem' := ⟨1, (Nstab _).one_mem, by rw [one_pow]; rfl⟩,
          mul_mem' := fun ⟨a, ha, ea⟩ ⟨b, hb, eb⟩ => ⟨a * b, (Nstab _).mul_mem ha hb, by
            rw [← ea, ← eb, Commute.mul_pow (hPsA a b) I]; rfl⟩,
          inv_mem' := fun ⟨a, ha, ea⟩ =>
            ⟨a⁻¹, (Nstab _).inv_mem ha, by rw [← ea, inv_pow]; rfl⟩ }
      Finite (Kb ⧸ Subgroup.centralizer M.carrier) := by
    intro g hgi M; let Cg : Subgroup Kb := Subgroup.centralizer M.carrier
    have hPsCg : Ps ≤ Cg := fun p hp m hm => by
      rcases hm with ⟨u, _, rfl⟩; exact congrArg Subtype.val (hPsA (u ^ I) ⟨p, hp⟩)
    have hconj_le : M ≤ Ps.map (conj g).toMonoidHom := by
      rintro _ ⟨u, hu, rfl⟩; have hfix : g⁻¹ * u.1 * g ∈ Hb := by
        have h1 := qeq.mp ((hNstab (mk g) u).mp hu)
        have hv : g⁻¹ * u.1 * g = ((u.1 * g)⁻¹ * g)⁻¹ := by group
        rw [hv]; exact Hb.inv_mem h1
      let h_el : Hb := ⟨g⁻¹ * u.1 * g, hfix⟩; have hpow : h_el ^ I ∈ Ps.subgroupOf Hb := by
        have h1 : (mk h_el : Hb ⧸ Ps.subgroupOf Hb) ^ I = 1 := @pow_card_eq_one _ _ iFH _
        rw [← mk_pow] at h1; exact (eq_one_iff _).mp h1
      refine ⟨(h_el ^ I).1, hpow, ?_⟩
      rw [SubmonoidClass.coe_pow, SubmonoidClass.coe_pow]
      change g * (g⁻¹ * u.1 * g) ^ I * g⁻¹ = u.1 ^ I
      induction I with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_succ, ← ih]; group
    have hPsgCg : Ps.map (conj g).toMonoidHom ≤ Cg := by
      rintro _ ⟨p, hp, rfl⟩ m hm; rcases hconj_le hm with ⟨q, hq, rfl⟩
      have hc : q * p = p * q := congrArg Subtype.val (hPsA ⟨q, hq⟩ ⟨p, hp⟩)
      change (g * q * g⁻¹) * (g * p * g⁻¹) = (g * p * g⁻¹) * (g * q * g⁻¹)
      have h1 : (g * q * g⁻¹) * (g * p * g⁻¹) = g * (q * p) * g⁻¹ := by group
      have h2 : (g * p * g⁻¹) * (g * q * g⁻¹) = g * (p * q) * g⁻¹ := by group
      rw [h1, h2, hc]
    have hCg_inf : Infinite (Cg ⧸ Ps.subgroupOf Cg) := by
      by_contra hcf; rw [not_infinite_iff_finite] at hcf; let _ := hcf
      let Psg := Ps.map (conj g).toMonoidHom
      have hPsg_fin : Finite (Psg ⧸ (Ps ⊓ Psg).subgroupOf Psg) := Finite.of_injective
        (fun q : Psg ⧸ (Ps ⊓ Psg).subgroupOf Psg => liftOn' q
          (fun x => (mk ⟨x.1, hPsgCg x.2⟩ : Cg ⧸ Ps.subgroupOf Cg))
          (fun _ _ h => qeq.mpr (lr_s h).1))
        (fun q₁ q₂ hq => inductionOn₂' q₁ q₂ (fun a b hab => by
          have h1 : a.1⁻¹ * b.1 ∈ Ps :=
            (@QuotientGroup.eq Cg _ (Ps.subgroupOf Cg)
              ⟨a.1, hPsgCg a.2⟩ ⟨b.1, hPsgCg b.2⟩).mp hab
          exact qeq.mpr ⟨h1, Psg.mul_mem (Psg.inv_mem a.2) b.2⟩) hq)
      let _ := hPsg_fin
      let e : Ps ≃* Psg := (conj g).subgroupMap Ps
      have hgi_comm : g⁻¹ ∈ cmSub Ps hPsp := comm_lfin Ps hPsp g⁻¹ (Finite.of_surjective
          (fun q : Psg ⧸ (Ps ⊓ Psg).subgroupOf Psg => liftOn' q (fun y => (mk (e.symm y) :
              Ps ⧸ (Ps ⊓ Ps.map (conj g⁻¹).toMonoidHom).subgroupOf Ps))
            (fun a b h => qeq.mpr (by
              have hv : (e.symm a).1⁻¹ * (e.symm b).1 = (e.symm (a⁻¹ * b)).1 := by
                change (e.symm a)⁻¹.1 * (e.symm b).1 = _; rw [map_mul, map_inv]; rfl
              refine ⟨by change (e.symm a).1⁻¹ * _ ∈ Ps; rw [hv]; exact (e.symm _).2,
                a.1⁻¹ * b.1, (lr_s h).1, ?_⟩
              have he : g * (e.symm (a⁻¹ * b)).1 * g⁻¹ = a.1⁻¹ * b.1 :=
                congrArg Subtype.val (e.apply_symm_apply (a⁻¹ * b))
              change g⁻¹ * (a.1⁻¹ * b.1) * (g⁻¹)⁻¹ = (e.symm a).1⁻¹ * (e.symm b).1
              rw [hv, ← he]; group)))
          (fun q => inductionOn' q fun x => ⟨mk (e x), by
            change mk (e.symm (e x)) = mk x; rw [e.symm_apply_apply]⟩))
      have hg_comm : g ∈ cmSub Ps hPsp := by
        have h1 := (cmSub Ps hPsp).inv_mem hgi_comm; rwa [inv_inv] at h1
      exact ncomm_orb hPsp hPsHl g hgi hg_comm
    exact (lin_tower hSb_fin hSbg hHbl hPsHl hPsF
      Cg hPsCg).resolve_right (fun hf => i_fn hCg_inf hf)
  let Msub : Kb → Subgroup Kb := fun g =>
    { carrier := {k : Kb | ∃ p ∈ Nstab (mk g), (p ^ I).1 = k}
      one_mem' := ⟨1, (Nstab _).one_mem, by rw [one_pow]; rfl⟩
      mul_mem' := fun ⟨a, ha, ea⟩ ⟨b, hb, eb⟩ => ⟨a * b, (Nstab _).mul_mem ha hb, by
        rw [← ea, ← eb, Commute.mul_pow (hPsA a b) I]; rfl⟩
      inv_mem' := fun ⟨a, ha, ea⟩ =>
        ⟨a⁻¹, (Nstab _).inv_mem ha, by rw [← ea, inv_pow]; rfl⟩ }
  have _ : Finite (Kb ⧸ Subgroup.centralizer (Msub g₁ : Set Kb)) := cent_fin g₁ hg₁_inf
  have _ : Finite (Kb ⧸ Subgroup.centralizer (Msub g₂ : Set Kb)) := cent_fin g₂ hg₂_inf
  let Ks : Subgroup Kb :=
    Subgroup.centralizer (Msub g₁ : Set Kb) ⊓ Subgroup.centralizer (Msub g₂ : Set Kb)
  have _ : Finite (Kb ⧸ Ks) := fin_inf _ _; let Hs : Subgroup Kb := Msub g₁ ⊔ Msub g₂
  have hHs_Ps : Hs ≤ Ps := sup_le (fun _ ⟨p, _, ep⟩ => ep ▸ (p ^ I).2)
    (fun _ ⟨p, _, ep⟩ => ep ▸ (p ^ I).2)
  have hHs_Hb : Hs ≤ Hb := le_trans hHs_Ps hPsHl
  have hpow_in_Hs : ∀ u ∈ (N₁ ⊔ N₂ : Subgroup Ps), (u ^ I).1 ∈ Hs := fun u hu => by
    rcases sup_dec (A := N₁) (B := N₂)
      (fun a ha b _ => by rwa [hPsA b a, mul_inv_cancel_right]) hu with ⟨a, ha, b, hb, rfl⟩
    rw [Commute.mul_pow (hPsA a b) I]
    exact Hs.mul_mem (mem_sup_left ⟨a, ha, rfl⟩) (mem_sup_right ⟨b, hb, rfl⟩)
  let iF12 : Fintype (Ps ⧸ (N₁ ⊔ N₂ : Subgroup Ps)) := Fintype.ofFinite _
  let J : ℕ := @Fintype.card _ iF12
  have hJ_pos : 1 ≤ J := @Fintype.card_pos _ iF12 ⟨mk 1⟩
  rcases ab_pf hPsA (pbf_fg hPsp)
    (J * I) (Nat.mul_pos hJ_pos hI_pos) with ⟨PsJI, _, hPsJI_mem, hPsJI_fin⟩
  let _ := hPsJI_fin
  have hJI_le : PsJI ≤ Hs.subgroupOf Ps := fun x hx => by
    rcases hPsJI_mem x hx with ⟨a, rfl⟩; have haJ : a ^ J ∈ N₁ ⊔ N₂ := by
      have h1 : (mk a : Ps ⧸ (N₁ ⊔ N₂ : Subgroup Ps)) ^ J = 1 := @pow_card_eq_one _ _ iF12 _
      rw [← mk_pow] at h1; exact (eq_one_iff _).mp h1
    rw [pow_mul]; exact hpow_in_Hs (a ^ J) haJ
  have _ : Finite (Ps ⧸ Hs.subgroupOf Ps) := Finite.of_surjective
    (fun q : Ps ⧸ PsJI => liftOn' q
      (fun p => (mk p : Ps ⧸ Hs.subgroupOf Ps))
      (fun _ _ h => qeq.mpr (hJI_le (lr_m h))))
    (fun q => inductionOn' q fun p => ⟨mk p, rfl⟩)
  have _ : Finite ((Ps.subgroupOf Hb) ⧸ (Hs.subgroupOf Hb).subgroupOf (Ps.subgroupOf Hb)) :=
    Finite.of_surjective
      (fun q : Ps ⧸ Hs.subgroupOf Ps => liftOn' q (fun p => mk ⟨⟨p.1, hPsHl p.2⟩, p.2⟩)
        (fun _ _ h => qeq.mpr (lr_s h)))
      (fun q => inductionOn' q fun x => ⟨mk ⟨x.1.1, x.2⟩, rfl⟩)
  have hHs_fin : Finite (Hb ⧸ Hs.subgroupOf Hb) :=
    f_twr (G := Hb) (A := Hs.subgroupOf Hb) (B := Ps.subgroupOf Hb) (fun _ hx => hHs_Ps hx)
  let _ := hHs_fin
  have hKs_comm_Hs : ∀ k ∈ Ks, ∀ h ∈ Hs, h * k = k * h := fun k ⟨hk₁, hk₂⟩ h hh => by
    let Ck : Subgroup Kb :=
      { carrier := {x : Kb | x * k = k * x},
        one_mem' := by simp,
        mul_mem' := fun {a b} ea eb => by
          change a * b * k = k * (a * b); rw [mul_assoc, eb, ← mul_assoc, ea, mul_assoc],
        inv_mem' := fun {a} ea => by
          calc a⁻¹ * k = a⁻¹ * (k * a) * a⁻¹ := by group
            _ = a⁻¹ * (a * k) * a⁻¹ := by rw [← ea]
            _ = k * a⁻¹ := by group }
    exact (sup_le (fun m hm => hk₁ m hm) (fun m hm => hk₂ m hm) : Hs ≤ Ck) hh
  let G₀ := cmSub Hb hHbp; have hKs_le_G₀ : Ks ≤ G₀ := fun k hk => by
    have hle_inf : Hs ≤ Hb ⊓ Hb.map (conj k).toMonoidHom := fun h hh =>
      ⟨hHs_Hb hh, h, hHs_Hb hh, by
        change k * h * k⁻¹ = h; rw [← hKs_comm_Hs k hk h hh]; group⟩
    exact comm_lfin Hb hHbp k (Finite.of_surjective
      (fun q : Hb ⧸ Hs.subgroupOf Hb => liftOn' q (fun x => (mk x :
          Hb ⧸ (Hb ⊓ Hb.map (conj k).toMonoidHom).subgroupOf Hb))
        (fun _ _ h => qeq.mpr (hle_inf (lr_s h))))
      (fun q => inductionOn' q fun x => ⟨mk x, rfl⟩))
  have _ : Finite (Kb ⧸ G₀) := Finite.of_surjective
    (fun q : Kb ⧸ Ks => liftOn' q (fun x => (mk x : Kb ⧸ G₀))
      (fun _ _ h => qeq.mpr (hKs_le_G₀ (lr_m h))))
    (fun q => inductionOn' q fun x => ⟨mk x, rfl⟩)
  have hG₀_inf : Infinite (G₀ ⧸ Hb.subgroupOf G₀) := by
    by_contra hgf; rw [not_infinite_iff_finite] at hgf; let _ := hgf
    exact i_fn hKbi (f_twr (G := Kb) (A := Hb) (B := G₀)
        (le_commensuratorSubgroup Hb hHbp))
  exact no_dc_comm Hb hHbp hHbdc hG₀_inf

private theorem inf_dc_Z {K : Type*} [Group K]
    (H : Subgroup K) (S : Set K) (hSfin : S.Finite) (hSgen : closure S = ⊤)
    (hHpoly : IsPolycyclicByFinite H) (hinf : Infinite (K ⧸ H))
    (hlip : HasLipschitzZEmbedding H S) : HasInfiniteDoubleCosets H := by
  by_contra hndc; let Ncore : Subgroup K := H.normalCore; have hNH : Ncore ≤ H := normalCore_le H
  let π : K →* K ⧸ Ncore := mk' Ncore; let Kb := K ⧸ Ncore; let Hb : Subgroup Kb := H.map π
  let Sb : Set Kb := π '' S; have hSb_fin : Sb.Finite := hSfin.image π
  have hSbg : closure Sb = ⊤ := by
    rw [eq_top_iff]; intro q _; refine inductionOn' q fun g => ?_
    exact closure_induction (p := fun g _ => π g ∈ closure Sb)
      (fun s hs => subset_closure ⟨s, hs, rfl⟩)
      (by rw [map_one]; exact Subgroup.one_mem _)
      (fun _ _ _ _ h₁ h₂ => by rw [map_mul]; exact Subgroup.mul_mem _ h₁ h₂)
      (fun _ _ h₁ => by rw [map_inv]; exact Subgroup.inv_mem _ h₁) (hSgen ▸ mem_top g)
  let cosEq : (Kb ⧸ Hb) ≃ (K ⧸ H) :=
    { toFun := fun q => liftOn' q
        (fun x => liftOn' x (fun g => (mk g : K ⧸ H)) (fun _ _ h => qeq.mpr (hNH (lr_m h))))
        (fun x y h => inductionOn₂' x y (fun a b hab => by
          rcases lr_m (H := Hb) hab with ⟨u, hu, hue⟩
          have hr : u⁻¹ * (a⁻¹ * b) ∈ Ncore := qeq.mp hue; apply qeq.mpr
          have hv : a⁻¹ * b = u * (u⁻¹ * (a⁻¹ * b)) := by group
          rw [hv]; exact H.mul_mem hu (hNH hr)) h),
      invFun := fun q => liftOn' q (fun g => (mk (π g) : Kb ⧸ Hb))
        (fun a b h => qeq.mpr ⟨a⁻¹ * b, lr_m h, by simp [map_mul, map_inv]⟩),
      left_inv := fun q => inductionOn' q fun x => inductionOn' x fun _ => rfl,
      right_inv := fun q => inductionOn' q fun _ => rfl }
  have hcos_smul : ∀ (g : K) (x : Kb ⧸ Hb), cosEq (π g • x) = g • cosEq x := fun g x =>
    inductionOn' x fun y => inductionOn' y fun _ => rfl
  have hHbC : ∀ k : Kb, (∀ x : Kb ⧸ Hb, k • x = x) → k = 1 := fun k hk =>
    inductionOn' k (fun g hg => (eq_one_iff g).mpr fun a => by
      have h1 : cosEq (π g • mk (π a⁻¹)) = cosEq (mk (π a⁻¹)) := congrArg cosEq (hg (mk (π a⁻¹)))
      rw [hcos_smul] at h1; have hm : (a⁻¹)⁻¹ * (g * a⁻¹) ∈ H := qeq.mp h1.symm
      simpa [mul_assoc] using hm) hk
  have hHbp : IsPolycyclicByFinite Hb := by
    let fH : H ⧸ Ncore.subgroupOf H →* Hb := lift (Ncore.subgroupOf H)
      { toFun := fun x => ⟨π x.1, x.1, x.2, rfl⟩
        map_one' := Subtype.ext (map_one π)
        map_mul' := fun a b => Subtype.ext (map_mul π a.1 b.1) }
      (fun x hx => Subtype.ext ((eq_one_iff x.1).mpr hx))
    have hbij : Bijective fH := ⟨fun q₁ q₂ hq => inductionOn₂' q₁ q₂ (fun a b hab => by
        have h1 : (mk a.1 : Kb) = mk b.1 := congrArg Subtype.val hab
        exact qeq.mpr ((@QuotientGroup.eq K _ Ncore a.1 b.1).mp h1)) hq,
       fun ⟨_, g, hg, rfl⟩ => ⟨mk ⟨g, hg⟩, rfl⟩⟩
    have _ : (Ncore.subgroupOf H).Normal :=
      ⟨fun x hx h => (normalCore_normal H).conj_mem x.1 hx h.1⟩
    exact pbf_cg (ofBijective fH hbij) (pbf_qt hHpoly (Ncore.subgroupOf H))
  have hKbi : Infinite (Kb ⧸ Hb) := Infinite.of_injective cosEq.symm cosEq.symm.injective
  rcases hlip with ⟨c, f₀, hf₀_inj, hf₀_lip⟩; let fb : Kb ⧸ Hb → ℤ := fun x => f₀ (cosEq x)
  have hfb_inj : Injective fb := hf₀_inj.comp cosEq.injective
  have hfb_lip : ∀ s ∈ Sb, ∀ x : Kb ⧸ Hb, |fb (s • x) - fb x| ≤ (c : ℤ) := by
    rintro _ ⟨s, hs, rfl⟩ x; dsimp only [fb]; rw [hcos_smul]; exact hf₀_lip s hs (cosEq x)
  have hHbl : HasLinearCosetGrowth Hb Sb := lin_lipZ ⟨c, fb, hfb_inj, hfb_lip⟩
  have hHbdc : ¬ HasInfiniteDoubleCosets Hb := fun hinf_b => hndc
    (@Infinite.of_surjective _ _ hinf_b (fun o : MulAction.orbitRel.Quotient H (K ⧸ H) =>
        liftOn' o (fun x => (mk'' (cosEq.symm x) : MulAction.orbitRel.Quotient Hb (Kb ⧸ Hb)))
          (fun a b ⟨h, hhab⟩ => sound' ⟨⟨π h.1, h.1, h.2, rfl⟩, cosEq.injective (by
              change cosEq (π h.1 • cosEq.symm b) = cosEq (cosEq.symm a)
              rw [hcos_smul, cosEq.apply_symm_apply, cosEq.apply_symm_apply]; exact hhab)⟩))
      (fun o => inductionOn' o fun x => ⟨mk'' (cosEq x), by
        change mk'' (cosEq.symm (cosEq x)) = mk'' x; rw [cosEq.symm_apply_apply]⟩))
  rcases pZ_core hHbp with ⟨P₀, hP₀N, hP₀fin, hP₀Z⟩; let P : Subgroup Kb := P₀.map Hb.subtype
  have hPHb : P ≤ Hb := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have hPsub : P.subgroupOf Hb = P₀ := by
    ext x; exact ⟨fun ⟨y, hy, hye⟩ => (show y = x from Subtype.ext hye) ▸ hy,
      fun hx => ⟨x, hx, rfl⟩⟩
  let _ : Finite (Hb ⧸ P.subgroupOf Hb) := hPsub.symm ▸ hP₀fin
  let eP₀ : P₀ ≃* P := equivMapOfInjective P₀ Hb.subtype Subtype.val_injective
  have hPZ : PlZ P := pZ_eqv eP₀ hP₀Z
  have hPpoly : IsPolycyclicByFinite P := pbf_cg eP₀ (pbf_sub hHbp P₀)
  let OrbP := MulAction.orbitRel.Quotient P (Kb ⧸ Hb); have _ : Finite OrbP := by
    have _ : Finite (MulAction.orbitRel.Quotient Hb (Kb ⧸ Hb)) :=
      not_infinite_iff_finite.mp hHbdc
    let _ : Fintype (Hb ⧸ P.subgroupOf Hb) := Fintype.ofFinite _
    have _ : (P.subgroupOf Hb).Normal := hPsub.symm ▸ hP₀N; refine Finite.of_surjective
      (fun qo : (Hb ⧸ P.subgroupOf Hb) × MulAction.orbitRel.Quotient Hb (Kb ⧸ Hb) =>
        (mk'' ((out qo.1 : Hb).1 • out qo.2) : OrbP))
      (fun op => inductionOn' op fun x => by
        let oh : MulAction.orbitRel.Quotient Hb (Kb ⧸ Hb) := mk'' x
        have hoh : (mk'' (out oh) : MulAction.orbitRel.Quotient Hb (Kb ⧸ Hb)) = oh := out_eq oh
        rcases exact' hoh.symm with ⟨h, hhx⟩; let q : Hb ⧸ P.subgroupOf Hb := mk h
        have hr : (out q)⁻¹ * h ∈ P.subgroupOf Hb := qo_m _ h
        have hp : h * (out q)⁻¹ ∈ P.subgroupOf Hb := by
          have hc := ‹(P.subgroupOf Hb).Normal›.conj_mem _ hr (out q)
          have hv : h * (out q)⁻¹ = out q * ((out q)⁻¹ * h) * (out q)⁻¹ := by group
          rwa [← hv] at hc
        have hrel : (mk'' x : OrbP) = mk'' ((out q : Hb).1 • out oh) :=
          sound' ⟨⟨(h * (out q)⁻¹).1, hp⟩, by
            change (h.1 * (out q : Hb).1⁻¹) • ((out q : Hb).1 • out oh) = x
            rw [← mul_smul, inv_mul_cancel_right]; exact hhx⟩
        exact ⟨(q, oh), hrel.symm⟩)
  let InfOP : Set OrbP := {o : OrbP | Infinite {x : Kb ⧸ Hb // (mk'' x : OrbP) = o}}
  have _ : Finite InfOP := Set.toFinite InfOP; have hPfg : Group.FG P := pbf_fg hPpoly
  rcases Group.fg_iff.mp hPfg with ⟨SP, hSPc, hSPf⟩
  choose fwP hfwP using fun p : P => s_wd hSbg p.1
  let LP : ℕ := hSPf.toFinset.sup (fun p => (fwP p).length) + 1
  have hstv : ∀ o : InfOP, ∃ Pj : Subgroup P, Finite (P ⧸ Pj) ∧ let Qj : Subgroup P :=
        { carrier := {p : P | p • out o.1 = out o.1}
          one_mem' := one_smul P _
          mul_mem' := fun {a b} h₁ h₂ => by change (a * b) • _ = _; rw [mul_smul, h₂, h₁]
          inv_mem' := fun {a} h₁ => by
            have h := congrArg (fun y => a⁻¹ • y) h₁; simpa [inv_smul_smul] using h.symm }
      ∃ _ : ((Qj ⊓ Pj).subgroupOf Pj).Normal,
        Nonempty ((Pj ⧸ (Qj ⊓ Pj).subgroupOf Pj) ≃* Multiplicative ℤ) := by
    intro o; let x₁ : Kb ⧸ Hb := out o.1; let Qj : Subgroup P :=
      { carrier := {p : P | p • x₁ = x₁},
        one_mem' := one_smul P x₁,
        mul_mem' := fun {a b} h₁ h₂ => by change (a * b) • _ = _; rw [mul_smul, h₂, h₁],
        inv_mem' := fun {a} h₁ => by
          have h := congrArg (fun y => a⁻¹ • y) h₁; simpa [inv_smul_smul] using h.symm }
    let orbMap : P ⧸ Qj → {x : Kb ⧸ Hb // (mk'' x : OrbP) = o.1} := fun q =>
      liftOn' q (fun p => ⟨p • x₁, by
          have ho : (mk'' x₁ : OrbP) = o.1 := out_eq o.1; rw [← ho]; exact sound' ⟨p, rfl⟩⟩)
        (fun a b h => Subtype.ext (by
          have hf : (a⁻¹ * b) • x₁ = x₁ := lr_m (H := Qj) h
          have := congrArg (fun y => a • y) hf; simpa [mul_smul] using this.symm))
    have horb_bij : Bijective orbMap := ⟨fun q₁ q₂ hq => inductionOn₂' q₁ q₂ (fun a b hab => by
        have h1 : a • x₁ = b • x₁ := congrArg Subtype.val hab
        apply qeq.mpr; change (a⁻¹ * b) • x₁ = x₁
        rw [mul_smul, ← h1, inv_smul_smul]) hq,
       fun ⟨x, hx⟩ => by
        have ho : (mk'' x₁ : OrbP) = o.1 := out_eq o.1
        rcases exact' (hx.trans ho.symm) with ⟨p, rfl⟩; exact ⟨mk p, rfl⟩⟩
    have hQj_inf : Infinite (P ⧸ Qj) := by
      by_contra hfin
      rw [not_infinite_iff_finite] at hfin
      let _ := hfin
      exact i_fn o.2 (Finite.of_surjective orbMap horb_bij.2)
    have hQj_lip : HasLipschitzZEmbedding Qj SP :=
      ⟨c * LP, fun q => fb (orbMap q).1, fun q₁ q₂ he =>
        horb_bij.1 (Subtype.ext (hfb_inj he)), fun p hp q =>
        inductionOn' q fun a => by
          change |fb ((p.1 * a.1) • x₁) - fb (a.1 • x₁)| ≤ ((c * LP : ℕ) : ℤ)
          rw [mul_smul, ← (hfwP p).2]; have h1 := lZ_w hfb_lip (fwP p) (hfwP p).1 (a.1 • x₁)
          have hpl : (fwP p).length ≤ LP := le_trans
            (le_sup (f := fun r => (fwP r).length) (hSPf.mem_toFinset.mpr hp))
            (Nat.le_succ _)
          exact le_trans h1 (by
            push_cast; exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hpl) (Nat.cast_nonneg c))⟩
    rcases (virtualFiber_of_linearCosetGrowth_of_infiniteDoubleCosets Qj SP hSPf hSPc
      (pbf_sub hPpoly Qj) (lin_lipZ hQj_lip)
      (idc_pbf hPpoly Qj hQj_inf)).1 with
      ⟨Pj, Qj', hQj'le, _, hPj_fin, hQj'_fin, hQj'N, heQP⟩
    rcases heQP with ⟨eQP⟩; let _ := hQj'N; let _ := hQj'_fin
    have hQj_eq : (Qj ⊓ Pj).subgroupOf Pj = Qj'.subgroupOf Pj := by
      refine le_antisymm (fun p hp => ?_) (fun p hp => ⟨hQj'le hp, p.2⟩)
      have _ : Finite (((Qj ⊓ Pj).subgroupOf Qj) ⧸
          (Qj'.subgroupOf Qj).subgroupOf ((Qj ⊓ Pj).subgroupOf Qj)) :=
        Finite.of_injective (fun q => liftOn' q (fun x => (mk x.1 : Qj ⧸ Qj'.subgroupOf Qj))
            (fun _ _ h => qeq.mpr (lr_s h)))
          (fun q₁ q₂ hq => inductionOn₂' q₁ q₂ (fun a b hab => by
            exact qeq.mpr ((@QuotientGroup.eq Qj _ (Qj'.subgroupOf Qj) a.1 b.1).mp hab)) hq)
      have _ : ((Qj'.subgroupOf Qj).subgroupOf ((Qj ⊓ Pj).subgroupOf Qj)).Normal :=
        ⟨fun x hx y => hQj'N.conj_mem ⟨x.1.1, x.2.2⟩ hx ⟨y.1.1, y.2.2⟩⟩
      let Qquot := ((Qj ⊓ Pj).subgroupOf Qj) ⧸
        (Qj'.subgroupOf Qj).subgroupOf ((Qj ⊓ Pj).subgroupOf Qj)
      let _ : Fintype Qquot := Fintype.ofFinite Qquot; let m : ℕ := Fintype.card Qquot
      have hm_pos : 0 < m := Fintype.card_pos; let pq : (Qj ⊓ Pj).subgroupOf Qj := ⟨⟨p.1, hp.1⟩, hp⟩
      have hpm : pq ^ m ∈ (Qj'.subgroupOf Qj).subgroupOf ((Qj ⊓ Pj).subgroupOf Qj) := by
        have h1 : (mk pq : Qquot) ^ m = 1 := pow_card_eq_one; rw [← mk_pow] at h1
        simpa using qeq.mp h1
      have hpm' : p ^ m ∈ Qj'.subgroupOf Pj := hpm; have hq1 : (eQP (mk p)) ^ m = 1 := by
        rw [← map_pow, ← mk_pow, (eq_one_iff (p ^ m)).mpr hpm', map_one]
      have he1 : mk p = (1 : Pj ⧸ Qj'.subgroupOf Pj) :=
        eQP.injective ((int_tf hm_pos hq1).trans (map_one eQP).symm)
      exact (eq_one_iff p).mp he1
    have hQsub : (Qj ⊓ Pj).subgroupOf Pj = Qj'.subgroupOf Pj := by
      ext p; exact ⟨fun hp => hQj_eq ▸ hp, fun hp => hQj_eq.symm ▸ hp⟩
    have hNQ : ((Qj ⊓ Pj).subgroupOf Pj).Normal := hQsub.symm ▸ hQj'N
    have eCongr : (Pj ⧸ (Qj ⊓ Pj).subgroupOf Pj) ≃* (Pj ⧸ Qj'.subgroupOf Pj) :=
      QuotientGroup.congr ((Qj ⊓ Pj).subgroupOf Pj) (Qj'.subgroupOf Pj) (MulEquiv.refl Pj)
        (by ext p; exact ⟨fun ⟨q, hq, hqe⟩ => hqe ▸ (hQsub ▸ hq),
          fun hp => ⟨p, hQsub.symm ▸ hp, rfl⟩⟩)
    exact ⟨Pj, hPj_fin, hNQ, ⟨eCongr.trans eQP⟩⟩
  choose fPj hfPf hfPQ using hstv
  let Pint : Subgroup P := ⨅ o : InfOP, fPj o; have _ : Finite (P ⧸ Pint) := fin_iInf fPj hfPf
  let PintHb : Subgroup Hb := (Pint.map P.subtype).subgroupOf Hb
  have _ : Finite ((P.subgroupOf Hb) ⧸ PintHb.subgroupOf (P.subgroupOf Hb)) := Finite.of_surjective
      (fun q : P ⧸ Pint => liftOn' q (fun p => mk ⟨⟨p.1, hPHb p.2⟩, p.2⟩)
        (fun a b h => qeq.mpr ⟨a⁻¹ * b, lr_m h, rfl⟩))
      (fun q => inductionOn' q fun x => ⟨mk ⟨x.1.1, x.2⟩, rfl⟩)
  have _ : Finite (Hb ⧸ PintHb) := f_twr (G := Hb) (A := PintHb) (B := P.subgroupOf Hb)
      (by rintro x ⟨p, _, hpx⟩; have he : p.1 = x.1 := hpx; change x.1 ∈ P; rw [← he]; exact p.2)
  let PsHb : Subgroup Hb := PintHb.normalCore
  have hPsHf : Finite (Hb ⧸ PsHb) := f_ncr PintHb; let _ := hPsHf
  let Ps : Subgroup Kb := PsHb.map Hb.subtype
  have hPsHl : Ps ≤ Hb := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have hPsP : Ps ≤ P := by
    rintro _ ⟨x, hx, rfl⟩; rcases normalCore_le PintHb hx with ⟨p, _, hpx⟩
    have hpe : p.1 = x.1 := hpx; change x.1 ∈ P; rw [← hpe]; exact p.2
  have hPsS : Ps.subgroupOf Hb = PsHb := by
    ext x; exact ⟨fun ⟨y, hy, hye⟩ => (show y = x from Subtype.ext hye) ▸ hy,
      fun hx => ⟨x, hx, rfl⟩⟩
  have hPsN : (Ps.subgroupOf Hb).Normal := hPsS.symm ▸ normalCore_normal PintHb
  have hPsF : Finite (Hb ⧸ Ps.subgroupOf Hb) := hPsS.symm ▸ hPsHf; let _ := hPsF
  have hPsPj : ∀ o : InfOP, Ps.subgroupOf P ≤ fPj o := fun o p hp => by
    rcases hp with ⟨x, hx, hxp⟩; rcases normalCore_le PintHb hx with ⟨p', hp', hp'x⟩
    have he : p = p' := Subtype.ext (hxp.symm.trans hp'x.symm); rw [he]; exact mem_iInf.mp hp' o
  have hPsT : ∀ p : Ps, ∀ n : ℕ, 0 < n → p ^ n = 1 → p = 1 := fun p n hn hpn => by
    have h1 : (⟨p.1, hPsP p.2⟩ : P) = 1 := pZ_tf hPZ hn
      (Subtype.ext (by simpa [SubmonoidClass.coe_pow] using congrArg Subtype.val hpn))
    exact Subtype.ext (show p.1 = 1 from congrArg Subtype.val h1)
  have hPsp : IsPolycyclicByFinite Ps := pbf_cg
      (equivMapOfInjective PsHb Hb.subtype Subtype.val_injective)
      (pbf_sub hHbp PsHb)
  let _ : Finite (P ⧸ Ps.subgroupOf P) := Finite.of_injective
    (fun q : P ⧸ Ps.subgroupOf P => liftOn' q
      (fun p => (mk ⟨p.1, hPHb p.2⟩ : Hb ⧸ Ps.subgroupOf Hb))
      (fun _ _ h => qeq.mpr (lr_s h)))
    (fun q₁ q₂ hq => inductionOn₂' q₁ q₂ (fun a b hab => by
      have h1 := (@QuotientGroup.eq Hb _ (Ps.subgroupOf Hb) ⟨a.1, hPHb a.2⟩ ⟨b.1, hPHb b.2⟩).mp hab
      exact qeq.mpr (show a.1⁻¹ * b.1 ∈ Ps from h1)) hq)
  let Nstab : (x : Kb ⧸ Hb) → Subgroup Ps := fun x =>
    { carrier := {p : Ps | p.1 • x = x}
      one_mem' := one_smul Kb x
      mul_mem' := fun {a b} h₁ h₂ => by change (a.1 * b.1) • x = x; rw [mul_smul, h₂, h₁]
      inv_mem' := fun {a} h₁ => by
        have h := congrArg (fun y => a.1⁻¹ • y) h₁; simpa [inv_smul_smul] using h.symm }
  let InfX : Set (Kb ⧸ Hb) := {x : Kb ⧸ Hb | Infinite {y : Kb ⧸ Hb // (mk'' y : OrbP) = mk'' x}}
  have hFXf : (InfXᶜ).Finite := by
    let FinOrbP : Set OrbP := {o : OrbP | Finite {y : Kb ⧸ Hb // (mk'' y : OrbP) = o}}
    have _ : Finite FinOrbP := Set.toFinite FinOrbP
    have _ : ∀ o : FinOrbP, Finite {y : Kb ⧸ Hb // (mk'' y : OrbP) = o.1} := fun o => o.2
    have _ : Finite (Σ o : FinOrbP, {y : Kb ⧸ Hb // (mk'' y : OrbP) = o.1}) := Finite.instSigma
    refine (Set.finite_range
      (fun p : Σ o : FinOrbP, {y : Kb ⧸ Hb // (mk'' y : OrbP) = o.1} => p.2.1)).subset ?_
    intro x hx
    have hfx : Finite {y : Kb ⧸ Hb // (mk'' y : OrbP) = mk'' x} := not_infinite_iff_finite.mp hx
    exact ⟨⟨⟨mk'' x, hfx⟩, ⟨x, rfl⟩⟩, rfl⟩
  have hInfX_ne : InfX.Nonempty := by
    by_contra hem; rw [Set.not_nonempty_iff_eq_empty] at hem
    have huniv : (InfXᶜ : Set (Kb ⧸ Hb)) = Set.univ := by rw [hem, Set.compl_empty]
    exact i_fn hKbi (Set.finite_univ_iff.mp (huniv ▸ hFXf))
  have hIXq : ∀ x ∈ InfX, ∃ _ : (Nstab x).Normal,
      Nonempty ((Ps ⧸ Nstab x) ≃* Multiplicative ℤ) ∧
      Infinite {y : Kb ⧸ Hb // (mk'' y : MulAction.orbitRel.Quotient Ps (Kb ⧸ Hb)) = mk'' x} := by
    intro x hx; let o : InfOP := ⟨mk'' x, hx⟩
    have ho : (mk'' (out o.1) : OrbP) = mk'' x := out_eq o.1; rcases exact' ho with ⟨p₀, hp₀x⟩
    rcases hfPQ o with ⟨hQN, ⟨eQ⟩⟩; let _ := hQN; let Pj := fPj o
    let Qj : Subgroup P :=
      { carrier := {p : P | p • out o.1 = out o.1},
        one_mem' := one_smul P _,
        mul_mem' := fun {a b} h₁ h₂ => by change (a * b) • _ = _; rw [mul_smul, h₂, h₁],
        inv_mem' := fun {a} h₁ => by
          have h := congrArg (fun y => a⁻¹ • y) h₁; simpa [inv_smul_smul] using h.symm }
    have hPsNP : (Ps.subgroupOf P).Normal :=
      ⟨fun u hu q => hPsN.conj_mem ⟨u.1, hPHb u.2⟩ hu ⟨q.1, hPHb q.2⟩⟩
    let θelt : Ps → Pj := fun s =>
      let hmem : p₀.1 * s.1 * p₀.1⁻¹ ∈ Ps :=
        hPsN.conj_mem ⟨s.1, hPHb (hPsP s.2)⟩ s.2 ⟨p₀.1, hPHb p₀.2⟩
      ⟨⟨p₀.1 * s.1 * p₀.1⁻¹, hPsP hmem⟩, hPsPj o hmem⟩
    let θ : Ps →* Multiplicative ℤ :=
      { toFun := fun s => eQ (mk (θelt s)),
        map_one' := by
          have hsub : θelt 1 = 1 :=
            Subtype.ext (Subtype.ext (by change p₀.1 * 1 * p₀.1⁻¹ = 1; group))
          rw [hsub, mk_one, map_one],
        map_mul' := fun a b => by
          have hsub : θelt (a * b) = θelt a * θelt b := Subtype.ext (Subtype.ext (by
              change p₀.1 * (a.1 * b.1) * p₀.1⁻¹ =
                p₀.1 * a.1 * p₀.1⁻¹ * (p₀.1 * b.1 * p₀.1⁻¹); group))
          rw [hsub, mk_mul, map_mul] }
    have hker : θ.ker = Nstab x := by
      ext s
      change θ s = 1 ↔ s.1 • x = x; have hθ1 : θ s = 1 ↔ θelt s ∈ (Qj ⊓ Pj).subgroupOf Pj :=
        ⟨fun h => (eq_one_iff (θelt s)).mp (eQ.injective (h.trans (map_one eQ).symm)),
         fun h => by change eQ (mk (θelt s)) = 1
                     rw [(eq_one_iff (θelt s)).mpr h, map_one]⟩
      rw [hθ1]; constructor
      · intro hs; have hfix : (p₀.1 * s.1 * p₀.1⁻¹) • out o.1 = out o.1 := hs.1
        have h1 := congrArg (fun y => p₀.1⁻¹ • y) hfix
        have h2 : s.1 • (p₀.1⁻¹ • out o.1) = p₀.1⁻¹ • out o.1 := by simpa [mul_smul] using h1
        have hpx : p₀.1⁻¹ • out o.1 = x := by
          rw [← hp₀x]; change p₀.1⁻¹ • (p₀.1 • x) = x; rw [inv_smul_smul]
        rwa [hpx] at h2
      · intro hs; refine ⟨?_, (θelt s).2⟩
        change (p₀.1 * s.1 * p₀.1⁻¹) • out o.1 = out o.1; have hpx : p₀.1⁻¹ • out o.1 = x := by
          rw [← hp₀x]; change p₀.1⁻¹ • (p₀.1 • x) = x; rw [inv_smul_smul]
        rw [mul_smul, mul_smul, hpx, hs]; exact hp₀x
    have hNnorm : (Nstab x).Normal := hker ▸ θ.normal_ker; let _ := hNnorm
    have hrange_ne : θ.range ≠ ⊥ := by
      intro hbot; have hNtop : Nstab x = ⊤ := eq_top_iff.mpr fun s _ => by
        rw [← hker]; change θ s = 1; have hm : θ s ∈ θ.range := ⟨s, rfl⟩; rwa [hbot, mem_bot] at hm
      have hsurj : Surjective (fun q : P ⧸ Ps.subgroupOf P => liftOn' q
              (fun p => (⟨p.1 • x, sound' ⟨p, rfl⟩⟩ : {y : Kb ⧸ Hb // (mk'' y : OrbP) = mk'' x}))
              (fun a b h => Subtype.ext (by
                have hs : (⟨(a⁻¹ * b).1, lr_s h⟩ : Ps) ∈ Nstab x := hNtop ▸ mem_top _
                have hf : (a.1⁻¹ * b.1) • x = x := hs; have := congrArg (fun y => a.1 • y) hf
                simpa [mul_smul] using this.symm))) := fun ⟨y, hy⟩ => by
        rcases exact' hy with ⟨p, rfl⟩; exact ⟨mk p, rfl⟩
      exact i_fn hx (Finite.of_surjective _ hsurj)
    rcases (sub_int θ.range).resolve_left hrange_ne with ⟨_, ⟨eR⟩⟩
    let ePs : (Ps ⧸ Nstab x) ≃* Multiplicative ℤ :=
      ((QuotientGroup.congr (Nstab x) θ.ker (MulEquiv.refl Ps) (by simp [hker])).trans
        (QuotientGroup.quotientKerEquivRange θ)).trans eR
    have horb_inf : Infinite {y : Kb ⧸ Hb //
        (mk'' y : MulAction.orbitRel.Quotient Ps (Kb ⧸ Hb)) = mk'' x} :=
      Infinite.of_injective
        (fun m : Multiplicative ℤ => let s : Ps := out (ePs.symm m); (⟨s.1 • x, sound' ⟨s, rfl⟩⟩ :
            {y : Kb ⧸ Hb // (mk'' y : MulAction.orbitRel.Quotient Ps (Kb ⧸ Hb)) = mk'' x}))
        (fun m₁ m₂ hm => by
          let s₁ : Ps := out (ePs.symm m₁); let s₂ : Ps := out (ePs.symm m₂)
          have h1 : s₁.1 • x = s₂.1 • x := congrArg Subtype.val hm
          have hmem : s₁⁻¹ * s₂ ∈ Nstab x := by
            change (s₁.1⁻¹ * s₂.1) • x = x; rw [mul_smul, ← h1, inv_smul_smul]
          have hqe : (mk s₁ : Ps ⧸ Nstab x) = mk s₂ := qeq.mpr hmem
          have hs1 : (mk s₁ : Ps ⧸ Nstab x) = ePs.symm (ofAdd m₁) := out_eq _
          have hs2 : (mk s₂ : Ps ⧸ Nstab x) = ePs.symm (ofAdd m₂) := out_eq _; rw [hs1, hs2] at hqe
          exact ePs.symm.injective hqe)
    exact ⟨hNnorm, ⟨ePs⟩, horb_inf⟩
  have hNib : (⨅ x : InfX, Nstab x.1) = ⊥ := by
    let Kinf : Subgroup Ps := ⨅ x : InfX, Nstab x.1
    let _ : Finite (InfXᶜ : Set (Kb ⧸ Hb)) := hFXf.to_subtype
    let _ : Fintype (InfXᶜ : Set (Kb ⧸ Hb)) := Fintype.ofFinite _
    let Kact : Kinf →* Perm (InfXᶜ : Set (Kb ⧸ Hb)) :=
      { toFun := fun p =>
          { toFun := fun y => ⟨p.1.1 • y.1, fun hiy => y.2 (by
              have he : (mk'' (p.1.1 • y.1) : OrbP) = mk'' y.1 := sound' ⟨⟨p.1.1, hPsP p.1.2⟩, rfl⟩
              change Infinite {z // (mk'' z : OrbP) = mk'' y.1}; rwa [← he])⟩,
            invFun := fun y => ⟨p.1.1⁻¹ • y.1, fun hiy => y.2 (by
              have he : (mk'' (p.1.1⁻¹ • y.1) : OrbP) = mk'' y.1 :=
                sound' ⟨⟨p.1.1⁻¹, P.inv_mem (hPsP p.1.2)⟩, rfl⟩
              change Infinite {z // (mk'' z : OrbP) = mk'' y.1}; rwa [← he])⟩,
            left_inv := fun y => Subtype.ext (inv_smul_smul p.1.1 y.1),
            right_inv := fun y => Subtype.ext (smul_inv_smul p.1.1 y.1) },
        map_one' := Equiv.ext fun y => Subtype.ext (one_smul Kb y.1),
        map_mul' := fun a b => Equiv.ext fun y => Subtype.ext (mul_smul a.1.1 b.1.1 y.1) }
    let _ : DecidableEq (InfXᶜ : Set (Kb ⧸ Hb)) := Classical.decEq _
    let m : ℕ := Fintype.card (Perm (InfXᶜ : Set (Kb ⧸ Hb)))
    have hm_pos : 0 < m := Fintype.card_pos; rw [eq_bot_iff]; intro p hp
    have hpmF : ∀ x : Kb ⧸ Hb, (p ^ m).1 • x = x := fun x => by
      by_cases hix : x ∈ InfX
      · exact mem_iInf.mp (Kinf.pow_mem hp m) ⟨x, hix⟩
      · have h1 : Kact (⟨p, hp⟩ ^ m) = 1 := by rw [map_pow]; exact pow_card_eq_one
        exact congrArg Subtype.val (Equiv.congr_fun h1 ⟨x, hix⟩)
    have hpm1 : p ^ m = 1 := Subtype.ext (hHbC (p ^ m).1 hpmF)
    exact mem_bot.mpr (hPsT p m hm_pos hpm1)
  have hPsA : ∀ a b : Ps, a * b = b * a := fun a b => by
    have hcomm_mem : a * b * a⁻¹ * b⁻¹ ∈ ⨅ x : InfX, Nstab x.1 := mem_iInf.mpr fun x => by
        rcases hIXq x.1 x.2 with ⟨hNx, ⟨eNx⟩, _⟩; let _ := hNx; apply (eq_one_iff _).mp
        apply eNx.injective
        simp only [mk_mul, mk_inv, map_mul, map_inv, map_one]
        rw [mul_comm (eNx (mk a)) (eNx (mk b))]; group
    rw [hNib, mem_bot] at hcomm_mem; have : a * b = b * a := by
      calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
        _ = b * a := by rw [hcomm_mem, one_mul]
    exact this
  rcases hInfX_ne with ⟨x₁, hx₁⟩; rcases mk_surjective x₁ with ⟨g₁, rfl⟩
  rcases hIXq (mk g₁) hx₁ with ⟨hN₁, ⟨eN₁⟩, hg₁_inf⟩; let _ := hN₁
  by_cases hN₁_bot : Nstab (mk g₁) = ⊥
  · let ePs₁ : Ps ≃* Multiplicative ℤ := (MulEquiv.mk
        { toFun := fun p => mk p,
          invFun := fun q => liftOn' q id fun a b h =>
            inv_mul_eq_one.mp (mem_bot.mp (hN₁_bot ▸ lr_m h)),
          left_inv := fun _ => rfl, right_inv := fun q => inductionOn' q fun _ => rfl }
        fun _ _ => rfl : Ps ≃* (Ps ⧸ Nstab (mk g₁))).trans eN₁
    exact nrk1 Hb Ps Sb hSbg hHbp hPsHl hPsN hPsF ePs₁
      c fb hfb_inj hfb_lip g₁ hg₁_inf hHbdc
  · have hex_z : ∃ z : Ps, z ∈ Nstab (mk g₁) ∧ z ≠ 1 := by
      by_contra hall; apply hN₁_bot; rw [eq_bot_iff]; intro z hz
      by_contra hne; exact hall ⟨z, hz, hne⟩
    rcases hex_z with ⟨z₁, hz₁, hz₁_ne⟩; have hex_x₂ : ∃ x₂ ∈ InfX, z₁ ∉ Nstab x₂ := by
      by_contra hall; have hmem : z₁ ∈ ⨅ x : InfX, Nstab x.1 := mem_iInf.mpr fun x => by
        by_contra hni; exact hall ⟨x.1, x.2, hni⟩
      rw [hNib, mem_bot] at hmem; exact hz₁_ne hmem
    rcases hex_x₂ with ⟨x₂, hx₂, hz₁_not⟩; rcases mk_surjective x₂ with ⟨g₂, rfl⟩
    rcases hIXq (mk g₂) hx₂ with ⟨hN₂, ⟨eN₂⟩, hg₂_inf⟩; let _ := hN₂; let N₁ := Nstab (mk g₁)
    let N₂ := Nstab (mk g₂)
    let L₁₂ : Subgroup (Multiplicative ℤ) := (N₁ ⊔ N₂).map (eN₂.toMonoidHom.comp (mk' N₂))
    have hL₁₂_ne : L₁₂ ≠ ⊥ := fun hbot => by
      have hm : eN₂ (mk z₁) ∈ L₁₂ := ⟨z₁, mem_sup_left hz₁, rfl⟩; rw [hbot, mem_bot] at hm
      exact hz₁_not ((eq_one_iff z₁).mp (eN₂.injective (hm.trans (map_one eN₂).symm)))
    rcases (sub_int L₁₂).resolve_left hL₁₂_ne with ⟨hL₁₂_fin, _⟩; let _ := hL₁₂_fin
    have hF12 : Finite (Ps ⧸ (N₁ ⊔ N₂ : Subgroup Ps)) := Finite.of_injective
      (fun q : Ps ⧸ (N₁ ⊔ N₂ : Subgroup Ps) => liftOn' q
        (fun p => (mk (eN₂ (mk p)) : Multiplicative ℤ ⧸ L₁₂))
        (fun a b h => qeq.mpr ⟨a⁻¹ * b, lr_m h, by
          change eN₂ (mk (a⁻¹ * b)) = (eN₂ (mk a))⁻¹ * eN₂ (mk b)
          rw [mk_mul, mk_inv, map_mul, map_inv]⟩))
      (fun q₁ q₂ hq => inductionOn₂' q₁ q₂ (fun a b hab => by
        have h1 : (mk (eN₂ (mk a)) : Multiplicative ℤ ⧸ L₁₂) = mk (eN₂ (mk b)) := hab
        rcases qeq.mp h1 with ⟨u, hu, hue⟩; have hqab : (mk u : Ps ⧸ N₂) = mk (a⁻¹ * b) :=
          eN₂.injective (by rw [mk_mul, mk_inv, map_mul, map_inv]; exact hue)
        have hr : u⁻¹ * (a⁻¹ * b) ∈ N₂ := qeq.mp hqab; apply qeq.mpr
        have hv : a⁻¹ * b = u * (u⁻¹ * (a⁻¹ * b)) := by group
        rw [hv]; exact (N₁ ⊔ N₂).mul_mem hu (mem_sup_right hr)) hq)
    exact inf_dc_Z_rk2 hSb_fin hSbg hHbp hPsp hHbl hKbi hHbdc hPsHl hPsN hPsF hPsA
      Nstab (fun _ _ => Iff.rfl) g₁ g₂ hg₁_inf hg₂_inf hF12

/-- Double-coset infinitude and virtual-fiber rigidity on `ℤ`: if `K` is generated by a finite set
`S`, `H ≤ K` is polycyclic-by-finite of infinite index, and `K ⧸ H` admits a Lipschitz embedding
into `ℤ` with respect to `S`, then `H` has infinitely many double cosets in `K`, `H` is a virtual
fiber subgroup of `K`, and `K` is polycyclic-by-finite. -/
theorem infiniteDoubleCosets_and_virtualFiber_of_lipschitzZ {K : Type*} [Group K]
    (H : Subgroup K) (S : Set K) (hSfin : S.Finite) (hSgen : closure S = ⊤)
    (hHpoly : IsPolycyclicByFinite H) (hinf : Infinite (K ⧸ H))
    (hlip : HasLipschitzZEmbedding H S) :
    HasInfiniteDoubleCosets H ∧ IsVirtualFiber H ∧ IsPolycyclicByFinite K := by
  have hdc : HasInfiniteDoubleCosets H := inf_dc_Z H S hSfin hSgen hHpoly hinf hlip
  exact ⟨hdc, virtualFiber_of_linearCosetGrowth_of_infiniteDoubleCosets H S hSfin hSgen hHpoly
    (lin_lipZ hlip) hdc⟩

private theorem pbf_ustep {Γ : Type*} [Group Γ]
    {H K : Subgroup Γ} (hstep : IsUnrestrictedLineSupgroup H K) (hH : IsPolycyclicByFinite H) :
    IsPolycyclicByFinite K := by
  rcases hstep with ⟨hHK, _, hKfg, S, hSgen, hgraph⟩; let H₀ : Subgroup K := H.subgroupOf K
  let eH : H ≃* H₀ :=
    { toFun := fun x => ⟨⟨x.1, (le_of_lt hHK) x.2⟩, x.2⟩,
      invFun := fun y => ⟨y.1.1, y.2⟩, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl }
  have hH₀ : IsPolycyclicByFinite H₀ := pbf_cg eH hH
  have hfinex : ∀ (_ : Infinite (K ⧸ H₀)) (f : K ⧸ H₀ → ℤ), Injective f →
      (∀ s ∈ S, ∀ x : K ⧸ H₀, |f (s • x) - f x| ≤ (1 : ℤ)) → IsPolycyclicByFinite K := by
    intro hinf f hfi hfs
    rcases Group.fg_iff.mp hKfg with ⟨TK, hTK_cl, hTK_fin⟩
    choose fwS hfwS using fun t : K => s_wd hSgen t
    let S₀ : Set K := {s : K | s ∈ S ∧ ∃ t ∈ TK, s ∈ fwS t ∨ s⁻¹ ∈ fwS t}
    have hS₀_fin : S₀.Finite := by
      let U : Finset K := hTK_fin.toFinset.biUnion (fun t => (fwS t).toFinset ∪
        ((fwS t).toFinset.image Inv.inv))
      refine U.finite_toSet.subset fun s hs => ?_
      rcases hs with ⟨_, t, ht, hmem⟩
      refine mem_coe.mpr (mem_biUnion.mpr ⟨t, hTK_fin.mem_toFinset.mpr ht, ?_⟩)
      rcases hmem with h | h
      · exact mem_union_left _ (List.mem_toFinset.mpr h)
      · exact mem_union_right _ (mem_image.mpr ⟨s⁻¹, List.mem_toFinset.mpr h, inv_inv s⟩)
    have hS₀_gen : closure S₀ = ⊤ := by
      have hTKb : TK ⊆ (closure S₀ : Set K) := fun t ht => by
        rw [← (hfwS t).2]; exact list_prod_mem fun r hr => by
          rcases (hfwS t).1 r hr with hS | hSi
          · exact subset_closure ⟨hS, t, ht, Or.inl hr⟩
          · have hri : r⁻¹ ∈ closure S₀ := subset_closure ⟨hSi, t, ht, Or.inr (by rwa [inv_inv])⟩
            simpa using Subgroup.inv_mem _ hri
      exact top_unique (hTK_cl ▸ (closure_le _).mpr hTKb)
    exact (infiniteDoubleCosets_and_virtualFiber_of_lipschitzZ H₀ S₀ hS₀_fin hS₀_gen hH₀ hinf
      ⟨1, f, hfi, fun s hs => hfs s hs.1⟩).2.2
  rcases hgraph with hfin | heL | heH
  · let _ := hfin
    rcases hl_pbf hH₀ with ⟨_, hh⟩; exact pbf_of_hl (hl_fin H₀ hh)
  · rcases heL with ⟨eLine⟩
    have hinf : Infinite (K ⧸ H₀) := Infinite.of_injective eLine.toEquiv.symm
      eLine.toEquiv.symm.injective
    exact hfinex hinf eLine.toEquiv eLine.toEquiv.injective fun s hs x => by
      by_cases heq : s • x = x
      · rw [heq]; simp
      · have hadj : (schreierGraph H₀ S).Adj x (s • x) := ⟨Ne.symm heq, Or.inl ⟨s, hs, rfl⟩⟩
        have hrel : lineGraph.Adj (eLine x) (eLine (s • x)) := eLine.map_rel_iff.mpr hadj
        have h1 : eLine.toEquiv (s • x) = eLine.toEquiv x + 1 ∨
            eLine.toEquiv x = eLine.toEquiv (s • x) + 1 := hrel.2
        rw [abs_le]; rcases h1 with h | h <;> (constructor <;> omega)
  · rcases heH with ⟨eHalf⟩
    have hinf : Infinite (K ⧸ H₀) := Infinite.of_injective eHalf.toEquiv.symm
      eHalf.toEquiv.symm.injective
    exact hfinex hinf (fun x => (eHalf x : ℤ))
      (fun _ _ h => eHalf.injective (Int.ofNat.inj h)) fun s hs x => by
        by_cases heq : s • x = x
        · rw [heq]; simp
        · have hadj : (schreierGraph H₀ S).Adj x (s • x) := ⟨Ne.symm heq, Or.inl ⟨s, hs, rfl⟩⟩
          have hrel : halfLineGraph.Adj (eHalf x) (eHalf (s • x)) := eHalf.map_rel_iff.mpr hadj
          have h1 : eHalf (s • x) = eHalf x + 1 ∨ eHalf x = eHalf (s • x) + 1 := hrel.2
          rw [abs_le]; rcases h1 with h | h <;> (constructor <;> omega)

private theorem fg_eqv {A B : Type*} [Group A] [Group B] (e : A ≃* B) (h : Group.FG A) :
    Group.FG B := by
  rcases Group.fg_iff.mp h with ⟨T, hTcl, hTfin⟩
  refine Group.fg_iff.mpr ⟨e '' T, top_unique fun b _ => ?_, hTfin.image e⟩
  rw [← e.apply_symm_apply b]
  exact closure_induction (p := fun a _ => e a ∈ closure (e '' T))
    (fun t ht => subset_closure ⟨t, ht, rfl⟩)
    (by rw [map_one]; exact Subgroup.one_mem _) (fun _ _ _ _ h₁ h₂ => by
      rw [map_mul]; exact Subgroup.mul_mem _ h₁ h₂)
    (fun _ _ h₁ => by rw [map_inv]; exact Subgroup.inv_mem _ h₁) (hTcl ▸ mem_top (e.symm b))

private theorem ls_mp {Γ Δ : Type*} [Group Γ] [Group Δ] (f : Γ →* Δ)
    (hf : Injective f) {H K : Subgroup Γ} (h : IsLineSupgroup H K) :
    IsLineSupgroup (H.map f) (K.map f) := by
  rcases h with ⟨hlt, hHfg, hKfg, S, hSfin, hSgen, hgr⟩
  let eH : H ≃* H.map f := equivMapOfInjective H f hf
  let eK : K ≃* K.map f := equivMapOfInjective K f hf
  have hlt' : H.map f < K.map f := lt_of_le_of_ne (map_mono (le_of_lt hlt)) fun he =>
    ne_of_lt hlt (le_antisymm (le_of_lt hlt) fun x hx => by
      rcases (he ▸ ⟨x, hx, rfl⟩ : f x ∈ H.map f) with ⟨y, hy, hye⟩; exact hf hye ▸ hy)
  let S' : Set (K.map f) := eK '' S; have hS'gen : closure S' = ⊤ := top_unique fun y _ => by
    rw [← eK.apply_symm_apply y]
    exact closure_induction
      (p := fun a _ => eK a ∈ closure S') (fun s hs => subset_closure ⟨s, hs, rfl⟩)
      (by rw [map_one]; exact Subgroup.one_mem _) (fun _ _ _ _ h₁ h₂ => by
        rw [map_mul]; exact Subgroup.mul_mem _ h₁ h₂)
      (fun _ _ h₁ => by rw [map_inv]; exact Subgroup.inv_mem _ h₁) (hSgen ▸ mem_top (eK.symm y))
  let qEq : (K ⧸ H.subgroupOf K) ≃ (K.map f ⧸ (H.map f).subgroupOf (K.map f)) :=
    { toFun := fun q => liftOn' q (fun x => mk (eK x)) fun a b h =>
        qeq.mpr ⟨(a⁻¹ * b).1, lr_s h, by
          change f (a.1⁻¹ * b.1) = (f a.1)⁻¹ * f b.1; simp⟩
      invFun := fun q => liftOn' q (fun y => mk (eK.symm y)) fun a b h => by
        rcases lr_s h with ⟨u, hu, hue⟩; have heu : ((eK.symm a)⁻¹ * eK.symm b).1 = u := hf (by
          have ha : f (eK.symm a).1 = a.1 := congrArg Subtype.val (eK.apply_symm_apply a)
          have hb : f (eK.symm b).1 = b.1 := congrArg Subtype.val (eK.apply_symm_apply b)
          change f ((eK.symm a).1⁻¹ * (eK.symm b).1) = f u; rw [map_mul, map_inv, ha, hb, hue])
        exact qeq.mpr (show ((eK.symm a)⁻¹ * eK.symm b).1 ∈ H from heu.symm ▸ hu)
      left_inv := fun q => inductionOn' q fun x => by
        change mk (eK.symm (eK x)) = _; rw [eK.symm_apply_apply]
      right_inv := fun q => inductionOn' q fun y => by
        change mk (eK (eK.symm y)) = _; rw [eK.apply_symm_apply] }
  have hgIso : schreierGraph ((H.map f).subgroupOf (K.map f)) S' ≃g
      schreierGraph (H.subgroupOf K) S :=
    { toEquiv := qEq.symm
      map_rel_iff' := fun {x y} => by
        dsimp only [schreierGraph, SimpleGraph.fromRel]
        simp only [ne_eq, EmbeddingLike.apply_eq_iff_eq]
        have hd : ∀ u v, (∃ s ∈ S, qEq.symm v = s • qEq.symm u) ↔ (∃ s' ∈ S', v = s' • u) :=
          fun u v => inductionOn₂' u v fun a b => ⟨fun ⟨s, hs, hse⟩ => ⟨eK s, ⟨s, hs, rfl⟩, by
              have h1 := congrArg qEq hse; rw [qEq.apply_symm_apply] at h1
              have h2 : qEq (s • qEq.symm (mk'' a)) = eK s • mk a := by
                change mk (eK (s * eK.symm a)) = _; rw [map_mul, eK.apply_symm_apply]; rfl
              rwa [h2] at h1⟩,
             fun ⟨_, ⟨s, hs, rfl⟩, hse⟩ => ⟨s, hs, by
              rw [hse]; change mk (eK.symm (eK s * a)) = _; rw [map_mul, eK.symm_apply_apply]; rfl⟩⟩
        exact and_congr_right fun _ => or_congr (hd x y) (hd y x) }
  refine ⟨hlt', fg_eqv eH hHfg, fg_eqv eK hKfg, S', hSfin.image eK, hS'gen, ?_⟩
  rcases hgr with hf' | hl | hh
  · let _ := hf'; exact Or.inl (Finite.of_surjective qEq qEq.surjective)
  · rcases hl with ⟨el⟩; exact Or.inr (Or.inl ⟨hgIso.trans el⟩)
  · rcases hh with ⟨eh⟩; exact Or.inr (Or.inr ⟨hgIso.trans eh⟩)

private theorem lc_eq {Γ Δ : Type*} [Group Γ] [Group Δ] (e : Γ ≃* Δ)
    (hΓ : InLineClass Γ) : InLineClass Δ := by
  rcases hΓ with ⟨n, G, h0, hlast, hstep⟩; exact ⟨n, fun j => (G j).map e.toMonoidHom,
    by change (G 0).map e.toMonoidHom = ⊥; rw [h0, Subgroup.map_bot],
    eq_top_iff.mpr fun y _ => ⟨e.symm y, hlast ▸ trivial, e.apply_symm_apply y⟩,
    fun i => ls_mp e.toMonoidHom e.injective (hstep i)⟩

private theorem lstep_ext {Δ : Type*} [Group Δ] (hΔ : IsPolycyclicByFinite Δ)
    (M : Subgroup Δ) [hMN : M.Normal] (hlt : M < ⊤)
    (hfac : Finite (Δ ⧸ M) ∨ Nonempty ((Δ ⧸ M) ≃* Multiplicative ℤ)) :
    IsLineSupgroup M (⊤ : Subgroup Δ) := by
  have hMfg : Group.FG M := pbf_sfg hΔ M
  have htop_poly : IsPolycyclicByFinite (⊤ : Subgroup Δ) := pbf_cg topEquiv.symm hΔ
  have htop_fg : Group.FG (⊤ : Subgroup Δ) := pbf_fg htop_poly
  let Mtop : Subgroup (⊤ : Subgroup Δ) := M.subgroupOf ⊤
  let qEq : (⊤ : Subgroup Δ) ⧸ Mtop ≃ (Δ ⧸ M) :=
    { toFun := fun q => liftOn' q (fun x => mk x.1)
        (fun _ _ h => qeq.mpr (lr_s h)),
      invFun := fun q => liftOn' q (fun x => mk ⟨x, trivial⟩)
        (fun _ _ h => qeq.mpr (show _ ∈ M from lr_m h)),
      left_inv := fun q => inductionOn' q fun _ => rfl,
      right_inv := fun q => inductionOn' q fun _ => rfl }
  rcases hfac with hfin | heQ
  · let _ := hfin
    rcases Group.fg_iff.mp htop_fg with ⟨S, hScl, hSfin⟩
    exact ⟨hlt, hMfg, htop_fg, S, hSfin, hScl, Or.inl (Finite.of_injective qEq qEq.injective)⟩
  · rcases heQ with ⟨eQ⟩; rcases Group.fg_iff.mp hMfg with ⟨SM, hSM_cl, hSM_fin⟩
    rcases mk_surjective (eQ.symm (ofAdd 1)) with ⟨t, ht⟩
    let S : Set (⊤ : Subgroup Δ) := {x | (∃ m ∈ SM, m.1 = x.1) ∨ x.1 = t}
    have hSfin : S.Finite := ((hSM_fin.image fun m : M => (⟨m.1, trivial⟩ : (⊤ : Subgroup Δ))).union
      (Set.finite_singleton ⟨t, trivial⟩)).subset fun x hx => by
      rcases hx with ⟨m, hm, hme⟩ | hte
      · exact Or.inl ⟨m, hm, Subtype.ext hme⟩
      · exact Or.inr (Subtype.ext hte)
    have hSgen : closure S = ⊤ := top_unique fun x _ => by
      let z : ℤ := toAdd (eQ (mk x.1)); have hrel : (t ^ z)⁻¹ * x.1 ∈ M := qeq.mp (eQ.injective (by
        rw [mk_zpow, ht, map_zpow, eQ.apply_symm_apply]; apply toAdd.injective
        change z • (1 : ℤ) = z; exact mul_one z))
      have hm_cl : (⟨(t ^ z)⁻¹ * x.1, trivial⟩ : (⊤ : Subgroup Δ)) ∈ closure S := closure_induction
          (p := fun m _ => (⟨m.1, trivial⟩ : (⊤ : Subgroup Δ)) ∈ closure S)
          (fun m hm => subset_closure (Or.inl ⟨m, hm, rfl⟩))
          (Subgroup.one_mem _)
          (fun _ _ _ _ h₁ h₂ => Subgroup.mul_mem _ h₁ h₂)
          (fun _ _ h₁ => Subgroup.inv_mem _ h₁) (hSM_cl ▸ mem_top (⟨_, hrel⟩ : M))
      have ht_S : (⟨t, trivial⟩ : (⊤ : Subgroup Δ)) ∈ S := Or.inr rfl
      have ht_cl : (⟨t, trivial⟩ : (⊤ : Subgroup Δ)) ^ z ∈ closure S :=
        Subgroup.zpow_mem _ (subset_closure ht_S) z
      have hxeq : x = (⟨t, trivial⟩ : (⊤ : Subgroup Δ)) ^ z * ⟨(t ^ z)⁻¹ * x.1, trivial⟩ :=
        Subtype.ext (by change x.1 = t ^ z * ((t ^ z)⁻¹ * x.1); group)
      rw [hxeq]; exact Subgroup.mul_mem _ ht_cl hm_cl
    let fIso : (⊤ : Subgroup Δ) ⧸ Mtop ≃ ℤ := qEq.trans (eQ.toEquiv.trans toAdd)
    have hstep_f : ∀ s ∈ S, ∀ q : (⊤ : Subgroup Δ) ⧸ Mtop,
        fIso (s • q) = fIso q ∨ fIso (s • q) = fIso q + 1 := by
      intro s hs q; refine inductionOn' q fun x => ?_
      rcases hs with ⟨m, _, hme⟩ | hte
      · left
        have hq : (mk (s.1 * x.1) : Δ ⧸ M) = mk x.1 := qeq.mpr (by
            have hv : (s.1 * x.1)⁻¹ * x.1 = x.1⁻¹ * s.1⁻¹ * (x.1⁻¹)⁻¹ := by group
            rw [hv, ← hme]; exact hMN.conj_mem m.1⁻¹ (M.inv_mem m.2) x.1⁻¹)
        change toAdd (eQ (mk (s.1 * x.1))) = toAdd (eQ (mk x.1)); rw [hq]
      · right
        change toAdd (eQ (mk (s.1 * x.1))) = toAdd (eQ (mk x.1)) + 1
        rw [hte, mk_mul, map_mul, ht, toAdd_mul, eQ.apply_symm_apply, toAdd_ofAdd, add_comm]
    have hgIso : schreierGraph Mtop S ≃g lineGraph :=
      { toEquiv := fIso,
        map_rel_iff' := fun {a b} => by
          change (fIso a ≠ fIso b ∧ (fIso b = fIso a + 1 ∨ fIso a = fIso b + 1)) ↔
            (a ≠ b ∧ ((∃ s ∈ S, b = s • a) ∨ (∃ s ∈ S, a = s • b)))
          constructor
          · rintro ⟨hab, hb | ha⟩
            · refine ⟨fun he => hab (congrArg fIso he), Or.inl ⟨⟨t, trivial⟩, Or.inr rfl,
                fIso.injective ?_⟩⟩
              rw [hb]; refine inductionOn' a fun x => ?_
              change toAdd (eQ (mk x.1)) + 1 = toAdd (eQ (mk (t * x.1)))
              rw [mk_mul, map_mul, ht, toAdd_mul, eQ.apply_symm_apply, toAdd_ofAdd, add_comm]
            · refine ⟨fun he => hab (congrArg fIso he), Or.inr ⟨⟨t, trivial⟩, Or.inr rfl,
                fIso.injective ?_⟩⟩
              rw [ha]; refine inductionOn' b fun x => ?_
              change toAdd (eQ (mk x.1)) + 1 = toAdd (eQ (mk (t * x.1)))
              rw [mk_mul, map_mul, ht, toAdd_mul, eQ.apply_symm_apply, toAdd_ofAdd, add_comm]
          · rintro ⟨hab, ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩⟩
            · refine ⟨fun he => hab (fIso.injective he), Or.inl ?_⟩
              exact (hstep_f s hs a).resolve_left fun h => hab (fIso.injective h.symm)
            · refine ⟨fun he => hab (fIso.injective he), Or.inr ?_⟩
              exact (hstep_f s hs b).resolve_left fun h => hab (fIso.injective h) }
    exact ⟨hlt, hMfg, htop_fg, S, hSfin, hSgen, Or.inr (Or.inl ⟨hgIso⟩)⟩

private theorem lcls_pbf {Γ : Type*} [Group Γ] (hΓ : IsPolycyclicByFinite Γ) : InLineClass Γ := by
  rcases hl_pbf hΓ with ⟨_, k, N, isInf, _, h0, hlast, hstep⟩
  have hchain : ∀ j : Fin (k + 1), InLineClass (N j) := fun j => by
    refine Fin.induction ?_ (fun i ih => ?_) j
    · refine ⟨0, fun _ => ⊥, rfl, eq_top_iff.mpr fun x _ => ?_, fun i => Fin.elim0 i⟩
      have hx : x.1 ∈ (⊥ : Subgroup Γ) := h0 ▸ x.2; exact mem_bot.mpr (Subtype.ext (mem_bot.mp hx))
    · have hle : N i.castSucc ≤ N i.succ := (hstep i).1; by_cases heq : N i.castSucc = N i.succ
      · exact lc_eq (subgroupCongr heq) ih
      · let M : Subgroup (N i.succ) := (N i.castSucc).subgroupOf (N i.succ)
        rcases (hstep i).2 with ⟨hMN, hfac⟩; let _ := hMN
        have hMlt : M < ⊤ := lt_top_iff_ne_top.mpr fun htop => heq (le_antisymm hle fun x hx =>
          show (⟨x, hx⟩ : N i.succ) ∈ M from htop ▸ trivial)
        let eM : N i.castSucc ≃* M :=
          { toFun := fun x => ⟨⟨x.1, hle x.2⟩, x.2⟩,
            invFun := fun y => ⟨y.1.1, y.2⟩, left_inv := fun _ => rfl,
            right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl }
        rcases lc_eq eM ih with ⟨n, G, hG0, hGlast, hGstep⟩
        let Gnext : Fin (n + 2) → Subgroup (N i.succ) :=
          Fin.lastCases ⊤ (fun t => (G t).map M.subtype)
        refine ⟨n + 1, Gnext, ?_, ?_, fun t => ?_⟩
        · have h0c : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
          dsimp only [Gnext]; rw [h0c, Fin.lastCases_castSucc, hG0, Subgroup.map_bot]
        · exact Fin.lastCases_last
        · refine Fin.lastCases ?_ (fun r => ?_) t
          · have hcs : Gnext (Fin.last n).castSucc = M := by
              dsimp only [Gnext]; rw [Fin.lastCases_castSucc, hGlast]
              ext x; exact ⟨fun ⟨y, _, hye⟩ => hye ▸ y.2, fun hx => ⟨⟨x, hx⟩, trivial, rfl⟩⟩
            have hsc : Gnext (Fin.last n).succ = ⊤ := Fin.lastCases_last; rw [hcs, hsc]
            refine lstep_ext (pbf_sub hΓ (N i.succ)) M hMlt ?_
            by_cases hi : i ∈ isInf
            · rw [if_pos hi] at hfac; exact Or.inr hfac
            · rw [if_neg hi] at hfac; exact Or.inl hfac
          · have h1 : Gnext r.castSucc.castSucc = (G r.castSucc).map M.subtype :=
              Fin.lastCases_castSucc r.castSucc
            have h2 : Gnext r.castSucc.succ = (G r.succ).map M.subtype := by
              rw [← Fin.castSucc_succ]; exact Fin.lastCases_castSucc r.succ
            rw [h1, h2]; exact ls_mp M.subtype Subtype.val_injective (hGstep r)
  exact lc_eq ((subgroupCongr hlast).trans topEquiv) (hchain (Fin.last k))

/-- Exact characterization of the line-supgroup class under Classical.arbitrary (not necessarily
  finite)
generating sets: `InUnrestrictedLineClass Γ` holds if and only if `IsPolycyclicByFinite Γ`. -/
theorem inUnrestrictedLineClass_iff_isPolycyclicByFinite (Γ : Type*) [Group Γ] :
    InUnrestrictedLineClass Γ ↔ IsPolycyclicByFinite Γ := by
  constructor
  · rintro ⟨n, G, h0, hlast, hstep⟩
    have hall : ∀ j : Fin (n + 1), IsPolycyclicByFinite (G j) := fun j => Fin.induction (by
          have _ : Finite (G 0) := by
            rw [h0]; exact Finite.of_surjective (fun _ : Unit => (1 : (⊥ : Subgroup Γ)))
              (fun x => ⟨(), Subtype.ext (mem_bot.mp x.2).symm⟩)
          exact pbf_of_hl (pbf_fin (G 0)))
        (fun i ih => pbf_ustep (hstep i) ih) j
    exact pbf_cg ((subgroupCongr hlast).trans topEquiv) (hall (Fin.last n))
  · intro hΓ; rcases lcls_pbf hΓ with ⟨n, G, h0, hlast, hstep⟩; exact ⟨n, G, h0, hlast, fun i => by
      rcases hstep i with ⟨hlt, hH, hK, S, _, hSg, hgr⟩; exact ⟨hlt, hH, hK, S, hSg, hgr⟩⟩

/-- Exact characterization of the MathOverflow 325858 line-supgroup class: `InLineClass Γ` holds if
and only if `IsPolycyclicByFinite Γ`. -/
theorem inLineClass_iff_isPolycyclicByFinite (Γ : Type*) [Group Γ] :
    InLineClass Γ ↔ IsPolycyclicByFinite Γ :=
  ⟨fun ⟨n, G, h0, hlast, hstep⟩ =>
    (inUnrestrictedLineClass_iff_isPolycyclicByFinite Γ).mp ⟨n, G, h0, hlast, fun i => by
      rcases hstep i with ⟨hlt, hH, hK, S, _, hSg, hgr⟩; exact ⟨hlt, hH, hK, S, hSg, hgr⟩⟩,
   lcls_pbf⟩

/-- Resolution (disproof) of MathOverflow question 325858: there is no group in `InLineClass` that
fails to be polycyclic-by-finite. -/
theorem not_exists_inLineClass_and_not_isPolycyclicByFinite :
    ¬ ∃ (Γ : Type) (_ : Group Γ), InLineClass Γ ∧ ¬ IsPolycyclicByFinite Γ := by
  rintro ⟨Γ, hgrp, hin, hnot⟩; exact hnot ((@inLineClass_iff_isPolycyclicByFinite Γ hgrp).mp hin)

end Mathoverflow325858

/-- Disproof of MathOverflow 325858: every group in `InLineClass` is polycyclic-by-finite. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_325858.main) :=
  Mathoverflow325858.not_exists_inLineClass_and_not_isPolycyclicByFinite
