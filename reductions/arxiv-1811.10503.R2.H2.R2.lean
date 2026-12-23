import OMAReductions.R_arxiv_1811_10503_R2
import Mathlib

/-!
# Sun's power matching problem reduces to dense matchings modulo small primes

Credit: @Valdemar1703. Building on the finite abelian reduction by @ethduke.
The two-permutation cancellation and the criterion using distinct squares
are due to @mariebks (LeftToSolve notes 2526319 and 2526516 on the parent).
Here the parity proof uses a unique optimum of an integer assignment problem.
A split into two parity classes and one intervening cyclic class avoids a flow
argument. The exponents left for the hard case have a fixed explicit shape.
-/

namespace PowerMatching

open Finset
open scoped Classical

variable {ι : Type} [Fintype ι]

/-- A non-optimal two-row exchange would increase the sum of the weights. -/
theorem exchange (w : ι → ι → ℕ) (σ : Equiv.Perm ι)
    (h : ∀ τ : Equiv.Perm ι, ∑ i, w i (τ i) ≤ ∑ i, w i (σ i))
    {i j : ι} (hij : i ≠ j) :
    w i (σ j) ≤ w i (σ i) + w j (σ j) := by
  let τ := (Equiv.swap i j).trans σ
  have e : ∑ k ∈ (univ.erase i).erase j, w k (τ k) =
      ∑ k ∈ (univ.erase i).erase j, w k (σ k) := by
    refine sum_congr rfl fun k hk => ?_
    have hj := (mem_erase.mp hk).1
    have hi := (mem_erase.mp (mem_erase.mp hk).2).1
    simp [τ, Equiv.swap_apply_of_ne_of_ne hi hj]
  have z := h τ
  have decomp (π : Equiv.Perm ι) :
      ∑ k, w k (π k) =
        (∑ k ∈ (univ.erase i).erase j, w k (π k)) + w j (π j) + w i (π i) := by
    rw [sum_erase_add _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩),
      sum_erase_add _ _ (mem_univ i)]
  rw [decomp τ, decomp σ, e, show τ i = σ j by simp [τ]] at z
  omega

/-- If two optimal matchings differ, both value lists on the rows where
they differ would have to have the larger maximum. -/
theorem unique_best (c : ι → ι → ℕ)
    (hr : ∀ i, Function.Injective (c i))
    (hc : ∀ j, Function.Injective (fun i => c i j)) :
    ∃ σ : Equiv.Perm ι, ∀ τ : Equiv.Perm ι,
      (∑ i, (3:ℕ) ^ c i (τ i)) = (∑ i, (3:ℕ) ^ c i (σ i)) ↔ τ = σ := by
  let w := fun i j => (3:ℕ) ^ c i j
  let val (π : Equiv.Perm ι) := ∑ i, w i (π i)
  obtain ⟨σ, _, hσ⟩ := exists_max_image univ val univ_nonempty
  have up (π ρ : Equiv.Perm ι) (hπ : ∀ ν, val ν ≤ val π)
      (i : ι) (hi : π i ≠ ρ i) :
      ∃ j, π j ≠ ρ j ∧ c i (ρ i) < c j (π j) := by
    obtain ⟨j, hj⟩ := π.surjective (ρ i)
    have hij : i ≠ j := by rintro rfl; exact hi hj
    have ne : π j ≠ ρ j := fun h => hij (ρ.injective (hj.symm.trans h))
    have L := exchange w π hπ hij
    rcases lt_or_ge (c i (ρ i)) (c i (π i)) with u | u
    · exact ⟨i, hi, u⟩
    rcases lt_or_ge (c i (ρ i)) (c j (π j)) with v | v
    · exact ⟨j, ne, v⟩
    have u' : c i (π i) < c i (ρ i) := lt_of_le_of_ne u (fun e => hi (hr i e))
    have v' : c j (π j) < c i (ρ i) := lt_of_le_of_ne v (by
      rw [hj]; exact fun e => hij.symm (hc _ e))
    have tri (a b : ℕ) (h : a < b) : 3^a * 3 ≤ (3:ℕ)^b := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by decide) h
    have l1 := tri _ _ u'
    have l2 := tri _ _ v'
    have hpos : 0 < (3:ℕ)^c i (ρ i) := by positivity
    change 3 ^ c i (π j) ≤ 3 ^ c i (π i) + 3 ^ c j (π j) at L
    rw [hj] at L l2
    omega
  refine ⟨σ, fun τ => ⟨fun h => ?_, by rintro rfl; rfl⟩⟩
  change val τ = val σ at h
  by_contra ht
  let D := univ.filter (fun i => σ i ≠ τ i)
  have dn : D.Nonempty := by
    by_contra hd
    apply ht
    ext i
    exact Eq.symm (of_not_not fun h' => hd ⟨i, mem_filter.mpr ⟨mem_univ _, h'⟩⟩)
  obtain ⟨i, hi, hm⟩ := exists_max_image D (fun k => c k (σ k)) dn
  obtain ⟨j, hj, hj'⟩ := up τ σ (fun ν => (hσ ν (mem_univ ν)).trans h.ge)
    i (mem_filter.mp hi).2.symm
  obtain ⟨k, hk, hk'⟩ := up σ τ (fun ν => hσ ν (mem_univ ν)) j hj.symm
  exact (hm k (mem_filter.mpr ⟨mem_univ _, hk⟩)).not_gt (hj'.trans hk')


/-- Off-diagonal orbits of an involution contribute zero in characteristic two. -/
theorem sum_fixed {α : Type} [Fintype α] [DecidableEq α] (c : α → ZMod 2)
    (u : α → α) (hi : Function.Involutive u) (hs : ∀ i, c (u i) = c i) :
    ∑ i, c i = ∑ i ∈ univ.filter (fun i => u i = i), c i := by
  rw [← sum_filter_add_sum_filter_not univ (fun i => u i = i)]
  suffices hh : ∑ i ∈ univ.filter (fun i => ¬u i = i), c i = 0 by rw [hh, add_zero]
  apply sum_involution (fun i _ => u i)
  · intro i _
    rw [hs, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  · intro i hi _
    exact (mem_filter.mp hi).2
  · intro i h
    exact mem_filter.mpr ⟨mem_univ _, fun he =>
      (mem_filter.mp h).2 (hi.injective he)⟩
  · intro i _
    exact hi i

/-- The diagonal Latin condition suffices. For each permutation without
a rainbow transversal, swap the second permutation at a duplicated output. -/
theorem rainbow {β : Type} (a : ι → ι → β) (act : β → ι → ℕ)
    (sym : ∀ i j k, act (a i j) k = act (a i k) j)
    (hr : ∀ i, Function.Injective fun j => act (a i j) j)
    (hc : ∀ j, Function.Injective fun i => act (a i j) j) :
    ∃ σ : Equiv.Perm ι, Function.Injective (fun i => a i (σ i)) := by
  obtain ⟨π, hπ⟩ := unique_best (fun i j => act (a i j) j) hr hc
  let value (σ τ : Equiv.Perm ι) := ∑ i, (3:ℕ) ^ act (a i (σ i)) (τ i)
  let score (σ τ : Equiv.Perm ι) : ZMod 2 := if value σ τ = value π π then 1 else 0
  have one : ∑ σ, ∑ τ, score σ τ = 1 := by
    let sw : Equiv.Perm ι × Equiv.Perm ι → Equiv.Perm ι × Equiv.Perm ι := Prod.swap
    let F (z : Equiv.Perm ι × Equiv.Perm ι) := score z.1 z.2
    have H := sum_fixed F sw (by rintro ⟨x,y⟩; rfl) (by
      rintro ⟨x,y⟩
      have hv : value y x = value x y := sum_congr rfl fun i _ =>
        congrArg (fun e => (3:ℕ)^e) (sym i _ _)
      change score y x = score x y
      simp only [score, hv])
    rw [← Fintype.sum_prod_type']
    change ∑ z, F z = _
    rw [H]
    rw [sum_eq_single (π,π)]
    · simp [F, score]
    · rintro ⟨x,y⟩ hxy hne
      have he : y = x := congrArg Prod.fst (mem_filter.mp hxy).2
      subst y
      change score x x = 0
      apply if_neg
      intro hx
      exact hne (by rw [(hπ x).mp hx])
    · simp [sw]
  by_contra! h
  have zero (σ : Equiv.Perm ι) : ∑ τ, score σ τ = 0 := by
    have hn := h σ
    unfold Function.Injective at hn
    push Not at hn
    obtain ⟨i,j,hc',hij⟩ := hn
    let z := Equiv.swap i j
    let T (τ : Equiv.Perm ι) := z.trans τ
    have hh := sum_fixed (score σ) T (by
      intro τ
      ext k
      simp [T, z]) (by
      intro τ
      have hv : value σ (T τ) = value σ τ := by
        refine Fintype.sum_equiv z _ _ fun k => ?_
        change (3:ℕ) ^ act (a k (σ k)) (τ (z k)) =
          3 ^ act (a (z k) (σ (z k))) (τ (z k))
        have he : a k (σ k) = a (z k) (σ (z k)) := by
          by_cases hki : k = i
          · subst k; simpa [z] using hc'
          by_cases hkj : k = j
          · subst k; simpa [z] using hc'.symm
          simp [z, Equiv.swap_apply_of_ne_of_ne hki hkj]
        rw [he]
      simp only [score,hv])
    rw [hh]
    have em : (univ.filter fun τ => T τ = τ) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun τ ht => hij ?_
      apply τ.injective
      simpa [T,z] using (DFunLike.congr_fun (mem_filter.mp ht).2 i).symm
    rw [em, sum_empty]
  simp [zero] at one


open OMA.R_arxiv_1811_10503_R2

variable {G : Type} [CommGroup G] [Finite G] {n : ℕ}

theorem cancel_power (hG : ∀ g : G, orderOf g ∉ Icc 2 (n+1)) {k : ℕ}
    (hk : 1 ≤ k) (hle : k ≤ n) {x y : G} (h : x^k = y^k) : x = y := by
  have he : (x / y)^k = 1 := by rw [div_pow, h, div_self']
  have zd := Nat.le_of_dvd hk (orderOf_dvd_of_pow_eq_one he)
  have no := hG (x/y)
  rw [mem_Icc] at no
  have pos := orderOf_pos (x/y)
  exact div_eq_one.mp (orderOf_eq_one_iff.mp (by omega))

theorem square_collision (hG : ∀ g : G, orderOf g ∉ Icc 2 (n+1)) {x : G}
    (hx : x ≠ 1) {i j : ℕ} (hi : i < j) (hj : j ≤ n)
    (he : (x^i)^i = (x^j)^j) : orderOf x = i+j := by
  have diff : (x^(i+j))^(j-i) = (1:G)^(j-i) := by
    rw [← pow_mul,one_pow]
    rw [← pow_mul, ← pow_mul] at he
    apply mul_left_cancel (a := x^(i*i))
    have hj' := Nat.sub_add_cancel hi.le
    rw [← pow_add, mul_one, show i*i+(i+j)*(j-i) = j*j by
      have q := congrArg (fun u => (i+j)*u) hj'
      nlinarith only [q], he]
  have hd := orderOf_dvd_of_pow_eq_one (cancel_power hG (by omega) (by omega) diff)
  have nos := hG x
  rw [mem_Icc] at nos
  have pos := orderOf_pos x
  have ne : orderOf x ≠ 1 := fun h => hx (orderOf_eq_one_iff.mp h)
  obtain ⟨k, hk⟩ := hd
  rcases k with _ | _ | k
  · simp at hk; omega
  · simpa using hk.symm
  · have h2 : orderOf x * 2 ≤ i+j := by
      rw [hk]
      exact Nat.mul_le_mul_left _ (by omega)
    omega

/-- Assign powers in one block. It is enough to exclude pairs of exponents
whose sum equals the order of a row. -/
theorem square_assign (hG : ∀ g : G, orderOf g ∉ Icc 2 (n+1))
    (A : Finset G) (ha : ∀ x ∈ A, x ≠ 1) (E : Finset ℕ) (hes : E ⊆ Icc 1 n)
    (hc : A.card = E.card) (hfree : ∀ x ∈ A, ∀ i ∈ E, ∀ j ∈ E, orderOf x ≠ i+j) :
    ∃ e : G → ℕ, (∀ x ∈ A, e x ∈ E) ∧ Set.InjOn e A ∧ Set.InjOn (fun x => x ^ e x) A := by
  let _ := Fintype.ofFinite G
  let u := equivOfCardEq hc
  let b (i : A) := (u i).val
  let d (x : G) := ((Fintype.equivFin G) x).val
  have dn : Function.Injective d := fun _ _ h => (Fintype.equivFin G).injective (Fin.ext h)
  have hb (i : A) : b i ∈ E := (u i).property
  have bl (i : A) := mem_Icc.mp (hes (hb i))
  have bn : Function.Injective b := fun _ _ h => u.injective (Subtype.ext h)
  have hr (x : A) : Function.Injective (fun j => d ((x.val^b j)^b j)) := by
    intro i j h
    have eq := dn h
    apply bn
    rcases lt_trichotomy (b i) (b j) with lt | t | gt
    · exact (hfree _ x.property _ (hb i) _ (hb j)
        (square_collision hG (ha _ x.property) lt (bl j).2 eq)).elim
    · exact t
    · exact (hfree _ x.property _ (hb j) _ (hb i)
        (square_collision hG (ha _ x.property) gt (bl i).2 eq.symm)).elim
  have hcol (j : A) : Function.Injective (fun i : A => d ((i.val^b j)^b j)) := by
    intro x y he
    have ht {x y : G} (e : x^b j = y^b j) := cancel_power hG (bl j).1 (bl j).2 e
    exact Subtype.ext (ht (ht (dn he)))
  obtain ⟨σ, hσ⟩ := rainbow (fun i j : A => i.val^b j) (fun x k => d (x^b k))
    (by intro i j k; rw [← pow_mul, ← pow_mul, mul_comm]) hr hcol
  let e (x : G) : ℕ := if h : x ∈ A then b (σ ⟨x,h⟩) else 0
  have ev (x : G) (h : x ∈ A) : e x = b (σ ⟨x,h⟩) := dif_pos h
  refine ⟨e, fun x hx => by rw [ev x hx]; apply hb, ?_, ?_⟩
  · intro x hx y hy he
    rw [ev x hx, ev y hy] at he
    exact congrArg Subtype.val (σ.injective (bn he))
  · intro x hx y hy he
    change x ^ e x = y ^ e y at he
    rw [ev x hx, ev y hy] at he
    exact congrArg Subtype.val (hσ (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) he)


theorem order_large (hG : ∀ g : G, orderOf g ∉ Icc 2 (n+1)) {x : G}
    (hx : x ≠ 1) : n+2 ≤ orderOf x := by
  have h := hG x
  rw [mem_Icc] at h
  have he : orderOf x ≠ 1 := mt orderOf_eq_one_iff.mp hx
  have hpos := orderOf_pos x
  omega

theorem order_odd (hG : ∀ g : G, orderOf g ∉ Icc 2 (n+1)) (hn : 1 ≤ n)
    (x : G) : orderOf x % 2 = 1 := by
  by_contra ht
  have hd : 2 ∣ orderOf x := by omega
  apply hG (x^(orderOf x / 2))
  rw [orderOf_pow_orderOf_div (orderOf_pos x).ne' hd, mem_Icc]
  omega

theorem small_prime (hG : ∀ g : G, orderOf g ∉ Icc 2 (n+1)) {x : G}
    (hx : x ≠ 1) (hs : orderOf x ≤ 2*n) : (orderOf x).Prime := by
  have hl := order_large hG hx
  refine Nat.prime_def_lt.mpr ⟨by omega, fun m hm hd => ?_⟩
  have hp := orderOf_pow_orderOf_div (orderOf_pos x).ne' hd
  have h := hG (x^(orderOf x / m))
  rw [hp, mem_Icc] at h
  obtain ⟨j,hj⟩ := hd
  have hj' : 2 ≤ j := by
    rcases j with _ | _ | j
    · rw [Nat.mul_zero] at hj; omega
    · rw [Nat.mul_one] at hj; omega
    · omega
  have hm' := Nat.mul_le_mul_left m hj'
  have hm0 : m ≠ 0 := Nat.ne_of_gt (Nat.pos_of_dvd_of_pos ⟨j,hj⟩ (orderOf_pos x))
  omega

omit [Finite G] in
/-- Transfer to the additive coordinates of a single cyclic class. -/
theorem cyclic_assign (A : Finset G) (ha : ∀ x ∈ A, x ≠ 1) (g : G)
    (hz : ∀ x ∈ A, Subgroup.zpowers x = Subgroup.zpowers g)
    (E : Finset ℕ) (h : ∀ S : Finset (ZMod (orderOf g)), S.card = A.card → 0 ∉ S →
      ∃ e : ZMod (orderOf g) → ℕ, (∀ x ∈ S, e x ∈ E) ∧ Set.InjOn e S ∧
        Set.InjOn (fun x => x * (e x : ZMod (orderOf g))) S) :
    ∃ e : G → ℕ, (∀ x ∈ A, e x ∈ E) ∧ Set.InjOn e A ∧ Set.InjOn (fun x => x ^ e x) A := by
  have hh (x : G) : ∃ z : ℤ, x ∈ A → g ^ z = x := by
    by_cases hx : x ∈ A
    · have hmem : x ∈ Subgroup.zpowers g := hz x hx ▸ Subgroup.mem_zpowers x
      obtain ⟨z,hz'⟩ := Subgroup.mem_zpowers_iff.mp hmem
      exact ⟨z, fun _ => hz'⟩
    exact ⟨0,fun h => (hx h).elim⟩
  choose z hz' using hh
  let L (x : G) := (z x : ZMod (orderOf g))
  have eq (s t : ℤ) : (s : ZMod (orderOf g)) = t ↔ g^s = g^t := by
    rw [ZMod.intCast_eq_intCast_iff, zpow_eq_zpow_iff_modEq]
  have hi : Set.InjOn L A := by
    intro x hx y hy he
    simpa only [hz' x hx, hz' y hy] using (eq _ _).mp he
  have hn : 0 ∉ A.image L := by
    intro h0
    obtain ⟨x,hx,he⟩ := mem_image.mp h0
    apply ha x hx
    rw [← hz' x hx, ← zpow_zero g, ← eq]
    simpa [L] using he
  obtain ⟨e,he,hinj,hm⟩ := h (A.image L) (card_image_of_injOn hi) hn
  have hL (x) (hx : x ∈ A) := mem_image_of_mem L hx
  refine ⟨fun x => e (L x), fun x hx => he _ (hL x hx), ?_, ?_⟩
  · exact fun x hx y hy h => hi hx hy (hinj (hL x hx) (hL y hy) h)
  intro x hx y hy heq
  apply hi hx hy
  apply hm (hL x hx) (hL y hy)
  have he' : g^(z x * (e (L x) : ℤ)) = g^(z y * (e (L y) : ℤ)) := by
    simpa only [zpow_mul, zpow_natCast, hz' x hx, hz' y hy] using heq
  simpa only [L, Int.cast_mul, Int.cast_natCast] using (eq _ _).mpr he'

/-- Blocks from distinct cyclic classes can be matched independently. -/
theorem glue (hG : ∀ g : G, orderOf g ∉ Icc 2 (n+1)) {A B : Finset G}
    (hne : ∀ x ∈ A, ∀ y ∈ B, Subgroup.zpowers x ≠ Subgroup.zpowers y)
    {E F : Finset ℕ} (hE : E ⊆ Icc 1 n) (hF : F ⊆ Icc 1 n) (hd : Disjoint E F)
    (hu : ∃ e : G → ℕ, (∀ x ∈ A, e x ∈ E) ∧ Set.InjOn e A ∧ Set.InjOn (fun x => x ^ e x) A)
    (hv : ∃ e : G → ℕ, (∀ x ∈ B, e x ∈ F) ∧ Set.InjOn e B ∧ Set.InjOn (fun x => x ^ e x) B) :
    ∃ e : G → ℕ, (∀ x ∈ A ∪ B, e x ∈ E ∪ F) ∧ Set.InjOn e ↑(A ∪ B) ∧
      Set.InjOn (fun x => x ^ e x) ↑(A ∪ B) := by
  obtain ⟨f,hf,fi,fp⟩ := hu
  obtain ⟨g,hg,gi,gp⟩ := hv
  let e (x : G) := if x ∈ A then f x else g x
  have ea (x) (hx : x ∈ A) : e x = f x := if_pos hx
  have eb (x) (hx : x ∈ B) : e x = g x :=
    if_neg fun ht => hne x ht x hx rfl
  have neq (x) (hx : x ∈ A) (y) (hy : y ∈ B) : f x ≠ g y :=
    fun h => disjoint_left.mp hd (hf _ hx) (h.symm ▸ hg _ hy)
  have np (x) (hx : x ∈ A) (y) (hy : y ∈ B) : x ^ f x ≠ y ^ g y := by
    obtain ⟨a,b⟩ := mem_Icc.mp (hE (hf x hx))
    obtain ⟨c,d⟩ := mem_Icc.mp (hF (hg y hy))
    exact fun h => hne x hx y hy
      (collide hG (orderOf_pos x).ne' (orderOf_pos y).ne' a b c d h)
  refine ⟨e, ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_union.mp hx with ha | hb
    · rw [ea x ha]; exact mem_union_left _ (hf x ha)
    · rw [eb x hb]; exact mem_union_right _ (hg x hb)
  · intro x hx y hy h
    change e x = e y at h
    rcases mem_union.mp hx with a | b <;> rcases mem_union.mp hy with c | d
    · rw [ea x a, ea y c] at h; exact fi a c h
    · rw [ea x a, eb y d] at h; exact (neq x a y d h).elim
    · rw [eb x b, ea y c] at h; exact (neq y c x b h.symm).elim
    · rw [eb x b, eb y d] at h; exact gi b d h
  · intro x hx y hy h
    change x ^ e x = y ^ e y at h
    rcases mem_union.mp hx with a | b <;> rcases mem_union.mp hy with c | d
    · rw [ea x a, ea y c] at h; exact fp a c h
    · rw [ea x a, eb y d] at h; exact (np x a y d h).elim
    · rw [eb x b, ea y c] at h; exact (np y c x b h.symm).elim
    · rw [eb x b, eb y d] at h; exact gp b d h

/-- The first r even and the first s odd positive exponents. -/
theorem mem_low {r s i : ℕ} : i ∈ (((range r).image fun i => 2*i+2) ∪ ((range s).image fun i => 2*i+1)) ↔
    1 ≤ i ∧ ((i % 2 = 0 ∧ i ≤ 2*r) ∨ (i % 2 = 1 ∧ i ≤ 2*s)) := by
  simp only [mem_union,mem_image,mem_range]
  constructor
  · rintro (⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩) <;> omega
  · rintro ⟨h,hh | hh⟩
    · exact .inl ⟨i/2-1, by omega, by omega⟩
    · exact .inr ⟨i/2, by omega, by omega⟩

theorem card_low (r s : ℕ) : (((range r).image fun i => 2*i+2) ∪ ((range s).image fun i => 2*i+1)).card = r+s := by
  have hd : Disjoint ((range r).image fun i => 2*i+2)
      ((range s).image fun i => 2*i+1) := by
    refine disjoint_left.mpr fun i hi hj => ?_
    obtain ⟨x, _, he⟩ := mem_image.mp hi
    obtain ⟨y, _, hf⟩ := mem_image.mp hj
    omega
  rw [card_union_of_disjoint hd, card_image_of_injective, card_image_of_injective,
    card_range, card_range] <;> intro i j h <;> dsimp only at h <;> omega

theorem card_high (a b : ℕ) :
    ((range a).image (fun i => 2*i+b)).card = a := by
  rw [card_image_of_injective, card_range]
  intro i j h
  dsimp only at h
  omega

theorem parity_assign (hG : ∀ g : G, orderOf g ∉ Icc 2 (n+1)) (hn : 1 ≤ n)
    (A : Finset G) (ha : ∀ x ∈ A, x ≠ 1) (E : Finset ℕ) (hes : E ⊆ Icc 1 n)
    (hc : A.card = E.card) (v : ℕ) (hp : ∀ i ∈ E, i%2 = v) :
    ∃ e : G → ℕ, (∀ x ∈ A, e x ∈ E) ∧ Set.InjOn e A ∧ Set.InjOn (fun x => x ^ e x) A := by
  refine square_assign hG A ha E hes hc fun x _ i hi j hj => ?_
  have h := order_odd hG hn x
  have h1 := hp i hi
  have h2 := hp j hj
  omega

/-- Choose a boundary in a list of cyclic classes. The small side contains
at most half the elements. If one class is dense in its cyclic group,
put all other classes on the small side. -/
theorem boundary (hG : ∀ g : G, orderOf g ∉ Icc 2 (n+1)) (hn : 1 ≤ n)
    (A : Finset G) (hc : A.card = n) (ha : ∀ x ∈ A, x ≠ 1) :
    ∃ (X : Finset G) (g : G), X ⊆ A ∧ g ∈ A ∧ g ∉ X ∧
      (∀ x ∈ X, ∀ y ∈ A, Subgroup.zpowers x = Subgroup.zpowers y → y ∈ X) ∧
      X.card ≤ n / 2 ∧
      let U := A.filter fun x => Subgroup.zpowers x = Subgroup.zpowers g
      n / 2 < X.card + U.card ∧
        ((∀ x ∈ U, 2 * U.card < orderOf x) ∨ X.card + U.card = n) := by
  let C (g : G) := A.filter fun x => Subgroup.zpowers x = Subgroup.zpowers g
  have Csub (g : G) : C g ⊆ A := filter_subset _ _
  by_cases hd : ∃ g ∈ A, orderOf g ≤ 2 * (C g).card
  · obtain ⟨g,hg,hlt⟩ := hd
    have hc' : (A \ C g).card = n - (C g).card := by
      rw [card_sdiff_of_subset (Csub g),hc]
    have hle := card_le_card (Csub g)
    have hlg := order_large hG (ha g hg)
    refine ⟨A \ C g, g, sdiff_subset, hg, ?_, ?_, by omega, ?_⟩
    · exact fun h => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨hg,rfl⟩)
    · intro x hx y hy he
      refine mem_sdiff.mpr ⟨hy, fun h => (mem_sdiff.mp hx).2 ?_⟩
      exact mem_filter.mpr ⟨(mem_sdiff.mp hx).1, he.trans (mem_filter.mp h).2⟩
    change n/2 < (A \ C g).card + (C g).card ∧ (_ ∨ (A \ C g).card + (C g).card = n)
    exact ⟨by omega, .inr (by omega)⟩
  let T := A.powerset.filter fun X => X.card ≤ n/2 ∧
    ∀ x ∈ X, ∀ y ∈ A, Subgroup.zpowers x = Subgroup.zpowers y → y ∈ X
  have hne : T.Nonempty := ⟨∅, by simp [T]⟩
  obtain ⟨X,hX,hmax⟩ := exists_max_image T card hne
  obtain ⟨hx0,hl,hcl⟩ := mem_filter.mp hX
  have hx := mem_powerset.mp hx0
  have hg : ¬A ⊆ X := fun h => by have := card_le_card h; omega
  obtain ⟨g, hg, ng⟩ := not_subset.mp hg
  refine ⟨X,g,hx,hg,ng,hcl,hl,?_⟩
  have hdj : Disjoint X (C g) := disjoint_left.mpr fun x hx' h =>
    ng (hcl x hx' g hg (mem_filter.mp h).2)
  have hc' := card_union_of_disjoint hdj
  have hpg : 0 < (C g).card := card_pos.mpr ⟨g, mem_filter.mpr ⟨hg,rfl⟩⟩
  constructor
  · change n/2 < X.card + (C g).card
    by_contra! h
    have hm : X ∪ C g ∈ T := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset hx (Csub g)),
        hc'.trans_le h, ?_⟩
      intro x hx' y hy he
      rcases mem_union.mp hx' with h | h
      · exact mem_union_left _ (hcl x h y hy he)
      · exact mem_union_right _ (mem_filter.mpr ⟨hy, he.symm.trans (mem_filter.mp h).2⟩)
    have := hmax _ hm
    omega
  · left
    intro x hx'
    obtain ⟨hxa,he⟩ := mem_filter.mp hx'
    have hlt : 2 * (C x).card < orderOf x :=
      lt_of_not_ge fun h => hd ⟨x,hxa,h⟩
    simpa only [C,he] using hlt

/-- The only possible obstruction is a strict majority of one cyclic class,
of prime order less than twice the size of that class. -/
theorem match_blocks (hG : ∀ g : G, orderOf g ∉ Icc 2 (n+1)) (hn : 1 ≤ n)
    (A : Finset G) (hc : A.card = n) (ha : ∀ x ∈ A, x ≠ 1)
    (table : ∀ k p : ℕ, (∃ g ∈ A, orderOf g = p ∧
        (A.filter fun x => Subgroup.zpowers x = Subgroup.zpowers g).card = k) →
      k ≤ n → p.Prime → n+2 ≤ p → p < 2*k →
      ∀ S : Finset (ZMod p), S.card = k → 0 ∉ S →
      ∃ e : ZMod p → ℕ, (∀ x ∈ S, e x ∈ (((range (k-(n+1)/2)).image fun i => 2*i+2) ∪ ((range ((n+1)/2)).image fun i => 2*i+1))) ∧ Set.InjOn e S ∧
        Set.InjOn (fun x => x * (e x : ZMod p)) S) :
    ∃ e : G → ℕ, (∀ x ∈ A, e x ∈ Icc 1 n) ∧ Set.InjOn e A ∧ Set.InjOn (fun x => x ^ e x) A := by
  obtain ⟨X,g,hX,hg,ng,cl,hx,hh⟩ := boundary hG hn A hc ha
  let U := A.filter fun x => Subgroup.zpowers x = Subgroup.zpowers g
  let Y := A \ (X ∪ U)
  have hu : U ⊆ A := filter_subset _ _
  have hy : Y ⊆ A := sdiff_subset
  have xu : ∀ x ∈ X, ∀ y ∈ U, Subgroup.zpowers x ≠ Subgroup.zpowers y := by
    intro x h y k he
    exact ng (cl x h g hg (he.trans (mem_filter.mp k).2))
  have xy : ∀ x ∈ X, ∀ y ∈ Y, Subgroup.zpowers x ≠ Subgroup.zpowers y := by
    intro x h y k he
    exact (mem_sdiff.mp k).2 (mem_union_left _ (cl x h y (hy k) he))
  have yu : ∀ x ∈ Y, ∀ y ∈ U, Subgroup.zpowers x ≠ Subgroup.zpowers y := by
    intro x h y k he
    exact (mem_sdiff.mp h).2 (mem_union_right _
      (mem_filter.mpr ⟨hy h,he.trans (mem_filter.mp k).2⟩))
  have hdis : Disjoint X U := disjoint_left.mpr fun x h k => xu x h x k rfl
  have hxuc := card_union_of_disjoint hdis
  have hxu : X ∪ U ⊆ A := union_subset hX hu
  have le := card_le_card hxu
  have hs : X.card + U.card + Y.card = n := by
    have := card_sdiff_of_subset hxu
    change X.card + U.card + (A \ (X ∪ U)).card = n
    omega
  have hbud : n/2 < X.card + U.card := hh.1
  let r := n/2 - X.card
  let s := (n+1)/2 - Y.card
  have kr : r+s = U.card := by unfold r s; omega
  have er : r+X.card = n/2 := by unfold r; omega
  have os : s+Y.card = (n+1)/2 := by unfold s; omega
  let E := (((range r).image fun i => 2*i+2) ∪ ((range s).image fun i => 2*i+1))
  have low (i : ℕ) (hi : i ∈ E) := mem_low.mp hi
  have ein : E ⊆ Icc 1 n := by
    intro i hi
    have hi' := low i hi
    rw [mem_Icc]
    omega
  have un (x) (hx : x ∈ U) := ha _ (hu hx)
  have central : ∃ e : G → ℕ, (∀ x ∈ U, e x ∈ E) ∧ Set.InjOn e U ∧ Set.InjOn (fun x => x ^ e x) U := by
    by_cases hlt : ∀ x ∈ U, 2 * U.card < orderOf x
    · refine square_assign hG U un E ein (kr.symm.trans (card_low r s).symm) ?_
      intro x hx i hi j hj
      have ho := order_odd hG hn x
      have hi' := low i hi
      have hj' := low j hj
      have := hlt x hx
      omega
    have full : X.card + U.card = n := hh.2.resolve_left hlt
    push Not at hlt
    obtain ⟨x,hx,le⟩ := hlt
    have hxg : Subgroup.zpowers x = Subgroup.zpowers g := (mem_filter.mp hx).2
    have key : (A.filter fun y => Subgroup.zpowers y = Subgroup.zpowers x).card = U.card :=
      by rw [hxg]
    have hn' := order_odd hG hn x
    have lo := order_large hG (un x hx)
    have pr := small_prime hG (un x hx) (by omega)
    have tb := table U.card (orderOf x) ⟨x,hu hx,rfl,key⟩ (by omega) pr lo (by omega)
    apply cyclic_assign U un x (fun y hy => (mem_filter.mp hy).2.trans hxg.symm)
    have re : r = U.card - (n+1)/2 := by omega
    have so : s = (n+1)/2 := by omega
    unfold E
    rw [re,so]
    exact tb
  let V := (range X.card).image fun i => 2*i+(2*r+2)
  let W := (range Y.card).image fun i => 2*i+(2*s+1)
  have ve (i) (hi : i ∈ V) : i%2 = 0 ∧ 2*r < i ∧ i ∈ Icc 1 n := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [mem_range] at hj
    rw [mem_Icc]
    omega
  have we (i) (hi : i ∈ W) : i%2 = 1 ∧ 2*s < i ∧ i ∈ Icc 1 n := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [mem_range] at hj
    rw [mem_Icc]
    omega
  have vin : V ⊆ Icc 1 n := fun i hi => (ve i hi).2.2
  have win : W ⊆ Icc 1 n := fun i hi => (we i hi).2.2
  have d1 : Disjoint V W := by
    refine disjoint_left.mpr fun i a b => ?_
    have := (ve i a).1
    have := (we i b).1
    omega
  have d2 : Disjoint (V ∪ W) E := by
    refine disjoint_left.mpr fun i a b => ?_
    have hb := low i b
    rcases mem_union.mp a with c | c
    · have := ve i c; omega
    · have := we i c; omega
  have left := parity_assign hG hn X (fun x h => ha x (hX h)) V vin
    (card_high X.card _).symm 0 (fun i h => (ve i h).1)
  have right := parity_assign hG hn Y (fun y h => ha y (hy h)) W win
    (card_high Y.card _).symm 1 (fun i h => (we i h).1)
  have sep : ∀ x ∈ X ∪ Y, ∀ y ∈ U, Subgroup.zpowers x ≠ Subgroup.zpowers y := by
    intro x h
    exact (mem_union.mp h).elim (xu x) (yu x)
  have vw := union_subset vin win
  have res := glue hG sep vw ein d2 (glue hG xy vin win d1 left right) central
  have full : X ∪ Y ∪ U = A := by
    apply Subset.antisymm (union_subset (union_subset hX hy) hu)
    intro x hx'
    by_cases h : x ∈ X ∪ U
    · exact (mem_union.mp h).elim
        (fun a => mem_union_left _ (mem_union_left _ a)) (mem_union_right _)
    · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hx',h⟩))
  rw [full] at res
  obtain ⟨e,he,ei,ep⟩ := res
  exact ⟨e,fun x h => union_subset vw ein (he x h),ei,ep⟩

omit [Finite G] [CommGroup G] in
theorem order_rows {G : Type} [Group G] (A : Finset G) (hc : A.card = n)
    (h : ∃ e : G → ℕ, (∀ x ∈ A, e x ∈ Icc 1 n) ∧ Set.InjOn e A ∧ Set.InjOn (fun x => x ^ e x) A) :
    ∃ a : Fin n → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
      Function.Injective (fun i : Fin n => a i ^ (i.val + 1)) := by
  obtain ⟨e,he,ei,ep⟩ := h
  have eq : A.image e = Icc 1 n := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr he) ?_
    rw [card_image_of_injOn ei,hc,Nat.card_Icc]
    omega
  have get (i : Fin n) : ∃ x ∈ A, e x = i.val+1 := by
    apply mem_image.mp
    rw [eq, mem_Icc]
    omega
  choose a ha heq using get
  have hi : Function.Injective a := by
    intro i j h
    apply Fin.ext
    apply Nat.add_right_cancel (m := 1)
    rw [← heq,← heq,h]
  refine ⟨a,hi,?_,?_⟩
  · ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ha i
    · intro hx
      obtain ⟨h1,h2⟩ := mem_Icc.mp (he x hx)
      let i : Fin n := ⟨e x - 1,by omega⟩
      exact ⟨i,ei (ha i) hx (by rw [heq]; dsimp [i]; omega)⟩
  · intro i j h
    exact hi (ep (ha i) (ha j) (by simpa only [heq] using h))

/-- Unconditional case, allowing groups of arbitrarily large order. -/
theorem sparse (hG : ∀ g : G, orderOf g ∉ Icc 2 (n+1)) (hn : 1 ≤ n)
    (A : Finset G) (hc : A.card = n) (ha : ∀ x ∈ A, x ≠ 1)
    (hl : ∀ g ∈ A, 2 * (A.filter fun x => Subgroup.zpowers x =
      Subgroup.zpowers g).card < orderOf g) :
    ∃ a : Fin n → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
      Function.Injective (fun i : Fin n => a i ^ (i.val + 1)) := by
  apply order_rows A hc
  apply match_blocks hG hn A hc ha
  rintro k p ⟨g,hg,rfl,rfl⟩ _ _ _ h
  exact ((hl g hg).not_gt h).elim

end PowerMatching


namespace OMA.R_arxiv_1811_10503_R2_H2_R2

/-- The dense multiplication-table problem for p ≡ 3 (mod 4). -/
def H1 : Prop := ∀ n k p : ℕ, 8 ≤ n → k ≤ n → Nat.Prime p →
    n+2 ≤ p → p < 2*k → p%4 = 3 →
    ∀ S : Finset (ZMod p), S.card = k → 0 ∉ S →
      ∃ e : ZMod p → ℕ, (∀ x ∈ S, e x ∈
        (((Finset.range (k-(n+1)/2)).image fun i => 2*i+2) ∪
          ((Finset.range ((n+1)/2)).image fun i => 2*i+1))) ∧
        Set.InjOn e S ∧ Set.InjOn (fun x => x * (e x : ZMod p)) S

/-- The dense multiplication-table problem for p ≡ 1 (mod 4). -/
def H2 : Prop := ∀ n k p : ℕ, 8 ≤ n → k ≤ n → Nat.Prime p →
    n+2 ≤ p → p < 2*k → p%4 = 1 →
    ∀ S : Finset (ZMod p), S.card = k → 0 ∉ S →
      ∃ e : ZMod p → ℕ, (∀ x ∈ S, e x ∈
        (((Finset.range (k-(n+1)/2)).image fun i => 2*i+2) ∪
          ((Finset.range ((n+1)/2)).image fun i => 2*i+1))) ∧
        Set.InjOn e S ∧ Set.InjOn (fun x => x * (e x : ZMod p)) S

theorem main : H1 → H2 → OMA.R_arxiv_1811_10503_R2.H2 := by
  intro h3 h1 n hn G _ _ hG A hc hb
  have ha (x) (hx : x ∈ A) : x ≠ 1 := by
    rintro rfl
    obtain ⟨a,_,hne,k,hk,hkn,he⟩ := hb 1 hx
    apply hne
    exact PowerMatching.cancel_power hG hk hkn.le (by rw [one_pow,← he,one_pow])
  apply PowerMatching.order_rows A hc
  apply PowerMatching.match_blocks hG (by omega) A hc ha
  rintro k p ⟨g,_,hg,_⟩ hkn hp hlo hhi
  have ho := PowerMatching.order_odd hG (by omega) g
  rcases show p%4 = 3 ∨ p%4 = 1 by omega with h | h
  · exact h3 n k p hn hkn hp hlo hhi h
  · exact h1 n k p hn hkn hp hlo hhi h

end OMA.R_arxiv_1811_10503_R2_H2_R2
