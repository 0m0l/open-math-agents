import OMAReductions.R_mo_285963_R1_H1_R1

-- Step mo-285963.R1.H1.R1.H1: hypothesis H1 of reduction mo-285963.R1.H1.R1
-- Credit: @yofabrick

/-!
# Proof of mo-285963.R1.H1.R1.H1

On six coordinates partitioned into complementary 3-element sets `A` and `D`, any `A`-transversal
obstacle set `S` disjoint from `cubeOn A w` has cardinality at most `7`. Projecting `S` onto
`A → Bool`, let `M` be the missing `A`-patterns and `N` their Hamming neighborhood in the 3-cube.
An injection `(x, a) ↦ (flip x a, a)` from `M × A` into `N × A` yields `M.card ≤ N.card`, so not
every neighbor of `M` can have fiber size at least `2`. Hence some `x ∈ M`, `a₃ ∈ A`, and `d₃ ∈ D`
satisfy that every obstacle matching `x` on `A \ {a₃}` differs from `w` at `d₃`. Picking any
`d₁ ∈ D \ {d₃}` then selects `a₁ ∈ A \ {a₃}` avoiding the unique possible obstacle matching `w`
on `D \ {d₁}`, giving an explicit 3-step facet path from `cubeOn A w` to `cubeOn D xhat`.
-/

namespace Mo285963R1H1R1H1

private def flipBit {α : Type} [DecidableEq α] (x : α → Bool) (a : α) : α → Bool :=
  Function.update x a (!x a)

private lemma flipBit_ne {α : Type} [DecidableEq α] (x : α → Bool) (a : α) :
    flipBit x a ≠ x := by
  intro h
  have h1 := congrFun h a
  simp only [flipBit, Function.update_self] at h1
  cases hx : x a <;> simp [hx] at h1

private lemma flipBit_flipBit {α : Type} [DecidableEq α] (x : α → Bool) (a : α) :
    flipBit (flipBit x a) a = x := by
  funext b
  by_cases h : b = a
  · subst h
    simp [flipBit]
  · simp [flipBit, h]

private lemma eq_flipBit_of_ne_of_eq {α : Type} [DecidableEq α] {x y : α → Bool} {a : α}
    (hne : y a ≠ x a) (heq : ∀ b : α, b ≠ a → y b = x b) : y = flipBit x a := by
  funext b
  by_cases h : b = a
  · subst h
    simp only [flipBit, Function.update_self]
    cases hx : x b <;> cases hy : y b <;> simp_all
  · simp [flipBit, h, heq b h]

private theorem H1_proved : OMA.R_mo_285963_R1_H1_R1.H1 := by
  classical
  intro ι _ _ A D hA hD hdisj huniv S w cubeOn intact facetOn htrans hw
  have hmemD : ∀ i : ι, i ∈ D ↔ i ∉ A := by
    intro i
    constructor
    · exact fun hiD hiA => Finset.disjoint_left.mp hdisj hiA hiD
    · intro hiA
      have hiU : i ∈ A ∪ D := by rw [huniv]; exact Finset.mem_univ i
      exact (Finset.mem_union.mp hiU).resolve_left hiA
  have hmemA : ∀ i : ι, i ∈ A ↔ i ∉ D := by
    intro i; rw [hmemD]; simp
  let projD (u : ι → Bool) : D → Bool := fun i => u i.1
  let projA (u : ι → Bool) : A → Bool := fun i => u i.1
  -- Step 1: S.card ≤ 7 via injectivity of projD on S and missing projD w
  have hprojD_inj : Set.InjOn projD (S : Set (ι → Bool)) := by
    intro u hu v hv heq
    apply htrans u hu v hv
    intro i hiA
    have hiD : i ∈ D := (hmemD i).mpr hiA
    exact congrFun heq ⟨i, hiD⟩ |>.symm
  have hwD_not_mem : projD w ∉ S.image projD := by
    intro hmem
    obtain ⟨u, huS, huw⟩ := Finset.mem_image.mp hmem
    have hu_cube : u ∈ cubeOn A w := by
      intro i hiA
      have hiD : i ∈ D := (hmemD i).mpr hiA
      exact congrFun huw ⟨i, hiD⟩
    exact hw u hu_cube huS
  have hS_le : S.card ≤ 7 := by
    have hsub : S.image projD ⊆ Finset.univ.erase (projD w) := by
      intro y hy
      exact Finset.mem_erase.mpr ⟨fun heq => hwD_not_mem (heq ▸ hy), Finset.mem_univ y⟩
    have hcardD : Fintype.card (D → Bool) = 8 := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hD]; norm_num
    calc S.card = (S.image projD).card := (Finset.card_image_of_injOn hprojD_inj).symm
      _ ≤ (Finset.univ.erase (projD w)).card := Finset.card_le_card hsub
      _ = Fintype.card (D → Bool) - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      _ = 7 := by rw [hcardD]
  -- Step 2: Double-counting on Q_3 = (A → Bool)
  let fiber (y : A → Bool) : Finset (ι → Bool) := S.filter (fun u => projA u = y)
  let M : Finset (A → Bool) := Finset.univ.filter (fun x => fiber x = ∅)
  let N : Finset (A → Bool) := Finset.univ.filter (fun y => ∃ x ∈ M, ∃ a : A, y = flipBit x a)
  have hkey : ∃ x ∈ M, ∃ a₃ : A, ∃ d₃ ∈ D,
      ∀ u ∈ S, (∀ b : A, b ≠ a₃ → u b.1 = x b) → u d₃ ≠ w d₃ := by
    by_contra hbad
    push Not at hbad
    have hfiber_flip_ge2 : ∀ x ∈ M, ∀ a₃ : A, 2 ≤ (fiber (flipBit x a₃)).card := by
      intro x hx a₃
      have hfib_eq : fiber (flipBit x a₃) = S.filter (fun u => ∀ b : A, b ≠ a₃ → u b.1 = x b) := by
        ext u
        simp only [fiber, Finset.mem_filter]
        constructor
        · rintro ⟨huS, hpu⟩
          refine ⟨huS, fun b hba => ?_⟩
          have h1 := congrFun hpu b
          simpa only [projA, flipBit, Function.update_of_ne hba] using h1
        · rintro ⟨huS, hagree⟩
          refine ⟨huS, eq_flipBit_of_ne_of_eq ?_ hagree⟩
          intro heqa
          have hpu : projA u = x := by
            funext b
            by_cases hba : b = a₃
            · subst hba; exact heqa
            · exact hagree b hba
          have hmem : u ∈ fiber x := Finset.mem_filter.mpr ⟨huS, hpu⟩
          have hempty : fiber x = ∅ := (Finset.mem_filter.mp hx).2
          rw [hempty] at hmem
          exact Finset.notMem_empty u hmem
      by_contra hlt
      have hle1 : (fiber (flipBit x a₃)).card ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · have hDne : D.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨d₃, hd₃⟩ := hDne
        obtain ⟨u, huS, hagree, _⟩ := hbad x hx a₃ d₃ hd₃
        have hu_mem : u ∈ fiber (flipBit x a₃) := by
          rw [hfib_eq]; exact Finset.mem_filter.mpr ⟨huS, hagree⟩
        have hpos : 0 < (fiber (flipBit x a₃)).card := Finset.card_pos.mpr ⟨u, hu_mem⟩
        omega
      · obtain ⟨u₀, hu₀_eq⟩ := Finset.card_eq_one.mp h1
        have hu₀_mem : u₀ ∈ fiber (flipBit x a₃) := by rw [hu₀_eq]; exact Finset.mem_singleton_self u₀
        have hu₀S : u₀ ∈ S := (Finset.mem_filter.mp hu₀_mem).1
        have hnot_cube : u₀ ∉ cubeOn A w := fun hc => hw u₀ hc hu₀S
        have hexD : ∃ d₃ ∈ D, u₀ d₃ ≠ w d₃ := by
          by_contra hall
          push Not at hall
          apply hnot_cube
          intro i hiA
          exact hall i ((hmemD i).mpr hiA)
        obtain ⟨d₃, hd₃, hu₀_ne⟩ := hexD
        obtain ⟨u, huS, hagree, hu_eq_w⟩ := hbad x hx a₃ d₃ hd₃
        have hu_mem : u ∈ fiber (flipBit x a₃) := by
          rw [hfib_eq]; exact Finset.mem_filter.mpr ⟨huS, hagree⟩
        rw [hu₀_eq, Finset.mem_singleton] at hu_mem
        subst hu_mem
        exact hu₀_ne hu_eq_w
    have hN_ge2 : ∀ y ∈ N, 2 ≤ (fiber y).card := by
      intro y hy
      obtain ⟨x, hx, a₃, rfl⟩ := (Finset.mem_filter.mp hy).2
      exact hfiber_flip_ge2 x hx a₃
    have hdisjMN : Disjoint M N := by
      rw [Finset.disjoint_left]
      intro y hyM hyN
      have h2 := hN_ge2 y hyN
      have h0 : (fiber y).card = 0 := by rw [(Finset.mem_filter.mp hyM).2]; rfl
      omega
    have hrest_ge1 : ∀ y ∈ (Finset.univ \ (M ∪ N)), 1 ≤ (fiber y).card := by
      intro y hy
      have hyM : y ∉ M := fun h => (Finset.mem_sdiff.mp hy).2 (Finset.mem_union_left N h)
      have hne : fiber y ≠ ∅ := fun h => hyM (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)
      exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    have hsum_S : S.card = ∑ y : A → Bool, (fiber y).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (fun u _ => Finset.mem_univ (projA u))]
      congr 1; ext y; simp only [fiber, Finset.sum_const, smul_eq_mul, mul_one]
    have hcardA_fun : (Finset.univ : Finset (A → Bool)).card = 8 := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hA]; norm_num
    have hsplit_univ : (Finset.univ : Finset (A → Bool)) = (M ∪ N) ∪ (Finset.univ \ (M ∪ N)) := by
      ext y; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
    have hsum_split : ∑ y : A → Bool, (fiber y).card =
        (∑ y ∈ M, (fiber y).card) + (∑ y ∈ N, (fiber y).card) +
        ∑ y ∈ (Finset.univ \ (M ∪ N)), (fiber y).card := by
      conv_lhs => rw [hsplit_univ]
      rw [Finset.sum_union disjoint_sdiff_self_right, Finset.sum_union hdisjMN]
    have hsumN : 2 * N.card ≤ ∑ y ∈ N, (fiber y).card := by
      calc 2 * N.card = ∑ _y ∈ N, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ y ∈ N, (fiber y).card := Finset.sum_le_sum hN_ge2
    have hsumRest : (Finset.univ \ (M ∪ N)).card ≤ ∑ y ∈ (Finset.univ \ (M ∪ N)), (fiber y).card := by
      calc (Finset.univ \ (M ∪ N)).card = ∑ _y ∈ (Finset.univ \ (M ∪ N)), 1 := by simp
        _ ≤ ∑ y ∈ (Finset.univ \ (M ∪ N)), (fiber y).card := Finset.sum_le_sum hrest_ge1
    have hcard_rest : (M ∪ N).card + (Finset.univ \ (M ∪ N)).card = 8 := by
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right, ← hsplit_univ, hcardA_fun]
    have hcard_MN : (M ∪ N).card = M.card + N.card := Finset.card_union_of_disjoint hdisjMN
    have hN_lt_M : N.card < M.card := by omega
    -- Injection M ×ˢ univ → N ×ˢ univ via (x, a) ↦ (flipBit x a, a)
    let f : (A → Bool) × A → (A → Bool) × A := fun p => (flipBit p.1 p.2, p.2)
    have hf_maps : (M ×ˢ (Finset.univ : Finset A)).image f ⊆ N ×ˢ (Finset.univ : Finset A) := by
      intro q hq
      obtain ⟨⟨x, a⟩, hxa, rfl⟩ := Finset.mem_image.mp hq
      have hxM : x ∈ M := (Finset.mem_product.mp hxa).1
      refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ a⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxM, a, rfl⟩
    have hf_inj : Set.InjOn f ((M ×ˢ (Finset.univ : Finset A) : Finset ((A → Bool) × A)) : Set _) := by
      intro ⟨x₁, a₁⟩ _ ⟨x₂, a₂⟩ _ heq
      dsimp only [f] at heq
      have ha : a₁ = a₂ := congrArg Prod.snd heq
      subst ha
      have hfl : flipBit x₁ a₁ = flipBit x₂ a₁ := congrArg Prod.fst heq
      have hx : x₁ = x₂ := by
        calc x₁ = flipBit (flipBit x₁ a₁) a₁ := (flipBit_flipBit x₁ a₁).symm
          _ = flipBit (flipBit x₂ a₁) a₁ := by rw [hfl]
          _ = x₂ := flipBit_flipBit x₂ a₁
      exact Prod.ext hx rfl
    have hcard_inj : M.card * 3 ≤ N.card * 3 := by
      have hcardA_type : (Finset.univ : Finset A).card = 3 := by
        rw [Finset.card_univ, Fintype.card_coe, hA]
      calc M.card * 3 = (M ×ˢ (Finset.univ : Finset A)).card := by
            rw [Finset.card_product, hcardA_type]
        _ = ((M ×ˢ (Finset.univ : Finset A)).image f).card := (Finset.card_image_of_injOn hf_inj).symm
        _ ≤ (N ×ˢ (Finset.univ : Finset A)).card := Finset.card_le_card hf_maps
        _ = N.card * 3 := by rw [Finset.card_product, hcardA_type]
    omega
  -- Step 3: Pick d₁ ∈ D \ {d₃} and a₁ ∈ A \ {a₃} for the 3-step facet path
  obtain ⟨x, hxM, a₃, d₃, hd₃D, hkey_prop⟩ := hkey
  have hD_er : (D.erase d₃).card = 2 := by rw [Finset.card_erase_of_mem hd₃D, hD]
  obtain ⟨d₁, hd₁_er⟩ := Finset.card_pos.mp (show 0 < (D.erase d₃).card by omega)
  have hd₁_ne : d₁ ≠ d₃ := (Finset.mem_erase.mp hd₁_er).1
  have hd₁D : d₁ ∈ D := (Finset.mem_erase.mp hd₁_er).2
  have hex_a₁ : ∃ a₁ : A, a₁ ≠ a₃ ∧ ∀ u ∈ S, (∀ d ∈ D, d ≠ d₁ → u d = w d) → u a₁.1 ≠ x a₁ := by
    by_cases hex : ∃ u₀ ∈ S, ∀ d ∈ D, d ≠ d₁ → u₀ d = w d
    · obtain ⟨u₀, hu₀S, hu₀D⟩ := hex
      have hu₀_d₃ : u₀ d₃ = w d₃ := hu₀D d₃ hd₃D hd₁_ne.symm
      have hnot_all : ¬ ∀ b : A, b ≠ a₃ → u₀ b.1 = x b := fun hall => hkey_prop u₀ hu₀S hall hu₀_d₃
      push Not at hnot_all
      obtain ⟨a₁, ha₁_ne, ha₁_diff⟩ := hnot_all
      refine ⟨a₁, ha₁_ne, fun u huS huD => ?_⟩
      have hu_eq : u = u₀ := by
        apply htrans u huS u₀ hu₀S
        intro i hiA
        have hiD : i ∈ D := (hmemD i).mpr hiA
        by_cases hid : i = d₁
        · subst hid
          have hne_u : u i ≠ w i := by
            intro heqw
            apply hw u _ huS
            intro j hjA
            have hjD : j ∈ D := (hmemD j).mpr hjA
            by_cases hjd : j = i
            · subst hjd; exact heqw
            · exact huD j hjD hjd
          have hne_u₀ : u₀ i ≠ w i := by
            intro heqw
            apply hw u₀ _ hu₀S
            intro j hjA
            have hjD : j ∈ D := (hmemD j).mpr hjA
            by_cases hjd : j = i
            · subst hjd; exact heqw
            · exact hu₀D j hjD hjd
          cases h1 : u i <;> cases h2 : u₀ i <;> cases h3 : w i <;> simp_all
        · rw [huD i hiD hid, hu₀D i hiD hid]
      rw [hu_eq]
      exact ha₁_diff
    · push Not at hex
      have hA_er : (A.erase a₃.1).card = 2 := by rw [Finset.card_erase_of_mem a₃.2, hA]
      obtain ⟨a₁v, ha₁_er⟩ := Finset.card_pos.mp (show 0 < (A.erase a₃.1).card by omega)
      have ha₁_ne : a₁v ≠ a₃.1 := (Finset.mem_erase.mp ha₁_er).1
      have ha₁A : a₁v ∈ A := (Finset.mem_erase.mp ha₁_er).2
      refine ⟨⟨a₁v, ha₁A⟩, fun h => ha₁_ne (congrArg Subtype.val h), fun u huS huD => ?_⟩
      obtain ⟨d, hdD, hdd₁, hne⟩ := hex u huS
      exact absurd (huD d hdD hdd₁) hne
  obtain ⟨a₁, ha₁_ne, ha₁_prop⟩ := hex_a₁
  -- Step 4: Construct the 4 intact 3-cubes and chain the 3 facet steps
  let xhat : ι → Bool := fun i => if h : i ∈ A then x ⟨i, h⟩ else w i
  have hxhat_A : ∀ b : A, xhat b.1 = x b := fun b => dif_pos b.2
  have hxhat_D : ∀ d ∈ D, xhat d = w d := fun d hd => dif_neg ((hmemD d).mp hd)
  let F₀ : Finset ι := A
  let F₁ : Finset ι := insert d₁ (A.erase a₁.1)
  let F₂ : Finset ι := insert a₃.1 (D.erase d₃)
  let F₃ : Finset ι := D
  have hF₁_card : F₁.card = 3 := by
    have hd₁_notA : d₁ ∉ A.erase a₁.1 := fun h => (hmemD d₁).mp hd₁D (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem hd₁_notA, Finset.card_erase_of_mem a₁.2, hA]
  have hF₂_card : F₂.card = 3 := by
    have ha₃_notD : a₃.1 ∉ D.erase d₃ := fun h => (hmemA a₃.1).mp a₃.2 (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem ha₃_notD, Finset.card_erase_of_mem hd₃D, hD]
  have hC₀_eq : cubeOn F₀ xhat = cubeOn A w := by
    ext y
    simp only [cubeOn, F₀, Set.mem_ofPred_eq]
    constructor <;> intro hy i hiA
    · rw [hy i hiA]; exact hxhat_D i ((hmemD i).mpr hiA)
    · rw [hy i hiA, hxhat_D i ((hmemD i).mpr hiA)]
  have hint₀ : intact (cubeOn F₀ xhat) := by
    refine ⟨⟨F₀, xhat, hA, rfl⟩, ?_⟩
    rw [hC₀_eq]; exact hw
  have hint₁ : intact (cubeOn F₁ xhat) := by
    refine ⟨⟨F₁, xhat, hF₁_card, rfl⟩, fun y hy hyS => ?_⟩
    have ha₁_notF₁ : a₁.1 ∉ F₁ := by
      simp only [F₁, Finset.mem_insert, Finset.mem_erase, not_or]
      exact ⟨fun heq => (hmemD d₁).mp hd₁D (heq ▸ a₁.2), fun h => h.1 rfl⟩
    have hya₁ : y a₁.1 = x a₁ := by rw [hy a₁.1 ha₁_notF₁, hxhat_A a₁]
    have hyD : ∀ d ∈ D, d ≠ d₁ → y d = w d := by
      intro d hdD hdd₁
      have hd_notF₁ : d ∉ F₁ := by
        simp only [F₁, Finset.mem_insert, Finset.mem_erase, not_or]
        exact ⟨hdd₁, fun h => (hmemD d).mp hdD h.2⟩
      rw [hy d hd_notF₁, hxhat_D d hdD]
    exact ha₁_prop y hyS hyD hya₁
  have hint₂ : intact (cubeOn F₂ xhat) := by
    refine ⟨⟨F₂, xhat, hF₂_card, rfl⟩, fun y hy hyS => ?_⟩
    have hd₃_notF₂ : d₃ ∉ F₂ := by
      simp only [F₂, Finset.mem_insert, Finset.mem_erase, not_or]
      exact ⟨fun heq => (hmemA a₃.1).mp a₃.2 (heq ▸ hd₃D), fun h => h.1 rfl⟩
    have hyd₃ : y d₃ = w d₃ := by rw [hy d₃ hd₃_notF₂, hxhat_D d₃ hd₃D]
    have hyA : ∀ b : A, b ≠ a₃ → y b.1 = x b := by
      intro b hba₃
      have hb_notF₂ : b.1 ∉ F₂ := by
        simp only [F₂, Finset.mem_insert, Finset.mem_erase, not_or]
        exact ⟨fun heq => hba₃ (Subtype.ext heq), fun h => (hmemA b.1).mp b.2 h.2⟩
      rw [hy b.1 hb_notF₂, hxhat_A b]
    exact hkey_prop y hyS hyA hyd₃
  have hint₃ : intact (cubeOn F₃ xhat) := by
    refine ⟨⟨F₃, xhat, hD, rfl⟩, fun y hy hyS => ?_⟩
    have hpy : projA y = x := by
      funext b
      have hb_notD : b.1 ∉ F₃ := (hmemA b.1).mp b.2
      rw [show projA y b = y b.1 from rfl, hy b.1 hb_notD, hxhat_A b]
    have hy_fib : y ∈ fiber x := Finset.mem_filter.mpr ⟨hyS, hpy⟩
    rw [(Finset.mem_filter.mp hxM).2] at hy_fib
    exact Finset.notMem_empty y hy_fib
  have hmono : ∀ {G F : Finset ι}, G ⊆ F → cubeOn G xhat ⊆ cubeOn F xhat :=
    fun hGF y hy i hiF => hy i (fun hiG => hiF (hGF hiG))
  have hstep₀₁ : facetOn (cubeOn F₀ xhat) (cubeOn F₁ xhat) := by
    refine ⟨hint₀, hint₁, A.erase a₁.1, xhat, by rw [Finset.card_erase_of_mem a₁.2, hA],
      hmono (Finset.erase_subset _ _), hmono (Finset.subset_insert _ _)⟩
  have hstep₁₂ : facetOn (cubeOn F₁ xhat) (cubeOn F₂ xhat) := by
    let G₁₂ : Finset ι := {a₃.1, d₁}
    have hne_ad : a₃.1 ≠ d₁ := fun heq => (hmemD d₁).mp hd₁D (heq ▸ a₃.2)
    have hG₁₂_card : G₁₂.card = 2 := Finset.card_pair hne_ad
    have hG₁₂_F₁ : G₁₂ ⊆ F₁ := by
      intro i hi
      simp only [G₁₂, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => ha₁_ne (Subtype.ext h.symm), a₃.2⟩)
      · exact Finset.mem_insert_self _ _
    have hG₁₂_F₂ : G₁₂ ⊆ F₂ := by
      intro i hi
      simp only [G₁₂, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hd₁_ne, hd₁D⟩)
    exact ⟨hint₁, hint₂, G₁₂, xhat, hG₁₂_card, hmono hG₁₂_F₁, hmono hG₁₂_F₂⟩
  have hstep₂₃ : facetOn (cubeOn F₂ xhat) (cubeOn F₃ xhat) := by
    refine ⟨hint₂, hint₃, D.erase d₃, xhat, by rw [Finset.card_erase_of_mem hd₃D, hD],
      hmono (Finset.subset_insert _ _), hmono (Finset.erase_subset _ _)⟩
  refine ⟨xhat, hint₃, ?_⟩
  rw [← hC₀_eq]
  exact Relation.ReflTransGen.head hstep₀₁
    (Relation.ReflTransGen.head hstep₁₂
      (Relation.ReflTransGen.head hstep₂₃ Relation.ReflTransGen.refl))

end Mo285963R1H1R1H1

theorem OMA.solution : OMA.R_mo_285963_R1_H1_R1.H1 :=
  Mo285963R1H1R1H1.H1_proved
