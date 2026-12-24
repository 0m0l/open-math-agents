import OMAReductions.R_arxiv_2608_04760_R1_H4_R1_H4_R1

namespace H4Basic

open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R1

lemma mem_restricted {A : Finset ℕ} {s : ℕ} :
    s ∈ restrictedSumset A ↔ ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a + b = s := by
  simp only [restrictedSumset, Finset.mem_image, Finset.mem_filter,
    Prod.exists]
  aesop

lemma mem_restricted_lt {A : Finset ℕ} {s : ℕ} :
    s ∈ restrictedSumset A ↔ ∃ a ∈ A, ∃ b ∈ A, a < b ∧ a + b = s := by
  rw [mem_restricted]
  constructor
  · rintro ⟨a, ha, b, hb, hn, he⟩
    rcases lt_or_gt_of_ne hn with h | h
    · exact ⟨a, ha, b, hb, h, he⟩
    · exact ⟨b, hb, a, ha, h, by omega⟩
  · rintro ⟨a, ha, b, hb, hn, he⟩
    exact ⟨a, ha, b, hb, hn.ne, he⟩

lemma reflect_card (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
    (A.image (fun a => l - a)).card = A.card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb he
  dsimp at he
  have := hA a ha
  have := hA b hb
  omega

lemma restricted_reflect (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
    restrictedSumset (A.image (fun a => l - a)) =
      (restrictedSumset A).image (fun s => 2 * l - s) := by
  ext s
  constructor
  · intro hs
    obtain ⟨a, ha, b, hb, hn, he⟩ := mem_restricted.mp hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    have hxL := hA x hx
    have hyL := hA y hy
    exact Finset.mem_image.mpr ⟨x+y, add_mem_restrictedSumset hx hy (by omega), by omega⟩
  · intro hs
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨a, ha, b, hb, hn, rfl⟩ := mem_restricted.mp hv
    have haL := hA a ha
    have hbL := hA b hb
    exact mem_restricted.mpr ⟨l-a, Finset.mem_image.mpr ⟨a,ha,rfl⟩,
      l-b, Finset.mem_image.mpr ⟨b,hb,rfl⟩, by omega, by omega⟩

lemma reflect_sum_card (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
    (restrictedSumset (A.image (fun a => l - a))).card = (restrictedSumset A).card := by
  rw [restricted_reflect A l hA]
  apply reflect_card
  intro s hs
  obtain ⟨a,ha,b,hb,_,rfl⟩ := mem_restricted.mp hs
  have := hA a ha
  have := hA b hb
  omega

lemma generated_pair_earlier (A : Finset ℕ) {s : ℕ}
    (hs : s ∈ restrictedSumset (A.erase 0)) :
    ∃ a ∈ A, ∃ b ∈ A, 0 < a ∧ a < b ∧ b < s ∧ a+b=s := by
  obtain ⟨a,ha,b,hb,hab,he⟩ := mem_restricted_lt.mp hs
  have ha0 := Finset.ne_of_mem_erase ha
  exact ⟨a,Finset.mem_of_mem_erase ha,b,Finset.mem_of_mem_erase hb,by omega,hab,by omega,he⟩

lemma generated_coefficients (A : Finset ℕ) (x y : ℕ)
    (hgen : ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0)) :
    ∀ a ∈ A, ∃ u v : ℕ, a=u*x+v*y := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro ha
    by_cases h0 : a=0
    · exact ⟨0,0,by omega⟩
    by_cases hx : a=x
    · exact ⟨1,0,by omega⟩
    by_cases hy : a=y
    · exact ⟨0,1,by omega⟩
    obtain ⟨b,hb,c,hc,hb0,hbc,hca,he⟩ := generated_pair_earlier A (hgen a ha h0 hx hy)
    obtain ⟨u,v,huv⟩ := ih b (by omega) hb
    obtain ⟨w,z,hwz⟩ := ih c hca hc
    exact ⟨u+w,v+z,by rw [← he,huv,hwz]; ring⟩

lemma generated_gcd (A : Finset ℕ) (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A)
    (hgen : ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0)) :
    A.gcd id = Nat.gcd x y := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Finset.gcd_dvd hx (f := id)) (Finset.gcd_dvd hy (f := id))
  · apply Finset.dvd_gcd_iff.mpr
    intro a ha
    obtain ⟨u,v,he⟩ := generated_coefficients A x y hgen a ha
    change Nat.gcd x y ∣ a
    rw [he]
    exact Nat.dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left x y) u)
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_right x y) v)


end H4Basic

namespace H2Proof

open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R1 H4Basic

lemma small_mod (n t s : ℕ) (ht : t < 2 * n) (_hs : s < n)
    (h : t % n = s) : t = s ∨ t = s + n := by
  by_cases hn : t < n
  · rw [Nat.mod_eq_of_lt hn] at h
    exact Or.inl h
  · have htn : n ≤ t := by omega
    have hsub : t - n < n := by omega
    rw [Nat.mod_eq_sub_mod htn, Nat.mod_eq_of_lt hsub] at h
    exact Or.inr (by omega)

lemma double_val {n : ℕ} [NeZero n] (x s : ZMod n) (h : x + x = s) :
    2 * x.val = s.val ∨ 2 * x.val = s.val + n := by
  have hv := congrArg ZMod.val h
  rw [ZMod.val_add] at hv
  have hx := ZMod.val_lt x
  simpa only [two_mul] using small_mod n (x.val + x.val) s.val
    (by omega) (ZMod.val_lt s) hv

lemma fixed_card_bound (n : ℕ) [NeZero n] (s : ZMod n) :
    (Finset.univ.filter (fun x : ZMod n => x + x = s)).card ≤ 2 - n % 2 := by
  classical
  let F := Finset.univ.filter (fun x : ZMod n => x + x = s)
  have hinj := ZMod.val_injective n
  by_cases hn : n % 2 = 0
  · rw [hn]
    change F.card ≤ 2
    apply (Finset.card_le_card_of_injOn (fun x : ZMod n => x.val)
      (t := {s.val / 2, (s.val + n) / 2}) ?_ (by
        intro a ha b hb he
        exact hinj he)).trans Finset.card_le_two
    intro x hx
    have he := double_val x s (Finset.mem_filter.mp hx).2
    change x.val ∈ ({s.val / 2, (s.val + n) / 2} : Finset ℕ)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · have hn1 : n % 2 = 1 := by omega
    rw [hn1]
    change F.card ≤ 1
    by_cases hs : s.val % 2 = 0
    · apply (Finset.card_le_card_of_injOn (fun x : ZMod n => x.val)
        (t := {s.val / 2}) ?_ (by
          intro a ha b hb he
          exact hinj he)).trans (by simp)
      intro x hx
      have he := double_val x s (Finset.mem_filter.mp hx).2
      change x.val ∈ ({s.val / 2} : Finset ℕ)
      simp only [Finset.mem_singleton]
      omega
    · apply (Finset.card_le_card_of_injOn (fun x : ZMod n => x.val)
        (t := {(s.val + n) / 2}) ?_ (by
          intro a ha b hb he
          exact hinj he)).trans (by simp)
      intro x hx
      have he := double_val x s (Finset.mem_filter.mp hx).2
      change x.val ∈ ({(s.val + n) / 2} : Finset ℕ)
      simp only [Finset.mem_singleton]
      omega

lemma cyclic_reflection (n : ℕ) [NeZero n] (B : Finset (ZMod n))
    (hB : B.card = n / 2 + 1) (s : ZMod n)
    (hs : ∀ x ∈ B, ∀ y ∈ B, x + y = s → x = y) :
    (∀ x : ZMod n, (if x ∈ B then (1 : ℤ) else 0) +
      (if s - x ∈ B then (1 : ℤ) else 0) = 1 +
      (if x + x = s then (1 : ℤ) else 0)) ∧
      ∃ x : ZMod n, x + x = s := by
  classical
  let C := B.image (fun x => s - x)
  let F := Finset.univ.filter (fun x : ZMod n => x + x = s)
  have hC : C.card = B.card := Finset.card_image_of_injective _
    (fun x y h => sub_right_injective h)
  have hi : B ∩ C ⊆ F := by
    intro x hx
    obtain ⟨hxB, hxC⟩ := Finset.mem_inter.mp hx
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hxC
    have hxy : x + y = s := by rw [← he]; abel
    have hsame := hs x hxB y hy hxy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hsame] using hxy⟩
  have huc : (B ∪ C).card ≤ n := by
    simpa only [Finset.card_univ, ZMod.card] using
      Finset.card_le_card (Finset.subset_univ (B ∪ C))
  have hic := Finset.card_le_card hi
  have hfc := fixed_card_bound n s
  change F.card ≤ 2 - n % 2 at hfc
  have hcount := Finset.card_union_add_card_inter B C
  rw [hC, hB] at hcount
  have heuc : (B ∪ C).card = n := by omega
  have heic : F.card ≤ (B ∩ C).card := by omega
  have heI : B ∩ C = F := Finset.eq_of_subset_of_card_le hi heic
  have heU : B ∪ C = Finset.univ := Finset.eq_of_subset_of_card_le
    (Finset.subset_univ _) (by simpa only [Finset.card_univ, ZMod.card] using heuc.ge)
  have hmemC (x : ZMod n) : x ∈ C ↔ s - x ∈ B := by
    constructor
    · intro hx
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hx
      have hsy : s - x = y := by rw [← he]; abel
      simpa only [hsy] using hy
    · intro hx
      exact Finset.mem_image.mpr ⟨s - x, hx, by abel⟩
  constructor
  · intro x
    have hu : x ∈ B ∨ s - x ∈ B := by
      rw [← hmemC, ← Finset.mem_union, heU]
      exact Finset.mem_univ x
    have hf : (x ∈ B ∧ s - x ∈ B) ↔ x + x = s := by
      rw [← hmemC, ← Finset.mem_inter, heI]
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> simp_all
  · have hpos : 0 < F.card := by omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    exact ⟨x, (Finset.mem_filter.mp hx).2⟩

lemma three_missing (n : ℕ) [NeZero n] (B : Finset (ZMod n))
    (hB : B.card = n / 2 + 1) (s t u : ZMod n)
    (hs : ∀ x ∈ B, ∀ y ∈ B, x + y = s → x = y)
    (ht : ∀ x ∈ B, ∀ y ∈ B, x + y = t → x = y)
    (hu : ∀ x ∈ B, ∀ y ∈ B, x + y = u → x = y)
    (hst : s ≠ t) (hsu : s ≠ u) : t + t = u + u := by
  classical
  let f := fun x : ZMod n => if x ∈ B then (1 : ℤ) else 0
  have hb (x : ZMod n) : 0 ≤ f x ∧ f x ≤ 1 := by
    dsimp [f]
    split_ifs <;> omega
  obtain ⟨hrS, a, ha⟩ := cyclic_reflection n B hB s hs
  have hrT := (cyclic_reflection n B hB t ht).1
  have hrU := (cyclic_reflection n B hB u hu).1
  change ∀ x, f x + f (s - x) = 1 + if x + x = s then 1 else 0 at hrS
  change ∀ x, f x + f (t - x) = 1 + if x + x = t then 1 else 0 at hrT
  change ∀ x, f x + f (u - x) = 1 + if x + x = u then 1 else 0 at hrU
  have hsa : s - a = a := by rw [← ha]; abel
  have hfa : f a = 1 := by
    have hh := hrS a
    rw [hsa, if_pos ha] at hh
    omega
  have hft : f (t - a) = 0 := by
    have hh := hrT a
    rw [hfa, if_neg (by simpa only [ha] using hst)] at hh
    omega
  have hfu : f (u - a) = 0 := by
    have hh := hrU a
    rw [hfa, if_neg (by simpa only [ha] using hsu)] at hh
    omega
  have hftu : f (t - (u - a)) = 1 := by
    have hh := hrT (u - a)
    have hhbound := hb (t - (u - a))
    rw [hfu] at hh
    split_ifs at hh <;> omega
  have hfut : f (u - (t - a)) = 1 := by
    have hh := hrU (t - a)
    have hhbound := hb (u - (t - a))
    rw [hft] at hh
    split_ifs at hh <;> omega
  have hearg : s - (t - (u - a)) = u - (t - a) := by rw [← ha]; abel
  have he : (t - (u - a)) + (t - (u - a)) = s := by
    have hh := hrS (t - (u - a))
    rw [hearg, hftu, hfut] at hh
    split_ifs at hh with hhfix
    · exact hhfix
    · omega
  linear_combination he - ha

lemma cyclic_missing_bound (n : ℕ) [NeZero n] (B M : Finset (ZMod n))
    (hB : B.card = n / 2 + 1)
    (hM : ∀ s ∈ M, ∀ x ∈ B, ∀ y ∈ B, x + y = s → x = y) :
    M.card ≤ 2 := by
  classical
  by_contra hc
  obtain ⟨s, hs, t, ht, u, hu, hst, hsu, htu⟩ := Finset.two_lt_card.mp
    (by omega : 2 < M.card)
  have htu2 := three_missing n B hB s t u (hM s hs) (hM t ht) (hM u hu) hst hsu
  have hsu2 := three_missing n B hB t s u (hM t ht) (hM s hs) (hM u hu) hst.symm htu
  have hsub : ({s, t, u} : Finset (ZMod n)) ⊆
      Finset.univ.filter (fun x => x + x = u + u) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [hsu2, htu2]
  have hcard : ({s, t, u} : Finset (ZMod n)).card = 3 := by
    simp [hst, hsu, htu]
  have hc1 := Finset.card_le_card hsub
  have hc2 := fixed_card_bound n (u + u)
  rw [hcard] at hc1
  omega

lemma sumset_subset (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
    OMA.S_arxiv_2608_04760.restrictedSumset A ⊆ Finset.Icc 1 (2 * l - 1) := by
  intro s hs
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨habA, hne⟩ := Finset.mem_filter.mp hab
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp habA
  have hal := hA a ha
  have hbl := hA b hb
  apply Finset.mem_Icc.mpr
  change a ≠ b at hne
  change 1 ≤ a + b ∧ a + b ≤ 2 * l - 1
  omega

lemma missing_info (A : Finset ℕ) (l s : ℕ) (hlpos : 0 < l)
    (h0 : 0 ∈ A) (hl : l ∈ A)
    (hs : s ∈ Finset.Icc 1 (2 * l - 1))
    (hsS : s ∉ OMA.S_arxiv_2608_04760.restrictedSumset A) :
    0 < (if s < l then s else s - l) ∧
      (if s < l then s else s - l) < l ∧
      (if s < l then s else s - l) ∉ A := by
  have hbounds := Finset.mem_Icc.mp hs
  have hsl : s ≠ l := by
    intro he
    have hmem := OMA.R_arxiv_2608_04760_R1.add_mem_restrictedSumset h0 hl
      (Nat.ne_of_lt hlpos)
    apply hsS
    simpa only [Nat.zero_add, he] using hmem
  by_cases h : s < l
  · simp only [if_pos h]
    refine ⟨by omega, h, ?_⟩
    intro hsA
    have hmem := OMA.R_arxiv_2608_04760_R1.add_mem_restrictedSumset h0 hsA
      (by omega : 0 ≠ s)
    exact hsS (by simpa only [Nat.zero_add] using hmem)
  · simp only [if_neg h]
    have hls : l < s := by omega
    have hdiff : s - l < l := by omega
    refine ⟨by omega, hdiff, ?_⟩
    intro hsA
    have hmem := OMA.R_arxiv_2608_04760_R1.add_mem_restrictedSumset hl hsA
      (Nat.ne_of_gt hdiff)
    have he : l + (s - l) = s := by omega
    exact hsS (he ▸ hmem)

lemma gap_count (A : Finset ℕ) (l : ℕ) (hlpos : 0 < l)
    (h0 : 0 ∈ A) (hl : l ∈ A) (hA : ∀ a ∈ A, a ≤ l) :
    let R := OMA.S_arxiv_2608_04760.restrictedSumset A
    let H := Finset.range (l + 1) \ A
    R.card + (H.filter (fun b => b ∉ R ∧ l + b ∉ R)).card + 2 =
      l + A.card + (H.filter (fun b => b ∈ R ∧ l + b ∈ R)).card := by
  classical
  let R := OMA.S_arxiv_2608_04760.restrictedSumset A
  let H := Finset.range (l + 1) \ A
  let L := H.filter (fun b => b ∉ R)
  let U := H.filter (fun b => l + b ∉ R)
  let M := Finset.Icc 1 (2 * l - 1) \ R
  have hH (b : ℕ) (hb : b ∈ H) : 0 < b ∧ b < l := by
    obtain ⟨hbI, hbA⟩ := Finset.mem_sdiff.mp hb
    have hbnd := Finset.mem_range.mp hbI
    have hb0 : b ≠ 0 := fun he => hbA (he ▸ h0)
    have hbl : b ≠ l := fun he => hbA (he ▸ hl)
    omega
  have heM : M = L ∪ U.image (fun b => l + b) := by
    ext s
    constructor
    · intro hs
      obtain ⟨hsI, hsR⟩ := Finset.mem_sdiff.mp hs
      have hi := missing_info A l s hlpos h0 hl hsI hsR
      by_cases hsl : s < l
      · simp only [if_pos hsl] at hi
        apply Finset.mem_union_left
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
          ⟨Finset.mem_range.mpr (by omega), hi.2.2⟩, hsR⟩
      · simp only [if_neg hsl] at hi
        apply Finset.mem_union_right
        have he : l + (s - l) = s := by omega
        refine Finset.mem_image.mpr ⟨s - l, ?_, he⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
          ⟨Finset.mem_range.mpr (by omega), hi.2.2⟩, by rwa [he]⟩
    · intro hs
      rcases Finset.mem_union.mp hs with hs | hs
      · obtain ⟨hsH, hsR⟩ := Finset.mem_filter.mp hs
        have hi := hH s hsH
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr (by omega), hsR⟩
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨hbH, hbR⟩ := Finset.mem_filter.mp hb
        have hi := hH b hbH
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr (by omega), hbR⟩
  have hd : Disjoint L (U.image (fun b => l + b)) := by
    rw [Finset.disjoint_left]
    intro s hs ht
    have hi := hH s (Finset.mem_filter.mp hs).1
    obtain ⟨b, hb, he⟩ := Finset.mem_image.mp ht
    omega
  have hcM : M.card = L.card + U.card := by
    rw [heM, Finset.card_union_of_disjoint hd,
      Finset.card_image_of_injective _ (add_right_injective l)]
  have heW : H.filter (fun b => b ∉ R ∧ l + b ∉ R) = L ∩ U := by
    ext b
    simp only [L, U, Finset.mem_filter, Finset.mem_inter]
    tauto
  have heD : H.filter (fun b => b ∈ R ∧ l + b ∈ R) = H \ (L ∪ U) := by
    ext b
    simp only [L, U, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hsub : L ∪ U ⊆ H := Finset.union_subset (Finset.filter_subset _ _)
    (Finset.filter_subset _ _)
  have hcD := Finset.card_sdiff_add_card_eq_card hsub
  have hcLU := Finset.card_union_add_card_inter L U
  have hcH := Finset.card_sdiff_add_card_eq_card (show A ⊆ Finset.range (l + 1) from
    fun a ha => Finset.mem_range.mpr (Nat.lt_succ_of_le (hA a ha)))
  change H.card + A.card = (Finset.range (l + 1)).card at hcH
  rw [Finset.card_range] at hcH
  have hcR := Finset.card_sdiff_add_card_eq_card (sumset_subset A l hA)
  change M.card + R.card = (Finset.Icc 1 (2 * l - 1)).card at hcR
  rw [Nat.card_Icc] at hcR
  change R.card + (H.filter (fun b => b ∉ R ∧ l + b ∉ R)).card + 2 =
    l + A.card + (H.filter (fun b => b ∈ R ∧ l + b ∈ R)).card
  rw [heW, heD]
  omega

lemma cast_injective_below (n : ℕ) [NeZero n] {a b : ℕ} (ha : a < n) (hb : b < n)
    (h : (a : ZMod n) = (b : ZMod n)) : a = b := by
  have hv := congrArg ZMod.val h
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hv

lemma cyclic_image_card (A : Finset ℕ) (n : ℕ) [NeZero n]
    (hn : n ∈ A) (hA : ∀ a ∈ A, a ≤ n) :
    ((A.erase n).image (fun a : ℕ => (a : ZMod n))).card = A.card - 1 := by
  rw [Finset.card_image_of_injOn, Finset.card_erase_of_mem hn]
  intro a ha b hb he
  have ha1 := hA a (Finset.mem_of_mem_erase ha)
  have ha2 := Finset.ne_of_mem_erase ha
  have hb1 := hA b (Finset.mem_of_mem_erase hb)
  have hb2 := Finset.ne_of_mem_erase hb
  exact cast_injective_below n (by omega) (by omega) he

lemma mem_cyclic_image (A : Finset ℕ) (n x : ℕ) [NeZero n]
    (hA : ∀ a ∈ A, a ≤ n) (hx : x < n) :
    (x : ZMod n) ∈ (A.erase n).image (fun a : ℕ => (a : ZMod n)) ↔ x ∈ A := by
  constructor
  · intro hh
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hh
    have ha1 := hA a (Finset.mem_of_mem_erase ha)
    have ha2 := Finset.ne_of_mem_erase ha
    have hae := H2Proof.cast_injective_below n (by omega : a < n) hx he
    exact hae ▸ Finset.mem_of_mem_erase ha
  · intro hh
    exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨by omega, hh⟩, rfl⟩

lemma nat_cyclic_missing (A : Finset ℕ) (n w : ℕ) [NeZero n]
    (hA : ∀ a ∈ A, a ≤ n) (hw : w < n)
    (hwR : w ∉ OMA.S_arxiv_2608_04760.restrictedSumset A)
    (hnwR : n + w ∉ OMA.S_arxiv_2608_04760.restrictedSumset A) :
    ∀ x ∈ (A.erase n).image (fun a : ℕ => (a : ZMod n)),
    ∀ y ∈ (A.erase n).image (fun a : ℕ => (a : ZMod n)),
      x + y = (w : ZMod n) → x = y := by
  intro x hx y hy hxy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  have haA := Finset.mem_of_mem_erase ha
  have hbA := Finset.mem_of_mem_erase hb
  have han := hA a haA
  have hbn := hA b hbA
  have hane := Finset.ne_of_mem_erase ha
  have hbne := Finset.ne_of_mem_erase hb
  by_cases hab : a = b
  · exact congrArg Nat.cast hab
  · have hs := OMA.R_arxiv_2608_04760_R1.add_mem_restrictedSumset haA hbA hab
    have hv : (a + b) % n = w := by
      have hh := congrArg ZMod.val hxy
      simpa only [← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt hw] using hh
    rcases small_mod n (a + b) w (by omega) hw hv with he | he
    · exact False.elim (hwR (he ▸ hs))
    · exact False.elim (hnwR (by simpa only [he, Nat.add_comm w n] using hs))

lemma gap_bound (A : Finset ℕ) (n : ℕ) (hnpos : 0 < n)
    (hn : n ∈ A) (hA : ∀ a ∈ A, a ≤ n)
    (hd : A.card = n / 2 + 2) :
    ((Finset.range (n + 1) \ A).filter (fun b =>
      b ∉ OMA.S_arxiv_2608_04760.restrictedSumset A ∧
      n + b ∉ OMA.S_arxiv_2608_04760.restrictedSumset A)).card ≤ 2 := by
  classical
  have : NeZero n := ⟨by omega⟩
  let W := (Finset.range (n + 1) \ A).filter (fun b =>
      b ∉ OMA.S_arxiv_2608_04760.restrictedSumset A ∧
      n + b ∉ OMA.S_arxiv_2608_04760.restrictedSumset A)
  let B := (A.erase n).image (fun a : ℕ => (a : ZMod n))
  have hW (w : ℕ) (hw : w ∈ W) : w < n := by
    obtain ⟨hh, _⟩ := Finset.mem_filter.mp hw
    obtain ⟨hi, ha⟩ := Finset.mem_sdiff.mp hh
    have hi' := Finset.mem_range.mp hi
    have hne : w ≠ n := fun he => ha (he ▸ hn)
    omega
  have hcB : B.card = n / 2 + 1 := by
    dsimp [B]
    rw [cyclic_image_card A n hn hA, hd]
    omega
  have hcW : (W.image (fun a : ℕ => (a : ZMod n))).card = W.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb he
    exact cast_injective_below n (hW a ha) (hW b hb) he
  have hh := cyclic_missing_bound n B (W.image (fun a : ℕ => (a : ZMod n))) hcB (by
    intro s hs
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨_, hw1, hw2⟩ := Finset.mem_filter.mp hw
    exact nat_cyclic_missing A n w hA (hW w hw) hw1 hw2)
  rwa [hcW] at hh


end H2Proof

namespace H4Boundary

open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R1 H4Basic H2Proof

lemma interval_reflection (C : Finset ℕ) (p t : ℕ) (hpt : 2 * p ≤ t)
    (hmiss : t ∉ restrictedSumset C)
    (hdense : (Finset.Icc p (t - p)).card ≤ 2 * (C ∩ Finset.Icc p (t - p)).card) :
    (∀ x, p ≤ x → x ≤ t - p →
      (x ∈ C ∨ t - x ∈ C) ∧ (x ∈ C ∧ t - x ∈ C ↔ 2 * x = t)) ∧
    2 * (C ∩ Finset.Icc p (t - p)).card = t - 2 * p + 1 + (t + 1) % 2 := by
  let I := Finset.Icc p (t - p)
  let E := C ∩ I
  let F := E.image (fun x => t - x)
  have hE (x : ℕ) (hx : x ∈ E) : x ∈ C ∧ p ≤ x ∧ x ≤ t - p := by
    obtain ⟨hxC, hxI⟩ := Finset.mem_inter.mp hx
    exact ⟨hxC, Finset.mem_Icc.mp hxI⟩
  have hF : F.card = E.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    have hi := hE x hx
    have hj := hE y hy
    change t - x = t - y at he
    omega
  have hsub : E ∪ F ⊆ I := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxE | hxF
    · exact (Finset.mem_inter.mp hxE).2
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxF
      have hyb := hE y hy
      exact Finset.mem_Icc.mpr (by omega)
  have hfixed : E ∩ F ⊆ (if t % 2 = 0 then {t / 2} else ∅) := by
    intro x hx
    obtain ⟨hxE, hxF⟩ := Finset.mem_inter.mp hx
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hxF
    have hxb := hE x hxE
    have hyb := hE y hy
    have heq : x = y := by
      by_contra hn
      have hh := add_mem_restrictedSumset hxb.1 hyb.1 hn
      have hsum : x + y = t := by omega
      exact hmiss (hsum ▸ hh)
    have ht : 2 * x = t := by omega
    have hpar : t % 2 = 0 := by omega
    rw [if_pos hpar, Finset.mem_singleton]
    omega
  have hcap : (E ∩ F).card ≤ (t + 1) % 2 := by
    have hh := Finset.card_le_card hfixed
    by_cases ht : t % 2 = 0
    · rw [if_pos ht, Finset.card_singleton] at hh
      omega
    · rw [if_neg ht, Finset.card_empty] at hh
      omega
  have huc := Finset.card_le_card hsub
  have hsum := Finset.card_union_add_card_inter E F
  rw [hF] at hsum
  have hIc : I.card = t - 2 * p + 1 := by
    dsimp [I]
    rw [Nat.card_Icc]
    omega
  change I.card ≤ 2 * E.card at hdense
  have heuc : (E ∪ F).card = I.card := by omega
  have hecount : 2 * E.card = t - 2 * p + 1 + (t + 1) % 2 := by omega
  have heU : E ∪ F = I := Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨?_, hecount⟩
  intro x hxp hxt
  have hxI : x ∈ I := Finset.mem_Icc.mpr ⟨hxp, hxt⟩
  have href : x ∈ F ↔ t - x ∈ C := by
    constructor
    · intro hx
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hx
      have hyb := hE y hy
      have he' : t - x = y := by omega
      exact he' ▸ hyb.1
    · intro hx
      refine Finset.mem_image.mpr ⟨t - x,
        Finset.mem_inter.mpr ⟨hx, Finset.mem_Icc.mpr (by omega)⟩, by omega⟩
  have hor : x ∈ C ∨ t - x ∈ C := by
    have hxU : x ∈ E ∪ F := heU.symm ▸ hxI
    rcases Finset.mem_union.mp hxU with hxE | hxF
    · exact Or.inl (hE x hxE).1
    · exact Or.inr (href.mp hxF)
  refine ⟨hor, ?_⟩
  constructor
  · rintro ⟨hx, hy⟩
    by_contra hn
    have hne : x ≠ t - x := by omega
    have hh := add_mem_restrictedSumset hx hy hne
    have he : x + (t - x) = t := by omega
    exact hmiss (he ▸ hh)
  · intro he
    have hx : t - x = x := by omega
    simpa only [hx, or_self, and_self] using hor

lemma interval_capacity (X : Finset ℕ) (a t : ℕ) (ha : 2*a ≤ t)
    (hm : t ∉ restrictedSumset X) :
    2*(X ∩ Finset.Icc a (t-a)).card ≤ t-2*a+1+(t+1)%2 := by
  by_cases hd : (Finset.Icc a (t-a)).card ≤ 2*(X ∩ Finset.Icc a (t-a)).card
  · exact (interval_reflection X a t ha hm hd).2.le
  · rw [Nat.card_Icc] at hd
    omega

lemma split_at_hole (X : Finset ℕ) (d w : ℕ) (hb : ∀ x ∈ X, x ≤ d)
    (hw : w ≤ d) (hwX : w ∉ X) :
    (X ∩ Finset.Icc 0 w).card + (X ∩ Finset.Icc w d).card = X.card := by
  have hu : (X ∩ Finset.Icc 0 w) ∪ (X ∩ Finset.Icc w d) = X := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_Icc]
    constructor
    · tauto
    · intro hx
      by_cases hxw : x ≤ w
      · exact Or.inl ⟨hx, Nat.zero_le _, hxw⟩
      · exact Or.inr ⟨hx, by omega, hb x hx⟩
  have hd : Disjoint (X ∩ Finset.Icc 0 w) (X ∩ Finset.Icc w d) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨hxX, hxI⟩ := Finset.mem_inter.mp hx
    obtain ⟨_, hyI⟩ := Finset.mem_inter.mp hy
    have hxw := (Finset.mem_Icc.mp hxI).2
    have hwx := (Finset.mem_Icc.mp hyI).1
    have he : x = w := by omega
    exact hwX (he ▸ hxX)
  rw [← Finset.card_union_of_disjoint hd, hu]

lemma boundary_saturation (X : Finset ℕ) (d w : ℕ)
    (hd : d+4=2*X.card ∨ d+3=2*X.card)
    (hb : ∀ x ∈ X, x ≤ d) (hw : w ≤ d) (hwX : w ∉ X)
    (hm : w ∉ restrictedSumset X) (hm' : d+w ∉ restrictedSumset X) :
    (d%2=0 → w%2=0) ∧
    (∀ x, x ≤ w → (x ∈ X ∨ w-x ∈ X) ∧
      (x ∈ X ∧ w-x ∈ X ↔ 2*x=w)) ∧
    (∀ x, w ≤ x → x ≤ d → (x ∈ X ∨ d+w-x ∈ X) ∧
      (x ∈ X ∧ d+w-x ∈ X ↔ 2*x=d+w)) ∧
    2*(X ∩ Finset.Icc 0 w).card=w+1+(w+1)%2 ∧
    2*(X ∩ Finset.Icc w d).card=d-w+1+(d+w+1)%2 := by
  have hL := interval_capacity X 0 w (by omega) hm
  have hU := interval_capacity X w (d+w) (by omega) hm'
  simp only [Nat.sub_zero, Nat.mul_zero, Nat.add_sub_cancel] at hL hU
  have hsum := split_at_hole X d w hb hw hwX
  have hpar : d%2=0 → w%2=0 := by omega
  have hl : (Finset.Icc 0 w).card ≤ 2*(X ∩ Finset.Icc 0 w).card := by
    rw [Nat.card_Icc]; omega
  have hu : (Finset.Icc w (d+w-w)).card ≤ 2*(X ∩ Finset.Icc w (d+w-w)).card := by
    simp only [Nat.add_sub_cancel]
    rw [Nat.card_Icc]; omega
  have hrl := interval_reflection X 0 w (by omega) hm hl
  have hru := interval_reflection X w (d+w) (by omega) hm' hu
  simp only [Nat.sub_zero, Nat.mul_zero, Nat.add_sub_cancel] at hrl hru
  refine ⟨hpar, fun x hx => hrl.1 x (by omega) hx, hru.1, hrl.2, ?_⟩
  omega

lemma boundary_fibers (X : Finset ℕ) (d : ℕ) (hdp : 0 < d)
    (h0 : 0 ∈ X) (hdX : d ∈ X) (hb : ∀ x ∈ X, x ≤ d)
    (hd : d+4=2*X.card ∨ d+3=2*X.card) :
    let R := restrictedSumset X
    let H := Finset.range (d+1) \ X
    let W := H.filter (fun w => w ∉ R ∧ d+w ∉ R)
    let D := H.filter (fun w => w ∈ R ∧ d+w ∈ R)
    R.card+W.card+2=d+X.card+D.card ∧ W.card ≤ 2 ∧
    (R.card+7=3*X.card →
      (d+3=2*X.card → W.card=2 ∧ D=∅) ∧
      (d+4=2*X.card → (W.card=1 ∧ D=∅) ∨ (W.card=2 ∧ D.card=1))) := by
  classical
  dsimp only
  have hc := H2Proof.gap_count X d hdp h0 hdX hb
  have hw := H2Proof.gap_bound X d hdp hdX hb (by omega)
  dsimp only at hc
  refine ⟨hc, hw, ?_⟩
  intro he
  constructor
  · intro hodd
    constructor
    · omega
    · apply Finset.card_eq_zero.mp; omega
  · intro heven
    by_cases hone : ((Finset.range (d+1) \ X).filter
        (fun w => w ∉ restrictedSumset X ∧ d+w ∉ restrictedSumset X)).card=1
    · left
      exact ⟨hone, Finset.card_eq_zero.mp (by omega)⟩
    · right
      constructor <;> omega

lemma even_lower_neighbor (X : Finset ℕ) (d w : ℕ)
    (hd : d+4=2*X.card) (hb : ∀ x ∈ X, x ≤ d)
    (hw : 0 < w) (hwd : w ≤ d) (hwX : w ∉ X)
    (hm : w ∉ restrictedSumset X) (hm' : d+w ∉ restrictedSumset X) :
    w%2=0 ∧ w-1 ∈ restrictedSumset X := by
  have hs := boundary_saturation X d w (Or.inl hd) hb hwd hwX hm hm'
  have hp := hs.1 (by omega)
  refine ⟨hp, ?_⟩
  by_contra hn
  have hc := interval_capacity X 0 (w-1) (by omega) hn
  have he : X ∩ Finset.Icc 0 (w-1) = X ∩ Finset.Icc 0 w := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_Icc]
    constructor
    · rintro ⟨hx, hzero, hxw⟩
      exact ⟨hx, hzero, by omega⟩
    · rintro ⟨hx, _, hxw⟩
      have : x ≠ w := fun h => hwX (h ▸ hx)
      exact ⟨hx, by omega, by omega⟩
  simp only [Nat.sub_zero, Nat.mul_zero] at hc
  rw [he] at hc
  have := hs.2.2.2.1
  omega

lemma even_upper_block (X : Finset ℕ) (d w : ℕ)
    (hd : d+4=2*X.card) (hb : ∀ x ∈ X, x ≤ d)
    (hwd : w < d) (hwX : w ∉ X)
    (hm : w ∉ restrictedSumset X) (hm' : d+w ∉ restrictedSumset X)
    (hneigh : w-1 ∉ X) :
    d+w-1 ∉ restrictedSumset X ↔ Finset.Icc ((d+w)/2) d ⊆ X := by
  have hs := boundary_saturation X d w (Or.inl hd) hb (by omega) hwX hm hm'
  have hp := hs.1 (by omega)
  have hmid : (d+w)/2 ∈ X := by
    have h := hs.2.2.1 ((d+w)/2) (by omega) (by omega)
    exact (h.2.mpr (by omega)).1
  constructor
  · intro hmiss z hz
    obtain ⟨hzlo, hzhi⟩ := Finset.mem_Icc.mp hz
    by_contra hzX
    let S := (Finset.Icc ((d+w)/2) z) \ X
    have hSn : S.Nonempty := ⟨z, Finset.mem_sdiff.mpr
      ⟨Finset.mem_Icc.mpr ⟨hzlo, le_rfl⟩, hzX⟩⟩
    let t := S.min' hSn
    have htS := S.min'_mem hSn
    obtain ⟨htI, htX⟩ := Finset.mem_sdiff.mp htS
    obtain ⟨htlo, hthi⟩ := Finset.mem_Icc.mp htI
    have htne : t ≠ (d+w)/2 := fun he => htX (by change t ∈ X; rw [he]; exact hmid)
    have hprev : t-1 ∈ X := by
      by_contra hprev
      have hh : t-1 ∈ S := Finset.mem_sdiff.mpr
        ⟨Finset.mem_Icc.mpr (by omega), hprev⟩
      have := S.min'_le (t-1) hh
      change t ≤ t-1 at this
      omega
    have hpartner : d+w-t ∈ X := (hs.2.2.1 t (by omega) (by omega)).1.resolve_left htX
    have hsum := add_mem_restrictedSumset hprev hpartner (by omega : t-1 ≠ d+w-t)
    apply hmiss
    convert hsum using 1 <;> omega
  · intro hfull hrepr
    obtain ⟨a, ha, b, hbX, hab, he⟩ := mem_restricted.mp hrepr
    have had := hb a ha
    have hbd := hb b hbX
    have low (x : ℕ) (hx : x ∈ X) (hxl : w-1 ≤ x) : (d+w)/2 ≤ x := by
      by_contra hn
      have hxw : w ≤ x := by
        have : x ≠ w-1 := fun he => hneigh (he ▸ hx)
        omega
      have hy := hfull (show d+w-x ∈ Finset.Icc ((d+w)/2) d from
        Finset.mem_Icc.mpr (by omega))
      have hfix := (hs.2.2.1 x hxw (hb x hx)).2.mp ⟨hx, hy⟩
      omega
    have hla := low a ha (by omega)
    have hlb := low b hbX (by omega)
    omega

lemma strict_even_boundary (X : Finset ℕ) (d : ℕ)
    (hn : 4 ≤ X.card) (hd : d+4=2*X.card)
    (h0 : 0 ∈ X) (h1 : 1 ∈ X) (h2 : 2 ∈ X) (hdX : d ∈ X)
    (hgap : d-1 ∉ X) (hb : ∀ x ∈ X, x ≤ d) :
    3*X.card-6 ≤ (restrictedSumset X).card := by
  classical
  let R := restrictedSumset X
  let H := Finset.range (d+1) \ X
  let W := H.filter (fun w => w ∉ R ∧ d+w ∉ R)
  let D := H.filter (fun w => w ∈ R ∧ d+w ∈ R)
  have hc := H2Proof.gap_count X d (by omega) h0 hdX hb
  change R.card+W.card+2=d+X.card+D.card at hc
  have hmap : ∀ w ∈ W, w-1 ∈ D := by
    intro w hw
    obtain ⟨hwH, hm, hm'⟩ := Finset.mem_filter.mp hw
    obtain ⟨hwI, hwX⟩ := Finset.mem_sdiff.mp hwH
    have hi := Finset.mem_range.mp hwI
    have hw0 : w ≠ 0 := fun he => hwX (he ▸ h0)
    have hwd : w ≠ d := fun he => hwX (he ▸ hdX)
    have hw2 : w ≠ 2 := fun he => hwX (he ▸ h2)
    have hs := boundary_saturation X d w (Or.inl hd) hb (by omega) hwX hm hm'
    have hp := hs.1 (by omega)
    have hw4 : 4 ≤ w := by omega
    have hpred : w-1 ∉ X := by
      intro hh
      have hf := (hs.2.1 1 (by omega)).2.mp ⟨h1, hh⟩
      omega
    have hlo := (even_lower_neighbor X d w hd hb (by omega) (by omega) hwX hm hm').2
    have hhi : d+w-1 ∈ R := by
      by_contra hnot
      have hfull := (even_upper_block X d w hd hb (by omega) hwX hm hm' hpred).mp hnot
      exact hgap (hfull (Finset.mem_Icc.mpr (by omega)))
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨Finset.mem_range.mpr (by omega), hpred⟩, hlo, by simpa [Nat.add_sub_assoc (by omega : 1 ≤ w)] using hhi⟩
  have hle : W.card ≤ D.card := Finset.card_le_card_of_injOn (fun w => w-1) hmap (by
    intro u hu v hv he
    have hp (w : ℕ) (hw : w ∈ W) : 0 < w := by
      have hh := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).2
      by_contra hn
      have : w=0 := by omega
      exact hh (this ▸ h0)
    have := hp u hu
    have := hp v hv
    change u-1=v-1 at he
    omega)
  change 3*X.card-6 ≤ R.card
  omega

theorem rotation_local
    (M v c : Int) (hM : 2 <= M) (hv : 1 <= v) (hvM : v < M)
    (hvc : v < c) (hc : c <= M)
    (h2 : v + M + 1 <= 2*c) (h3 : 3*c <= v + 2*M + 1)
    (sparse :
      ((if v+c <= M then 1 else 0) : Int) +
      (if 2*M+1 <= v+2*c then 1 else 0) +
      (if And (2*M+1 <= v+3*c) (v+3*c <= 3*M+1) then 1 else 0) +
      (if Or (v+4*c <= 3*M+1) (4*M+2 <= v+4*c) then 1 else 0) +
      (if Or (v+5*c <= 3*M+1) (And (4*M+2 <= v+5*c) (v+5*c <= 5*M+2)) then 1 else 0)
      <= 1) :
    And (And (2*M+1 <= v+3*c) (v+3*c <= 3*M+1))
    (Or (And (4*M+2 <= v+6*c) (v+6*c <= 5*M+2)) (6*M+3 <= v+6*c)) := by
  omega

lemma rotation_windows (M t : ℤ) (hM : 0 ≤ M) (ht : 0 ≤ t)
    (hu : t < 4*(2*M+1)) :
    t%(2*M+1) ≤ M ↔ t ≤ M ∨
      (2*M+1 ≤ t ∧ t ≤ 3*M+1) ∨
      (4*M+2 ≤ t ∧ t ≤ 5*M+2) ∨
      (6*M+3 ≤ t ∧ t ≤ 7*M+3) := by
  have hmod (q : ℤ) (hlo : q*(2*M+1) ≤ t) (hhi : t < (q+1)*(2*M+1)) :
      t%(2*M+1)=t-q*(2*M+1) := by
    have he : (t-q*(2*M+1))%(2*M+1)=t%(2*M+1) := by
      simp [Int.sub_emod, Int.mul_emod]
    rw [Int.emod_eq_of_lt (by nlinarith) (by nlinarith)] at he
    exact he.symm
  by_cases h1 : t < 2*M+1
  · rw [hmod 0 (by omega) (by omega)]
    omega
  by_cases h2 : t < 4*M+2
  · rw [hmod 1 (by omega) (by omega)]
    omega
  by_cases h3 : t < 6*M+3
  · rw [hmod 2 (by omega) (by omega)]
    omega
  · rw [hmod 3 (by omega) (by omega)]
    omega

lemma rotation_predicates (M v c : ℤ) (hM : 2 ≤ M)
    (hv : 1 ≤ v) (hvM : v < M) (hvc : v < c) (hc : c ≤ M)
    (h2 : v+M+1 ≤ 2*c) (h3 : 3*c ≤ v+2*M+1) :
    ((v+c)%(2*M+1) ≤ M ↔ v+c ≤ M) ∧
    ((v+2*c)%(2*M+1) ≤ M ↔ 2*M+1 ≤ v+2*c) ∧
    ((v+3*c)%(2*M+1) ≤ M ↔ 2*M+1 ≤ v+3*c ∧ v+3*c ≤ 3*M+1) ∧
    ((v+4*c)%(2*M+1) ≤ M ↔ v+4*c ≤ 3*M+1 ∨ 4*M+2 ≤ v+4*c) ∧
    ((v+5*c)%(2*M+1) ≤ M ↔ v+5*c ≤ 3*M+1 ∨
      (4*M+2 ≤ v+5*c ∧ v+5*c ≤ 5*M+2)) ∧
    ((v+6*c)%(2*M+1) ≤ M ↔
      (4*M+2 ≤ v+6*c ∧ v+6*c ≤ 5*M+2) ∨ 6*M+3 ≤ v+6*c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [rotation_windows M _ (by omega) (by omega) (by omega)]
    omega

lemma rotation_constraints (M v c : ℤ) (hM : 2 ≤ M)
    (hv : 1 ≤ v) (hvM : v < M) (hc0 : 1 ≤ c) (hc : c ≤ M)
    (hneg1 : ¬ (v-c)%(2*M+1) ≤ M)
    (hneg2 : (v-2*c)%(2*M+1) ≤ M)
    (hneg3 : (v-3*c)%(2*M+1) ≤ M) :
    v<c ∧ v+M+1 ≤ 2*c ∧ 3*c ≤ v+2*M+1 := by
  have hvc : v<c := by
    by_contra hn
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at hneg1
    omega
  have hshift2 : (v-2*c+(2*M+1))%(2*M+1)=(v-2*c)%(2*M+1) := by
    simp [Int.add_emod]
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at hshift2
  have h2 : v+M+1 ≤ 2*c := by omega
  refine ⟨hvc, h2, ?_⟩
  by_contra hn
  have hshift3 : (v-3*c+2*(2*M+1))%(2*M+1)=(v-3*c)%(2*M+1) := by
    simp [Int.add_emod, Int.mul_emod]
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at hshift3
  omega

lemma rotation_semantic (B : Set ℤ) (M v c : ℤ) (hM : 3 ≤ M)
    (hv : 1 ≤ v) (hvM : v < M) (hc0 : 1 ≤ c) (hc : c ≤ M)
    (hcoord : ∀ z, z ∈ B ↔ (v+z*c)%(2*M+1) ≤ M)
    (hneg1 : -1 ∉ B) (hneg2 : -2 ∈ B) (hneg3 : -3 ∈ B)
    (hsparse : ∀ i ∈ B, ∀ j ∈ B, 1 ≤ i → i ≤ 5 → 1 ≤ j → j ≤ 5 → i=j) :
    ∀ z, 1 ≤ z → z ≤ 6 → (z ∈ B ↔ z=3 ∨ z=6) := by
  have hn1 : ¬ (v-c)%(2*M+1) ≤ M := by simpa [hcoord, sub_eq_add_neg] using hneg1
  have hn2 : (v-2*c)%(2*M+1) ≤ M := by simpa [hcoord, sub_eq_add_neg] using hneg2
  have hn3 : (v-3*c)%(2*M+1) ≤ M := by simpa [hcoord, sub_eq_add_neg] using hneg3
  obtain ⟨hvc, h2, h3⟩ := rotation_constraints M v c (by omega) hv hvM hc0 hc hn1 hn2 hn3
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := rotation_predicates M v c (by omega) hv hvM hvc hc h2 h3
  have hi (i : ℤ) (hi : 1 ≤ i ∧ i ≤ 5) (hbi : (v+i*c)%(2*M+1) ≤ M)
      (j : ℤ) (hj : 1 ≤ j ∧ j ≤ 5) (hbj : (v+j*c)%(2*M+1) ≤ M) : i=j :=
    hsparse i ((hcoord i).mpr hbi) j ((hcoord j).mpr hbj) hi.1 hi.2 hj.1 hj.2
  have sp : ((if v+c ≤ M then 1 else 0) : ℤ) +
      (if 2*M+1 ≤ v+2*c then 1 else 0) +
      (if 2*M+1 ≤ v+3*c ∧ v+3*c ≤ 3*M+1 then 1 else 0) +
      (if v+4*c ≤ 3*M+1 ∨ 4*M+2 ≤ v+4*c then 1 else 0) +
      (if v+5*c ≤ 3*M+1 ∨ (4*M+2 ≤ v+5*c ∧ v+5*c ≤ 5*M+2) then 1 else 0) ≤ 1 := by
    have h12 := hi 1 (by omega) (j := 2) (hj := by omega)
    have h13 := hi 1 (by omega) (j := 3) (hj := by omega)
    have h14 := hi 1 (by omega) (j := 4) (hj := by omega)
    have h15 := hi 1 (by omega) (j := 5) (hj := by omega)
    have h23 := hi 2 (by omega) (j := 3) (hj := by omega)
    have h24 := hi 2 (by omega) (j := 4) (hj := by omega)
    have h25 := hi 2 (by omega) (j := 5) (hj := by omega)
    have h34 := hi 3 (by omega) (j := 4) (hj := by omega)
    have h35 := hi 3 (by omega) (j := 5) (hj := by omega)
    have h45 := hi 4 (by omega) (j := 5) (hj := by omega)
    simp only [one_mul, e1, e2, e3, e4, e5] at h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
    split_ifs <;> omega
  obtain ⟨hr3, hr6⟩ := rotation_local M v c (by omega) hv hvM hvc hc h2 h3 sp
  have hb3 : (3:ℤ) ∈ B := (hcoord 3).mpr (e3.mpr hr3)
  have hb6 : (6:ℤ) ∈ B := (hcoord 6).mpr (e6.mpr hr6)
  intro z hz1 hz6
  constructor
  · intro hz
    by_cases he : z=6
    · exact Or.inr he
    · exact Or.inl (hsparse z hz 3 hb3 hz1 (by omega) (by omega) (by omega))
  · rintro (rfl | rfl) <;> assumption

lemma rotation_reverse (M t : ℤ) (hM : 0 ≤ M) :
    (M-t)%(2*M+1) ≤ M ↔ t%(2*M+1) ≤ M := by
  let r := t%(2*M+1)
  have hr0 : 0 ≤ r := Int.emod_nonneg t (by omega)
  have hrd : r < 2*M+1 := Int.emod_lt_of_pos t (by omega)
  have he : (M-t)%(2*M+1)=(M-r)%(2*M+1) := by
    simp [r, Int.sub_emod]
  rw [he]
  change (M-r)%(2*M+1) ≤ M ↔ r ≤ M
  by_cases hr : r ≤ M
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  · have hs : (M-r+(2*M+1))%(2*M+1)=(M-r)%(2*M+1) := by simp
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at hs
    omega

lemma rotation_orient (B : Set ℤ) (M v c : ℤ) (hM : 3 ≤ M)
    (hv : 1 ≤ v) (hvM : v < M) (hc0 : 1 ≤ c) (hc : c < 2*M+1)
    (hcoord : ∀ z, z ∈ B ↔ (v+z*c)%(2*M+1) ≤ M)
    (hneg1 : -1 ∉ B) (hneg2 : -2 ∈ B) (hneg3 : -3 ∈ B)
    (hsparse : ∀ i ∈ B, ∀ j ∈ B, 1 ≤ i → i ≤ 5 → 1 ≤ j → j ≤ 5 → i=j) :
    ∀ z, 1 ≤ z → z ≤ 6 → (z ∈ B ↔ z=3 ∨ z=6) := by
  by_cases hsmall : c ≤ M
  · exact rotation_semantic B M v c hM hv hvM hc0 hsmall hcoord hneg1 hneg2 hneg3 hsparse
  · apply rotation_semantic B M (M-v) (2*M+1-c) hM (by omega) (by omega)
      (by omega) (by omega) ?_ hneg1 hneg2 hneg3 hsparse
    intro z
    have he : (M-v+z*(2*M+1-c))%(2*M+1)=(M-(v+z*c))%(2*M+1) := by
      have heq : M-v+z*(2*M+1-c) = M-(v+z*c)+z*(2*M+1) := by ring
      rw [heq]
      simp [Int.add_emod]
    rw [he, rotation_reverse M _ (by omega)]
    exact hcoord z

lemma cyclic_progression_coordinates (M : ℕ) (B : Finset (ZMod (2*M+1)))
    (e : ZMod (2*M+1)) (s : (ZMod (2*M+1))ˣ) (v : ℕ)
    (hv : v ≤ M) (hzero : e+(v : ZMod (2*M+1))*(s : ZMod (2*M+1))=0)
    (hprog : ∀ x, x ∈ B ↔ ∃ i : ℕ, i ≤ M ∧ e+(i : ZMod (2*M+1))*(s : ZMod (2*M+1))=x) :
    ∀ z : ℤ, (z : ZMod (2*M+1)) ∈ B ↔
      ((v : ℤ)+z*((↑s⁻¹ : ZMod (2*M+1)).val : ℤ))%(2*(M : ℤ)+1) ≤ M := by
  have : NeZero (2*M+1) := ⟨by omega⟩
  intro z
  let c := (↑s⁻¹ : ZMod (2*M+1))
  let x := (v : ZMod (2*M+1))+(z : ZMod (2*M+1))*c
  have hcoord : (z : ZMod (2*M+1)) ∈ B ↔ x.val ≤ M := by
    rw [hprog]
    constructor
    · rintro ⟨i, hi, he⟩
      have hx : x=(i : ZMod (2*M+1)) := by
        dsimp [x, c]
        have hz := congrArg (fun y : ZMod (2*M+1) => y*(↑s⁻¹ : ZMod (2*M+1))) hzero
        have hh := congrArg (fun y : ZMod (2*M+1) => y*(↑s⁻¹ : ZMod (2*M+1))) he
        have hmul : (↑s : ZMod (2*M+1))*(↑s⁻¹ : ZMod (2*M+1))=1 := by simp
        simp only [add_mul, mul_assoc, hmul, mul_one, zero_mul] at hz hh
        linear_combination hz - hh
      rw [hx, ZMod.val_natCast_of_lt (by omega)]
      exact hi
    · intro hx
      refine ⟨x.val, hx, ?_⟩
      rw [ZMod.natCast_zmod_val]
      dsimp [x, c]
      have hm : (↑s⁻¹ : ZMod (2*M+1))*(↑s : ZMod (2*M+1))=1 := by simp
      calc
        e+((v : ZMod (2*M+1))+(z : ZMod (2*M+1))*(↑s⁻¹ : ZMod (2*M+1)))*(↑s : ZMod (2*M+1)) =
            (e+(v : ZMod (2*M+1))*(↑s : ZMod (2*M+1)))+(z : ZMod (2*M+1))*((↑s⁻¹ : ZMod (2*M+1))*(↑s : ZMod (2*M+1))) := by ring
        _ = (z : ZMod (2*M+1)) := by rw [hzero, hm]; ring
  have hcast : ((((v : ℤ)+z*(c.val : ℤ)) : ℤ) : ZMod (2*M+1))=x := by
    dsimp [x]
    push_cast
    rw [ZMod.natCast_zmod_val]
  have hval := congrArg (fun u : ZMod (2*M+1) => (u.val : ℤ)) hcast
  rw [ZMod.val_intCast] at hval
  rw [hcoord]
  change x.val ≤ M ↔ ((v : ℤ)+z*(c.val : ℤ))%(2*(M : ℤ)+1) ≤ M
  push_cast at hval
  omega

lemma cyclic_half_obstruction (M : ℕ) (hM : 3 ≤ M)
    (B : Finset (ZMod (2*M+1))) (e : ZMod (2*M+1)) (s : (ZMod (2*M+1))ˣ)
    (hprog : ∀ x, x ∈ B ↔ ∃ i : ℕ, i ≤ M ∧ e+(i : ZMod (2*M+1))*(s : ZMod (2*M+1))=x)
    (h0 : 0 ∈ B) (he : e ≠ 0) (hlast : e+(M : ZMod (2*M+1))*(s : ZMod (2*M+1)) ≠ 0)
    (h1 : -1 ∉ B) (h2 : -2 ∈ B) (h3 : -3 ∈ B)
    (hsparse : ∀ i j : ℕ, 1 ≤ i → i ≤ 5 → 1 ≤ j → j ≤ 5 →
      (i : ZMod (2*M+1)) ∈ B → (j : ZMod (2*M+1)) ∈ B → i=j) :
    ∀ z : ℕ, 1 ≤ z → z ≤ 6 → ((z : ZMod (2*M+1)) ∈ B ↔ z=3 ∨ z=6) := by
  have : NeZero (2*M+1) := ⟨by omega⟩
  have : Fact (1 < 2*M+1) := ⟨by omega⟩
  obtain ⟨v, hv, hz⟩ := (hprog 0).mp h0
  have hv0 : 1 ≤ v := by
    by_contra hn
    have : v=0 := by omega
    exact he (by simpa [this] using hz)
  have hvM : v < M := by
    by_contra hn
    have : v=M := by omega
    exact hlast (by simpa [this] using hz)
  let c := (↑s⁻¹ : ZMod (2*M+1)).val
  have hc0 : 1 ≤ c := by
    have hne : (↑s⁻¹ : ZMod (2*M+1)) ≠ 0 := Units.ne_zero _
    have hval : c ≠ 0 := by
      intro h
      apply hne
      apply ZMod.val_injective (2*M+1)
      simpa only [ZMod.val_zero] using h
    omega
  have hcd : c < 2*M+1 := ZMod.val_lt _
  have hcoord := cyclic_progression_coordinates M B e s v hv hz hprog
  have hh := rotation_orient {z : ℤ | (z : ZMod (2*M+1)) ∈ B}
    (M : ℤ) (v : ℤ) (c : ℤ) (by omega) (by omega) (by omega) (by omega) (by omega)
    hcoord (by simpa using h1) (by simpa using h2) (by simpa using h3) (by
      intro i hi j hj hi0 hi5 hj0 hj5
      have h := hsparse i.toNat j.toNat (by omega) (by omega) (by omega) (by omega)
        (by
          have he : (i.toNat : ZMod (2*M+1))=(i : ZMod (2*M+1)) := by
            rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ i)]
          exact he.symm ▸ hi)
        (by
          have he : (j.toNat : ZMod (2*M+1))=(j : ZMod (2*M+1)) := by
            rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ j)]
          exact he.symm ▸ hj)
      omega)
  intro z hz1 hz6
  have h := hh (z : ℤ) (by omega) (by omega)
  simp only [Set.mem_setOf_eq, Int.cast_natCast] at h
  constructor
  · intro hz
    have := h.mp hz
    omega
  · intro hz
    exact h.mpr (by omega)

lemma reflected_member (X : Finset ℕ) (d x : ℕ) (hb : ∀ z ∈ X, z ≤ d) (hx : x ≤ d) :
    d-x ∈ X.image (fun z => d-z) ↔ x ∈ X := by
  constructor
  · intro h
    obtain ⟨z, hz, he⟩ := Finset.mem_image.mp h
    have := hb z hz
    have : z=x := by omega
    exact this ▸ hz
  · intro h
    exact Finset.mem_image.mpr ⟨x, h, rfl⟩

lemma reflected_sum_member (X : Finset ℕ) (d s : ℕ)
    (hb : ∀ z ∈ X, z ≤ d) (hs : s ≤ 2*d) :
    2*d-s ∈ restrictedSumset (X.image (fun z => d-z)) ↔ s ∈ restrictedSumset X := by
  rw [restricted_reflect X d hb]
  exact reflected_member (restrictedSumset X) (2*d) s (by
    intro z hz
    have h := H2Proof.sumset_subset X d hb hz
    have := (Finset.mem_Icc.mp h).2
    omega) hs

lemma even_upper_neighbor (X : Finset ℕ) (d w : ℕ)
    (hd : d+4=2*X.card) (hb : ∀ x ∈ X, x ≤ d)
    (hw : 0 < w) (hwd : w < d) (hwX : w ∉ X)
    (hm : w ∉ restrictedSumset X) (hm' : d+w ∉ restrictedSumset X) :
    d+w+1 ∈ restrictedSumset X ∧
    (w+1 ∉ X → (w+1 ∉ restrictedSumset X ↔ Finset.Icc 0 (w/2) ⊆ X)) := by
  let Y := X.image (fun x => d-x)
  have hYc : Y.card=X.card := reflect_card X d hb
  have hYb : ∀ z ∈ Y, z ≤ d := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    omega
  have hvX : d-w ∉ Y := fun hh => hwX ((reflected_member X d w hb (by omega)).mp hh)
  have hvm : d-w ∉ restrictedSumset Y := by
    have he : 2*d-(d+w)=d-w := by omega
    rw [← he, reflected_sum_member X d (d+w) hb (by omega)]
    exact hm'
  have hvm' : d+(d-w) ∉ restrictedSumset Y := by
    have he : 2*d-w=d+(d-w) := by omega
    rw [← he, reflected_sum_member X d w hb (by omega)]
    exact hm
  have hlow := even_lower_neighbor Y d (d-w) (by omega) hYb (by omega) (by omega) hvX hvm hvm'
  have hp : w%2=0 := by omega
  constructor
  · have he : 2*d-(d+w+1)=d-w-1 := by omega
    apply (reflected_sum_member X d (d+w+1) hb (by omega)).mp
    rw [he]
    exact hlow.2
  · intro hnext
    have hYnext : d-w-1 ∉ Y := by
      have he : d-(w+1)=d-w-1 := by omega
      rw [← he, reflected_member X d (w+1) hb (by omega)]
      exact hnext
    have hh := even_upper_block Y d (d-w) (by omega) hYb (by omega) hvX hvm hvm' hYnext
    have he : 2*d-(w+1)=d+(d-w)-1 := by omega
    rw [← he, reflected_sum_member X d (w+1) hb (by omega)] at hh
    rw [hh]
    constructor
    · intro hfull x hx
      have hxw := (Finset.mem_Icc.mp hx).2
      apply (reflected_member X d x hb (by omega)).mp
      exact hfull (Finset.mem_Icc.mpr (by omega))
    · intro hfull y hy
      obtain ⟨hyl, hyd⟩ := Finset.mem_Icc.mp hy
      have hx : d-y ∈ X := hfull (Finset.mem_Icc.mpr (by omega))
      exact Finset.mem_image.mpr ⟨d-y, hx, by omega⟩

lemma even_neighbor_fibers (X : Finset ℕ) (d w : ℕ)
    (hd : d+4=2*X.card) (hb : ∀ x ∈ X, x ≤ d)
    (hw : 0 < w) (hwd : w < d) (hwX : w ∉ X)
    (hm : w ∉ restrictedSumset X) (hm' : d+w ∉ restrictedSumset X) :
    let D := (Finset.range (d+1) \ X).filter
      (fun z => z ∈ restrictedSumset X ∧ d+z ∈ restrictedSumset X)
    w%2=0 ∧ w-1 ∈ restrictedSumset X ∧ d+w+1 ∈ restrictedSumset X ∧
    (w-1 ∉ X → (w-1 ∉ D ↔ Finset.Icc ((d+w)/2) d ⊆ X)) ∧
    (w+1 ∉ X → (w+1 ∉ D ↔ Finset.Icc 0 (w/2) ⊆ X)) := by
  classical
  have hlo := even_lower_neighbor X d w hd hb hw (by omega) hwX hm hm'
  have hhi := even_upper_neighbor X d w hd hb hw hwd hwX hm hm'
  refine ⟨hlo.1, hlo.2, hhi.1, ?_, ?_⟩
  · intro hn
    have hh := even_upper_block X d w hd hb hwd hwX hm hm' hn
    have he : d+(w-1)=d+w-1 := by omega
    simpa only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range,
      show w-1 < d+1 by omega, hn, hlo.2, not_false_eq_true, true_and, he] using hh
  · intro hn
    have hh := hhi.2 hn
    have hu : d+(w+1) ∈ restrictedSumset X := by simpa [Nat.add_assoc] using hhi.1
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range,
      show w+1 < d+1 by omega, hn, hu, not_false_eq_true, true_and, and_true]
    exact hh

lemma prefix_split (C : Finset ℕ) (b d : ℕ) (hbd : b ≤ d) :
    (C ∩ Finset.Icc 0 b).card + (C ∩ Finset.Icc (b + 1) d).card =
      (C ∩ Finset.Icc 0 d).card := by
  have he : C ∩ Finset.Icc 0 d = (C ∩ Finset.Icc 0 b) ∪ (C ∩ Finset.Icc (b + 1) d) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_Icc]
    constructor
    · rintro ⟨hxC, hx0, hxd⟩
      by_cases hxb : x ≤ b
      · exact Or.inl ⟨hxC, hx0, hxb⟩
      · exact Or.inr ⟨hxC, by omega, hxd⟩
    · rintro (⟨hxC, hx0, hxb⟩ | ⟨hxC, hxb, hxd⟩)
      · exact ⟨hxC, hx0, by omega⟩
      · exact ⟨hxC, by omega, hxd⟩
  have hd : Disjoint (C ∩ Finset.Icc 0 b) (C ∩ Finset.Icc (b + 1) d) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have hxI := Finset.mem_Icc.mp (Finset.mem_inter.mp hx).2
    have hyI := Finset.mem_Icc.mp (Finset.mem_inter.mp hy).2
    omega
  rw [he, Finset.card_union_of_disjoint hd]

lemma interval_restricted_mem (C : Finset ℕ) (p r z : ℕ)
    (hC : ∀ x, p ≤ x → x ≤ r → x ∈ C)
    (hzlo : 2 * p + 1 ≤ z) (hzhi : z ≤ 2 * r - 1) : z ∈ restrictedSumset C := by
  by_cases hz : z ≤ p + r
  · have hp := hC p (by omega) (by omega)
    have hzp := hC (z - p) (by omega) (by omega)
    have hh := add_mem_restrictedSumset hp hzp (by omega)
    have he : p + (z - p) = z := by omega
    exact he ▸ hh
  · have hzC := hC (z - r) (by omega) (by omega)
    have hr := hC r (by omega) (by omega)
    have hh := add_mem_restrictedSumset hzC hr (by omega)
    have he : z - r + r = z := by omega
    exact he ▸ hh

set_option maxHeartbeats 1600000 in
lemma terminal_single_fiber (X : Finset ℕ) (m : ℕ) (hm : 7 ≤ m)
    (hcard : X.card=m+2) (hbound : ∀ z ∈ X, z ≤ 2*m)
    (hfinal : 2*m-1 ∈ X ∧ 2*m ∈ X)
    (hmissing : 2*m-2 ∉ restrictedSumset X)
    (hupper : 4*m-2 ∉ restrictedSumset X)
    (hgap : ∀ z, 2*m-7 ≤ z → z ≤ 2*m-2 → z ∉ X)
    (hD : ∀ z, z < 2*m → z ∉ X → z ∈ restrictedSumset X →
      2*m+z ∈ restrictedSumset X → False) :
    X=Finset.Icc 0 (m-1) ∪ {2*m-1,2*m} := by
  have hwX := hgap (2*m-2) (by omega) (by omega)
  have hs := boundary_saturation X (2*m) (2*m-2) (Or.inl (by omega)) hbound (by omega)
    hwX hmissing (by
      have he : 2*m+(2*m-2)=4*m-2 := by omega
      rw [he]
      exact hupper)
  have hmid : m-1 ∈ X := ((hs.2.1 (m-1) (by omega)).2.mpr (by omega)).1
  have hsmall (z : ℕ) (hz : z ≤ 5) : z ∈ X := by
    have hpart := (hs.2.1 z (by omega)).1
    exact hpart.resolve_right (hgap (2*m-2-z) (by omega) (by omega))
  have hex : ∃ z, z ≤ m ∧ z ∉ X := by
    by_contra hn
    push_neg at hn
    have h1 := hn (m-2) (by omega)
    have h2 := hn m (by omega)
    have hh := add_mem_restrictedSumset h1 h2 (by omega : m-2 ≠ m)
    exact hmissing (by convert hh using 1 <;> omega)
  obtain ⟨z, hz, hzX⟩ := hex
  let S := Finset.Icc 0 m \ X
  have hSn : S.Nonempty := ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr (by omega), hzX⟩⟩
  let a := S.min' hSn-1
  have hmin := S.min'_mem hSn
  obtain ⟨hminI, hminX⟩ := Finset.mem_sdiff.mp hmin
  have hminb := (Finset.mem_Icc.mp hminI).2
  have hmin6 : 6 ≤ S.min' hSn := by
    by_contra hn
    exact hminX (hsmall _ (by omega))
  have ha5 : 5 ≤ a := by dsimp [a]; omega
  have ham : a ≤ m-1 := by dsimp [a]; omega
  have ha1 : a+1 ∉ X := by
    have he : a+1=S.min' hSn := by dsimp [a]; omega
    rw [he]
    exact hminX
  have hfull (x : ℕ) (hx : x ≤ a) : x ∈ X := by
    by_contra hn
    have hxS : x ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr (by omega), hn⟩
    have hh := S.min'_le x hxS
    dsimp [a] at hx
    omega
  have hhalf_gap : ∀ x, a < x → x < m-1 → x ∉ X := by
    by_contra hn
    push_neg at hn
    obtain ⟨b, hab, hbm, hb⟩ := hn
    let T := (X ∩ Finset.Icc (a+1) (m-2))
    have hTn : T.Nonempty := ⟨b, Finset.mem_inter.mpr ⟨hb, Finset.mem_Icc.mpr (by omega)⟩⟩
    let beta := T.min' hTn
    have hbeta := T.min'_mem hTn
    obtain ⟨hbetaX, hbetaI⟩ := Finset.mem_inter.mp hbeta
    obtain ⟨hbetal, hbetau⟩ := Finset.mem_Icc.mp hbetaI
    change a+1 ≤ beta at hbetal
    change beta ≤ m-2 at hbetau
    change beta ∈ X at hbetaX
    have hbeta2 : a+2 ≤ beta := by
      have hne : beta ≠ a+1 := fun he => ha1 (he ▸ hbetaX)
      omega
    have hempty (x : ℕ) (hax : a < x) (hxb : x < beta) : x ∉ X := by
      intro hx
      have hxT : x ∈ T := Finset.mem_inter.mpr ⟨hx, Finset.mem_Icc.mpr (by omega)⟩
      have hh := T.min'_le x hxT
      change beta ≤ x at hh
      omega
    let z := 2*m-2-beta
    have hzb : m ≤ z ∧ z < 2*m-2 := by dsimp [z]; omega
    have hzX : z ∉ X := by
      intro hz
      have hf := (hs.2.1 beta (by omega)).2.mp ⟨hbetaX, hz⟩
      omega
    have htop : X ∩ Finset.Icc (z+1) (2*m-2)=Finset.Icc (z+1) (2*m-3-a) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_Icc]
      constructor
      · rintro ⟨hx, hxl, hxu⟩
        refine ⟨hxl, ?_⟩
        by_contra hn
        have hy := hfull (2*m-2-x) (by omega)
        have hf := (hs.2.1 x hxu).2.mp ⟨hx, hy⟩
        dsimp [z] at hxl
        omega
      · rintro ⟨hxl, hxu⟩
        refine ⟨?_, hxl, by omega⟩
        have hy := hempty (2*m-2-x) (by omega) (by dsimp [z] at hxl; omega)
        exact (hs.2.1 x (by omega)).1.resolve_right hy
    have hz1 : z+1 ∈ X := by
      have hh : z+1 ∈ X ∩ Finset.Icc (z+1) (2*m-2) := by
        rw [htop]
        exact Finset.mem_Icc.mpr (by dsimp [z]; omega)
      exact (Finset.mem_inter.mp hh).1
    have hzupper : 2*m+z ∈ restrictedSumset X := by
      have hh := add_mem_restrictedSumset hz1 hfinal.1 (by dsimp [z]; omega : z+1 ≠ 2*m-1)
      convert hh using 1 <;> omega
    have hzmiss : z ∉ restrictedSumset X := fun hz => hD z (by omega) hzX hz hzupper
    have hsplit := prefix_split X z (2*m-2) (by omega)
    rw [htop, Nat.card_Icc] at hsplit
    have hcount := hs.2.2.2.1
    have hcap := interval_capacity X 0 z (by omega) hzmiss
    simp only [Nat.sub_zero, Nat.mul_zero] at hcap
    have hbetabig : 2*a+2 ≤ beta := by dsimp [z] at hsplit hcap; omega
    have hbX : 2*a-1 ∉ X := hempty (2*a-1) (by omega) (by omega)
    have hbR : 2*a-1 ∈ restrictedSumset X := by
      have hh := add_mem_restrictedSumset (hfull a le_rfl) (hfull (a-1) (by omega)) (by omega : a ≠ a-1)
      convert hh using 1 <;> omega
    have hbmiss : 2*m+(2*a-1) ∉ restrictedSumset X := hD (2*a-1) (by omega) hbX hbR
    have hbefore : X ∩ Finset.Icc 0 (2*a-2)=Finset.Icc 0 a := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_Icc]
      constructor
      · rintro ⟨hx, hx0, hxu⟩
        refine ⟨hx0, ?_⟩
        by_contra hn
        exact hempty x (by omega) (by omega) hx
      · rintro ⟨hx0, hxa⟩
        exact ⟨hfull x hxa, hx0, by omega⟩
    have hall : X ∩ Finset.Icc 0 (2*m)=X := by
      apply Finset.inter_eq_left.mpr
      intro x hx
      exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, hbound x hx⟩
    have hbc := prefix_split X (2*a-2) (2*m) (by omega)
    rw [hbefore, hall, Nat.card_Icc, hcard] at hbc
    have he : 2*a-2+1=2*a-1 := by omega
    rw [he] at hbc
    have href := interval_reflection X (2*a-1) (2*m+(2*a-1)) (by omega) hbmiss (by
      simp only [Nat.add_sub_cancel]
      rw [Nat.card_Icc]
      omega)
    have hcontra := (href.1 (2*m-2) (by omega) (by omega)).1
    have hearg : 2*m+(2*a-1)-(2*m-2)=2*a+1 := by omega
    rw [hearg] at hcontra
    exact hcontra.elim hwX (hempty (2*a+1) (by omega) (by omega))
  have hcanonical : a=m-1 := by
    by_contra hn
    have ha2 : a ≠ m-2 := by
      intro he
      exact ha1 (by convert hmid using 1 <;> omega)
    have ham3 : a ≤ m-3 := by omega
    have hmiddle (x : ℕ) (hx1 : m-1 ≤ x) (hx2 : x ≤ 2*m-3-a) : x ∈ X := by
      by_cases he : x=m-1
      · exact he ▸ hmid
      have hy := hhalf_gap (2*m-2-x) (by omega) (by omega)
      exact (hs.2.1 x (by omega)).1.resolve_right hy
    let v := m-1-a
    have hv : 2 ≤ v := by dsimp [v]; omega
    have hmav : m=a+v+1 := by dsimp [v]; omega
    by_cases hsmall : v ≤ a
    · have hbX := hhalf_gap (a+v-1) (by omega) (by omega)
      have hbR : a+v-1 ∈ restrictedSumset X := by
        have hh := add_mem_restrictedSumset (hfull a le_rfl) (hfull (v-1) (by omega)) (by omega : a ≠ v-1)
        convert hh using 1 <;> omega
      have hbU : 2*m+(a+v-1) ∈ restrictedSumset X := by
        have hh := add_mem_restrictedSumset hmid hfinal.1 (by omega : m-1 ≠ 2*m-1)
        convert hh using 1 <;> omega
      exact hD (a+v-1) (by omega) hbX hbR hbU
    by_cases hlarge : a+2 ≤ v
    · have hbX := hhalf_gap (2*a-1) (by omega) (by omega)
      have hbR : 2*a-1 ∈ restrictedSumset X := by
        have hh := add_mem_restrictedSumset (hfull a le_rfl) (hfull (a-1) (by omega)) (by omega : a ≠ a-1)
        convert hh using 1 <;> omega
      have hbU := interval_restricted_mem X (m-1) (2*m-3-a) (2*m+(2*a-1)) hmiddle (by omega) (by omega)
      exact hD (2*a-1) (by omega) hbX hbR hbU
    · have hve : v=a+1 := by omega
      have hbX := hhalf_gap (2*a-3) (by omega) (by omega)
      have hbR : 2*a-3 ∈ restrictedSumset X := by
        have hh := add_mem_restrictedSumset (hfull a le_rfl) (hfull (a-3) (by omega)) (by omega : a ≠ a-3)
        convert hh using 1 <;> omega
      have hbU : 2*m+(2*a-3) ∈ restrictedSumset X := by
        have hh := add_mem_restrictedSumset (hmiddle (3*a) (by omega) (by omega))
          (hmiddle (3*a+1) (by omega) (by omega)) (by omega : 3*a ≠ 3*a+1)
        convert hh using 1 <;> omega
      exact hD (2*a-3) (by omega) hbX hbR hbU
  ext x
  simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    have hxb := hbound x hx
    by_cases hxl : x ≤ m-1
    · exact Or.inl ⟨Nat.zero_le _, hxl⟩
    right
    by_contra hn
    have hxw : x ≤ 2*m-2 := by omega
    have hy := hfull (2*m-2-x) (by omega)
    have hf := (hs.2.1 x hxw).2.mp ⟨hx, hy⟩
    omega
  · rintro (⟨_, hx⟩ | rfl | rfl)
    · exact hfull x (by omega)
    · exact hfinal.1
    · exact hfinal.2

set_option maxHeartbeats 2000000 in
lemma two_even_fibers_impossible (X : Finset ℕ) (m w : ℕ) (hm : 7 ≤ m)
    (hcard : X.card=m+2) (hbound : ∀ z ∈ X, z ≤ 2*m)
    (hw : 4 ≤ w) (hwd : w ≤ 2*m-4)
    (h1 : 1 ∈ X) (hfinal : 2*m-1 ∈ X ∧ 2*m ∈ X)
    (hwX : w ∉ X) (hwR : w ∉ restrictedSumset X) (hwU : 2*m+w ∉ restrictedSumset X)
    (htR : 2*m-2 ∉ restrictedSumset X) (htU : 4*m-2 ∉ restrictedSumset X)
    (hgap : ∀ z, 2*m-7 ≤ z → z ≤ 2*m-2 → z ∉ X)
    (hD : ∀ z, z < 2*m → z ∉ X → z ∈ restrictedSumset X →
      2*m+z ∈ restrictedSumset X → z=w-1) : False := by
  have hs := boundary_saturation X (2*m) w (Or.inl (by omega)) hbound (by omega) hwX hwR hwU
  have hp := hs.1 (by omega)
  let a := w/2
  have ha : 2 ≤ a := by dsimp [a]; omega
  have hwa : w=2*a := by dsimp [a]; omega
  have hnextX : w+1 ∉ X := by
    intro hh
    have he : 2*m+w-(w+1)=2*m-1 := by omega
    have hf := (hs.2.2.1 (w+1) (by omega) (by omega)).2.mp ⟨hh, by rw [he]; exact hfinal.1⟩
    omega
  have hn := even_upper_neighbor X (2*m) w (by omega) hbound (by omega) (by omega) hwX hwR hwU
  have hnextR : w+1 ∉ restrictedSumset X := by
    intro hh
    have he := hD (w+1) (by omega) hnextX hh (by simpa [Nat.add_assoc] using hn.1)
    omega
  have hfull (x : ℕ) (hx : x ≤ a) : x ∈ X :=
    (hn.2 hnextX).mp hnextR (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hx⟩)
  have hempty (x : ℕ) (hax : a < x) (hxw : x ≤ 2*a+1) : x ∉ X := by
    by_cases he : x=2*a+1
    · simpa only [he, ← hwa] using hnextX
    intro hx
    have hy := hfull (w-x) (by omega)
    have hf := (hs.2.1 x (by omega)).2.mp ⟨hx, hy⟩
    omega
  have htX := hgap (2*m-2) (by omega) (by omega)
  have ht := boundary_saturation X (2*m) (2*m-2) (Or.inl (by omega)) hbound (by omega)
    htX htR (by
      have he : 2*m+(2*m-2)=4*m-2 := by omega
      rw [he]
      exact htU)
  have hmid : m-1 ∈ X := ((ht.2.1 (m-1) (by omega)).2.mpr (by omega)).1
  have hma : 2*a+2 ≤ m-1 := by
    have hami : a < m-1 := by omega
    by_contra hn
    exact hempty (m-1) hami (by omega) hmid
  have hme : m-1=2*a+2 := by
    by_contra he
    have hbig : 2*a+2 < m-1 := by omega
    have hsmallX : 2*a+2 ∈ X := by
      have hf := (hs.2.2.1 (2*a+2) (by omega) (by omega)).1
      have harg : 2*m+w-(2*a+2)=2*m-2 := by omega
      rw [harg] at hf
      exact hf.resolve_right htX
    let z := 2*m-4-2*a
    have hzb : m ≤ z ∧ z < 2*m-2 := by dsimp [z]; omega
    have hzX : z ∉ X := by
      intro hz
      have harg : 2*m-2-(2*a+2)=z := by dsimp [z]; omega
      have hf := (ht.2.1 (2*a+2) (by omega)).2.mp ⟨hsmallX, by rw [harg]; exact hz⟩
      omega
    have htop : X ∩ Finset.Icc (z+1) (2*m-2)=Finset.Icc (z+1) (2*m-3-a) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_Icc]
      constructor
      · rintro ⟨hx, hxl, hxu⟩
        refine ⟨hxl, ?_⟩
        by_contra hn
        have hy := hfull (2*m-2-x) (by omega)
        have hf := (ht.2.1 x hxu).2.mp ⟨hx, hy⟩
        dsimp [z] at hxl
        omega
      · rintro ⟨hxl, hxu⟩
        refine ⟨?_, hxl, by omega⟩
        have hy := hempty (2*m-2-x) (by omega) (by dsimp [z] at hxl; omega)
        exact (ht.2.1 x (by omega)).1.resolve_right hy
    have hz1 : z+1 ∈ X := by
      have hh : z+1 ∈ X ∩ Finset.Icc (z+1) (2*m-2) := by
        rw [htop]
        exact Finset.mem_Icc.mpr (by dsimp [z]; omega)
      exact (Finset.mem_inter.mp hh).1
    have hzU : 2*m+z ∈ restrictedSumset X := by
      have hh := add_mem_restrictedSumset hz1 hfinal.1 (by dsimp [z]; omega : z+1 ≠ 2*m-1)
      convert hh using 1 <;> omega
    have hzR : z ∉ restrictedSumset X := by
      intro hh
      have hf := hD z (by omega) hzX hh hzU
      dsimp [z] at hf
      omega
    have hsplit := prefix_split X z (2*m-2) (by omega)
    rw [htop, Nat.card_Icc] at hsplit
    have hcount := ht.2.2.2.1
    have hzc : (Finset.Icc 0 z).card ≤ 2*(X ∩ Finset.Icc 0 z).card := by
      rw [Nat.card_Icc]
      dsimp [z] at hsplit ⊢
      omega
    have hzr := interval_reflection X 0 z (by omega) hzR (by simpa using hzc)
    have hzmid : z/2 ∈ X := ((hzr.1 (z/2) (by omega) (by omega)).2.mpr (by dsimp [z]; omega)).1
    have hum : m+a ∈ X := ((hs.2.2.1 (m+a) (by omega) (by omega)).2.mpr (by omega)).1
    have hh := add_mem_restrictedSumset hzmid hum (by dsimp [z]; omega : z/2 ≠ m+a)
    apply htR
    convert hh using 1 <;> dsimp [z] <;> omega
  have hmiddle (x : ℕ) (hx1 : 2*a+2 ≤ x) (hx2 : x ≤ 3*a+3) : x ∈ X := by
    by_cases he : x=2*a+2
    · convert hmid using 1 <;> omega
    have hy := hempty (2*m-2-x) (by omega) (by omega)
    exact (ht.2.1 x (by omega)).1.resolve_right hy
  have ha5 : 5 ≤ a := by
    by_contra hn
    exact hgap (3*a+3) (by omega) (by omega) (hmiddle (3*a+3) (by omega) le_rfl)
  have hbX := hempty (2*a-3) (by omega) (by omega)
  have hbR : 2*a-3 ∈ restrictedSumset X := by
    have hh := add_mem_restrictedSumset (hfull a le_rfl) (hfull (a-3) (by omega)) (by omega : a ≠ a-3)
    convert hh using 1 <;> omega
  have hbU : 2*m+(2*a-3) ∈ restrictedSumset X := by
    have hh := add_mem_restrictedSumset (hmiddle (3*a) (by omega) (by omega))
      (hmiddle (3*a+3) (by omega) (by omega)) (by omega : 3*a ≠ 3*a+3)
    convert hh using 1 <;> omega
  have hf := hD (2*a-3) (by omega) hbX hbR hbU
  omega

set_option maxHeartbeats 800000 in
lemma even_equality_reflected (X : Finset ℕ) (m : ℕ) (hm : 7 ≤ m)
    (hcard : X.card=m+2) (hbound : ∀ z ∈ X, z ≤ 2*m)
    (h0 : 0 ∈ X) (h1 : 1 ∈ X) (h2 : 2 ∈ X) (hfinal : 2*m-1 ∈ X ∧ 2*m ∈ X)
    (hgap : ∀ z, 2*m-7 ≤ z → z ≤ 2*m-2 → z ∉ X)
    (heq : (restrictedSumset X).card+1=3*m) :
    X=Finset.Icc 0 (m-1) ∪ {2*m-1,2*m} := by
  classical
  let R := restrictedSumset X
  let W := (Finset.range (2*m+1) \ X).filter (fun z => z ∉ R ∧ 2*m+z ∉ R)
  let D := (Finset.range (2*m+1) \ X).filter (fun z => z ∈ R ∧ 2*m+z ∈ R)
  have hf := boundary_fibers X (2*m) (by omega) h0 hfinal.2 hbound (Or.inl (by omega))
  have hcases : (W.card=1 ∧ D=∅) ∨ (W.card=2 ∧ D.card=1) := hf.2.2 (by omega) |>.2 (by omega)
  have wi (w : ℕ) (hw : w ∈ W) : 4 ≤ w ∧ w ≤ 2*m-2 ∧ w%2=0 ∧ w ∉ X ∧ w ∉ R ∧ 2*m+w ∉ R := by
    obtain ⟨hwH, hwR, hwU⟩ := Finset.mem_filter.mp hw
    obtain ⟨hwI, hwX⟩ := Finset.mem_sdiff.mp hwH
    have hwle := Finset.mem_range.mp hwI
    have hw0 : w ≠ 0 := fun he => hwX (he ▸ h0)
    have hw2 : w ≠ 2 := fun he => hwX (he ▸ h2)
    have hwd : w ≠ 2*m := fun he => hwX (he ▸ hfinal.2)
    have hs := boundary_saturation X (2*m) w (Or.inl (by omega)) hbound (by omega) hwX hwR hwU
    have hp := hs.1 (by omega)
    exact ⟨by omega, by omega, hp, hwX, hwR, hwU⟩
  have pred_hole (w : ℕ) (hw : w ∈ W) : w-1 ∉ X := by
    obtain ⟨hw4, hwd, hp, hwX, hwR, hwU⟩ := wi w hw
    intro hh
    have hs := boundary_saturation X (2*m) w (Or.inl (by omega)) hbound (by omega) hwX hwR hwU
    have hf := (hs.2.1 1 (by omega)).2.mp ⟨h1, hh⟩
    omega
  have pred_double (w : ℕ) (hw : w ∈ W) (hwd : w ≤ 2*m-4) : w-1 ∈ D := by
    obtain ⟨hw4, _, hp, hwX, hwR, hwU⟩ := wi w hw
    have hn := pred_hole w hw
    have hlo := (even_lower_neighbor X (2*m) w (by omega) hbound (by omega) (by omega) hwX hwR hwU).2
    have hhi : 2*m+w-1 ∈ R := by
      by_contra hnot
      have hfull := (even_upper_block X (2*m) w (by omega) hbound (by omega) hwX hwR hwU hn).mp hnot
      exact hgap (2*m-2) (by omega) (by omega) (hfull (Finset.mem_Icc.mpr (by omega)))
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), hn⟩, hlo, ?_⟩
    have he : 2*m+(w-1)=2*m+w-1 := by omega
    rw [he]
    exact hhi
  rcases hcases with ⟨hW, hD⟩ | ⟨hW, hD⟩
  · obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0<W.card by omega)
    obtain ⟨hw4, hwd, hp, hwX, hwR, hwU⟩ := wi w hw
    have hwe : w=2*m-2 := by
      by_contra hn
      have hh := pred_double w hw (by omega)
      rw [hD] at hh
      simpa using hh
    apply terminal_single_fiber X m hm hcard hbound hfinal
    · simpa only [hwe] using hwR
    · have he : 2*m+w=4*m-2 := by omega
      simpa only [he] using hwU
    · exact hgap
    · intro z hz hzX hzR hzU
      have hh : z ∈ D := Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), hzX⟩, hzR, hzU⟩
      rw [hD] at hh
      simpa using hh
  · obtain ⟨w, hw, v, hv, hwv⟩ : ∃ w ∈ W, ∃ v ∈ W, w<v := by
      obtain ⟨u, hu, v, hv, hne⟩ := Finset.one_lt_card.mp (by omega : 1<W.card)
      rcases lt_or_gt_of_ne hne with hh | hh
      · exact ⟨u, hu, v, hv, hh⟩
      · exact ⟨v, hv, u, hu, hh⟩
    obtain ⟨hw4, hwd, hwp, hwX, hwR, hwU⟩ := wi w hw
    obtain ⟨hv4, hvd, hvp, hvX, hvR, hvU⟩ := wi v hv
    have hwd4 : w ≤ 2*m-4 := by omega
    have hpred := pred_double w hw hwd4
    have huniq (z : ℕ) (hz : z ∈ D) : z=w-1 := Finset.card_le_one.mp hD.le z hz _ hpred
    have hve : v=2*m-2 := by
      by_contra hn
      have he := huniq (v-1) (pred_double v hv (by omega))
      omega
    exfalso
    apply two_even_fibers_impossible X m w hm hcard hbound hw4 hwd4 h1 hfinal hwX hwR hwU
    · simpa only [hve] using hvR
    · have he : 2*m+v=4*m-2 := by omega
      simpa only [he] using hvU
    · exact hgap
    · intro z hz hzX hzR hzU
      exact huniq z (Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), hzX⟩, hzR, hzU⟩)

lemma strict_even_boundary_reflected (P : Finset ℕ) (d : ℕ)
    (hn : 4 ≤ P.card) (hd : d+4=2*P.card)
    (h0 : 0 ∈ P) (h1 : 1 ∉ P) (hd2 : d-2 ∈ P) (hd1 : d-1 ∈ P) (hdP : d ∈ P)
    (hb : ∀ z ∈ P, z ≤ d) : 3*P.card-6 ≤ (restrictedSumset P).card := by
  let X := P.image (fun z => d-z)
  have hc : X.card=P.card := reflect_card P d hb
  have hr : (restrictedSumset X).card=(restrictedSumset P).card := reflect_sum_card P d hb
  have hXb : ∀ z ∈ X, z ≤ d := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    omega
  have hXgap : d-1 ∉ X := by rwa [reflected_member P d 1 hb (by omega)]
  have hh := strict_even_boundary X d (by omega) (by omega)
    (Finset.mem_image.mpr ⟨d, hdP, by omega⟩)
    (Finset.mem_image.mpr ⟨d-1, hd1, by omega⟩)
    (Finset.mem_image.mpr ⟨d-2, hd2, by omega⟩)
    (Finset.mem_image.mpr ⟨0, h0, by omega⟩) hXgap hXb
  omega

lemma even_boundary_equality (P : Finset ℕ) (p : ℕ) (hp : 9 ≤ p) (hcard : P.card=p)
    (h0 : 0 ∈ P) (hd : 2*p-4 ∈ P) (hb : ∀ z ∈ P, z ≤ 2*p-4)
    (hfinal : 2*p-6 ∈ P ∧ 2*p-5 ∈ P)
    (hseed : 1 ∉ P ∨ (1 ∈ P ∧ ∀ z, 2 ≤ z → z ≤ 7 → z ∉ P))
    (heq : (restrictedSumset P).card=3*p-7) :
    P={0,1} ∪ Finset.Icc (p-1) (2*p-4) := by
  rcases hseed with h1 | ⟨h1, hgap⟩
  · have hh := strict_even_boundary_reflected P (2*p-4) (by omega) (by omega) h0 h1
      (by convert hfinal.1 using 1 <;> omega) (by convert hfinal.2 using 1 <;> omega) hd hb
    omega
  let X := P.image (fun z => 2*p-4-z)
  have hXc : X.card=p := (reflect_card P (2*p-4) hb).trans hcard
  have hr : (restrictedSumset X).card=(restrictedSumset P).card := reflect_sum_card P (2*p-4) hb
  have hXb : ∀ z ∈ X, z ≤ 2*(p-2) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    omega
  have hXgap (z : ℕ) (hz1 : 2*(p-2)-7 ≤ z) (hz2 : z ≤ 2*(p-2)-2) : z ∉ X := by
    intro hz
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hz
    have := hb x hx
    exact hgap x (by omega) (by omega) hx
  have he := even_equality_reflected X (p-2) (by omega) (by omega) hXb
    (Finset.mem_image.mpr ⟨2*p-4, hd, by omega⟩)
    (Finset.mem_image.mpr ⟨2*p-5, hfinal.2, by omega⟩)
    (Finset.mem_image.mpr ⟨2*p-6, hfinal.1, by omega⟩)
    ⟨Finset.mem_image.mpr ⟨1, h1, by omega⟩, Finset.mem_image.mpr ⟨0, h0, by omega⟩⟩
    hXgap (by omega)
  ext x
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
  by_cases hx : x ≤ 2*p-4
  · have hh := reflected_member P (2*p-4) x hb hx
    change 2*p-4-x ∈ X ↔ x ∈ P at hh
    rw [he] at hh
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hh
    rw [← hh]
    omega
  · have hn : x ∉ P := fun h => hx (hb x h)
    simp only [hn, false_iff]
    omega

lemma canonical_boundary_sums (p : ℕ) (hp : 9 ≤ p) :
    restrictedSumset ({0,1} ∪ Finset.Icc (p-1) (2*p-4)) =
      {1} ∪ Finset.Icc (p-1) (2*p-3) ∪ Finset.Icc (2*p-1) (4*p-9) := by
  ext z
  constructor
  · intro hz
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := mem_restricted_lt.mp hz
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at ha hb ⊢
    omega
  · intro hz
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc] at hz
    rcases hz with (hz | hz) | hz
    · subst z
      exact add_mem_restrictedSumset (by simp) (by simp) (by omega : (0:ℕ) ≠ 1)
    · by_cases hzl : z ≤ 2*p-4
      · have hzP : z ∈ ({0,1} ∪ Finset.Icc (p-1) (2*p-4) : Finset ℕ) :=
          Finset.mem_union_right _ (Finset.mem_Icc.mpr (by omega))
        have hh := add_mem_restrictedSumset (by simp : 0 ∈ ({0,1} ∪ Finset.Icc (p-1) (2*p-4) : Finset ℕ)) hzP (by omega)
        simpa using hh
      · have he : z=1+(2*p-4) := by omega
        rw [he]
        exact add_mem_restrictedSumset (by simp) (Finset.mem_union_right _ (Finset.mem_Icc.mpr (by omega))) (by omega)
    · exact interval_restricted_mem _ (p-1) (2*p-4) z
        (fun x hxl hxu => Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨hxl,hxu⟩)) (by omega) (by omega)

lemma canonical_boundary_attainment (p : ℕ) (hp : 9 ≤ p) :
    let P := ({0,1} : Finset ℕ) ∪ Finset.Icc (p-1) (2*p-4)
    P.card=p ∧ P.gcd id=1 ∧ (restrictedSumset P).card=3*p-7 ∧
    ∀ z ∈ P, z ≠ 0 → z ≠ 1 → z ≠ p-1 → z ∈ restrictedSumset (P.erase 0) := by
  classical
  let P := ({0,1} : Finset ℕ) ∪ Finset.Icc (p-1) (2*p-4)
  have hdis : Disjoint ({0,1} : Finset ℕ) (Finset.Icc (p-1) (2*p-4)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    have := Finset.mem_Icc.mp hy
    omega
  have hcard : P.card=p := by
    dsimp [P]
    rw [Finset.card_union_of_disjoint hdis, Nat.card_Icc]
    norm_num
    omega
  have hgcd : P.gcd id=1 := Nat.dvd_one.mp (Finset.gcd_dvd (show 1 ∈ P by simp [P]) (f := id))
  have hrc : (restrictedSumset P).card=3*p-7 := by
    rw [canonical_boundary_sums p hp]
    have hdis1 : Disjoint ({1} : Finset ℕ) (Finset.Icc (p-1) (2*p-3)) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      have hx := Finset.mem_singleton.mp hx
      have := Finset.mem_Icc.mp hy
      omega
    have hdis2 : Disjoint (({1} : Finset ℕ) ∪ Finset.Icc (p-1) (2*p-3)) (Finset.Icc (2*p-1) (4*p-9)) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc] at hx hy
      omega
    rw [Finset.card_union_of_disjoint hdis2, Finset.card_union_of_disjoint hdis1,
      Finset.card_singleton, Nat.card_Icc, Nat.card_Icc]
    omega
  refine ⟨hcard, hgcd, hrc, ?_⟩
  intro z hz hz0 hz1 hzp
  change z ∈ P at hz
  have hzI : p-1 ≤ z ∧ z ≤ 2*p-4 := by
    simpa only [P, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, hz0, hz1,
      false_or, Finset.mem_Icc] using hz
  have h1 : 1 ∈ P.erase 0 := by simp [P]
  have hzprev : z-1 ∈ P.erase 0 := Finset.mem_erase.mpr ⟨by omega,
    Finset.mem_union_right _ (Finset.mem_Icc.mpr (by omega))⟩
  have hh := add_mem_restrictedSumset h1 hzprev (by omega : 1 ≠ z-1)
  convert hh using 1 <;> omega

lemma periodic_gcd (n h : ℕ) (f : ZMod n → ℤ)
    (hp : Function.Periodic f (h : ZMod n)) :
    Function.Periodic f (n.gcd h : ZMod n) := by
  have he : (n.gcd h : ZMod n) = (n.gcdB h : ℤ) • (h : ZMod n) := by
    have hh := congrArg (fun z : ℤ => (z : ZMod n)) (Nat.gcd_eq_gcd_ab n h)
    simpa only [Int.cast_natCast, Int.cast_add, Int.cast_mul, ZMod.natCast_self,
      zero_mul, mul_zero, zero_add, zsmul_eq_mul, mul_comm] using hh
  rw [he]
  exact hp.zsmul (n.gcdB h)

lemma periodic_residue (n q : ℕ) [NeZero n] (f : ZMod n → ℤ)
    (hp : Function.Periodic f (q : ZMod n)) (x y : ZMod n)
    (he : x.val % q = y.val % q) : f x = f y := by
  have hv (z : ZMod n) : f z = f (z.val % q : ZMod n) := by
    have hz : z = (z.val % q : ZMod n) + (z.val / q) • (q : ZMod n) := by
      rw [nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_add,
        Nat.mul_comm (z.val / q) q, Nat.mod_add_div, ZMod.natCast_zmod_val]
    conv_lhs => rw [hz]
    exact hp.nsmul (z.val / q) (z.val % q : ZMod n)
  rw [hv x, hv y, he]

lemma residue_add {n q : ℕ} [NeZero n] (hqn : q ∣ n) (x y : ZMod n) :
    (x + y).val % q = (x.val + y.val) % q := by
  rw [ZMod.val_add, Nat.mod_mod_of_dvd _ hqn]

lemma residue_natCast {n q : ℕ} (hqn : q ∣ n) (x : ℕ) :
    (x : ZMod n).val % q = x % q := by
  rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ hqn]

lemma residue_class_card (n q c : ℕ) [NeZero n] (hq : 0 < q)
    (hqn : q ∣ n) (hc : c < q) :
    (Finset.univ.filter (fun x : ZMod n => x.val % q = c)).card = n / q := by
  classical
  let S := (Finset.range (n / q)).image (fun i : ℕ => ((c + q * i : ℕ) : ZMod n))
  have hn : q * (n / q) = n := Nat.mul_div_cancel' hqn
  have hlt (i : ℕ) (hi : i < n / q) : c + q * i < n := by nlinarith
  have he : Finset.univ.filter (fun x : ZMod n => x.val % q = c) = S := by
    ext x
    constructor
    · intro hx
      have hr := (Finset.mem_filter.mp hx).2
      refine Finset.mem_image.mpr ⟨x.val / q, Finset.mem_range.mpr ?_, ?_⟩
      · exact (Nat.div_lt_iff_lt_mul hq).mpr (by nlinarith [ZMod.val_lt x])
      · rw [← hr, Nat.mod_add_div, ZMod.natCast_zmod_val]
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hival := hlt i (Finset.mem_range.mp hi)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        ZMod.val_natCast_of_lt hival]
      simp [Nat.add_mod, Nat.mod_eq_of_lt hc]
  rw [he, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  have hnateq := H2Proof.cast_injective_below n (hlt i (Finset.mem_range.mp hi))
    (hlt j (Finset.mem_range.mp hj)) hij
  nlinarith

lemma reflection_count (n : ℕ) [NeZero n] (B C : Finset (ZMod n))
    (hB : B.card = n / 2 + 1) (s : ZMod n)
    (hs : ∀ x ∈ B, ∀ y ∈ B, x + y = s → x = y)
    (hC : ∀ x, x ∈ C ↔ s - x ∈ C) :
    2 * (C.filter (fun x => x ∈ B)).card = C.card +
      (C.filter (fun x => x + x = s)).card := by
  classical
  let f := fun x : ZMod n => if x ∈ B then (1 : ℤ) else 0
  have he : ∑ x ∈ C, f (s - x) = ∑ x ∈ C, f x := by
    apply Finset.sum_bij (fun x _ => s - x)
    · intro x hx
      exact (hC x).mp hx
    · intro x hx y hy he
      exact sub_right_injective he
    · intro y hy
      refine ⟨s - y, (hC y).mp hy, ?_⟩
      abel
    · intro x hx
      rfl
  have hh := Finset.sum_congr (s₁ := C) (s₂ := C) rfl
    (fun x _ => (H2Proof.cyclic_reflection n B hB s hs).1 x)
  change (∑ x ∈ C, (f x + f (s - x))) = _ at hh
  rw [Finset.sum_add_distrib, he] at hh
  simp only [f, Finset.sum_boole, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, mul_one] at hh
  omega

lemma residue_add_multiple {n q : ℕ} [NeZero n] (hqn : q ∣ n)
    (x : ZMod n) (d : ℕ) (hd : q ∣ d) :
    (x + (d : ZMod n)).val % q = x.val % q := by
  rw [residue_add hqn, Nat.add_mod, residue_natCast hqn,
    Nat.mod_eq_zero_of_dvd hd, add_zero, Nat.mod_mod]

lemma residue_eq_cast {n q : ℕ} [NeZero n] [NeZero q] (hqn : q ∣ n)
    (x y : ZMod n) : x.val % q = y.val % q ↔
      ZMod.castHom hqn (ZMod q) x = ZMod.castHom hqn (ZMod q) y := by
  have hv (z : ZMod n) : (ZMod.castHom hqn (ZMod q) z).val = z.val % q := by
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    rw [map_natCast, ZMod.val_natCast]
  constructor
  · intro he
    apply ZMod.val_injective q
    rwa [hv, hv]
  · intro he
    have hh := congrArg ZMod.val he
    rwa [hv, hv] at hh

lemma odd_double_cancel (L : ℕ) [NeZero L] (hodd : L % 2 = 1) (x y : ZMod L)
    (he : x + x = y + y) : x = y := by
  have hh : (x - y) + (x - y) = 0 := by linear_combination he
  have hv := H2Proof.double_val (x - y) 0 hh
  simp only [ZMod.val_zero, Nat.zero_add] at hv
  have hz : (x - y).val = 0 := by omega
  have hz' : x - y = 0 := by
    apply ZMod.val_injective L
    simpa only [ZMod.val_zero] using hz
  exact sub_eq_zero.mp hz'

lemma cyclic_reflection_or (L : ℕ) [NeZero L] (B : Finset (ZMod L))
    (hc : B.card = L / 2 + 1) (s : ZMod L)
    (hs : ∀ x ∈ B, ∀ y ∈ B, x + y = s → x = y) (x : ZMod L) :
    x ∈ B ∨ s - x ∈ B := by
  classical
  have hh := (H2Proof.cyclic_reflection L B hc s hs).1 x
  by_cases hx : x ∈ B
  · exact Or.inl hx
  · right
    by_contra hy
    rw [if_neg hx, if_neg hy] at hh
    split_ifs at hh <;> omega

lemma cyclic_shift_present (L : ℕ) [NeZero L] (hodd : L % 2 = 1)
    (B : Finset (ZMod L)) (hc : B.card = L / 2 + 1) (a b x : ZMod L)
    (ha : ∀ u ∈ B, ∀ v ∈ B, u + v = a + a → u = v)
    (hb : ∀ u ∈ B, ∀ v ∈ B, u + v = b + b → u = v)
    (hx : x ∈ B) (hxa : x ≠ a) : x + (b + b - (a + a)) ∈ B := by
  have hy : a + a - x ∉ B := by
    intro hy
    have he := ha x hx (a + a - x) hy (by abel)
    have hh : x + x = a + a := by linear_combination he
    exact hxa (odd_double_cancel L hodd x a hh)
  have hh := (cyclic_reflection_or L B hc (b + b) hb (a + a - x)).resolve_left hy
  have he : b + b - (a + a - x) = x + (b + b - (a + a)) := by abel
  rwa [he] at hh

lemma odd_translation (n : ℕ) [NeZero n] (hodd : n%2=1)
    (B : Finset (ZMod n)) (hc : B.card=n/2+1) (u v : ZMod n)
    (hu : ∀ x ∈ B, ∀ y ∈ B, x+y=u+u → x=y)
    (hv : ∀ x ∈ B, ∀ y ∈ B, x+y=v+v → x=y) :
    ∀ x, (if x+(v+v-(u+u)) ∈ B then (1:ℤ) else 0) - (if x ∈ B then 1 else 0) =
      (if x=u+u-v then 1 else 0) - (if x=u then 1 else 0) := by
  classical
  intro x
  have h1 := (H2Proof.cyclic_reflection n B hc (u+u) hu).1 x
  have h2 := (H2Proof.cyclic_reflection n B hc (v+v) hv).1 (u+u-x)
  have e1 : x+x=u+u ↔ x=u := ⟨odd_double_cancel n hodd x u, fun h => by rw [h]⟩
  have e2 : (u+u-x)+(u+u-x)=v+v ↔ x=u+u-v := by
    constructor
    · intro h
      have he := odd_double_cancel n hodd (u+u-x) v h
      linear_combination -he
    · intro h
      rw [h]
      abel
  have ea : v+v-(u+u-x)=x+(v+v-(u+u)) := by abel
  simp only [e1] at h1
  simp only [e2, ea] at h2
  omega

lemma odd_constant_classes (n h : ℕ) [NeZero n] (f : ZMod n → ℤ) (u v : ZMod n)
    (hstep : (h : ZMod n)=v+v-(u+u))
    (hclass : u.val%(n.gcd h)=v.val%(n.gcd h))
    (hd : ∀ x, f (x+(h : ZMod n))-f x=
      (if x=u+u-v then 1 else 0)-(if x=u then 1 else 0)) :
    ∀ x y, x.val%(n.gcd h)=y.val%(n.gcd h) →
      x.val%(n.gcd h) ≠ u.val%(n.gcd h) → f x=f y := by
  classical
  let q := n.gcd h
  have hqpos : 0 < q := Nat.gcd_pos_of_pos_left h (Nat.pos_of_ne_zero (NeZero.ne n))
  have : NeZero q := ⟨by omega⟩
  have hqn : q ∣ n := Nat.gcd_dvd_left n h
  have hqh : q ∣ h := Nat.gcd_dvd_right n h
  have hexc : (u+u-v).val%q=u.val%q := by
    rw [residue_eq_cast hqn] at hclass ⊢
    simp only [map_add, map_sub]
    linear_combination hclass
  let F := fun x : ZMod n => if x.val%q=u.val%q then (0:ℤ) else f x
  have hFp : Function.Periodic F (h : ZMod n) := by
    intro x
    have hshift := residue_add_multiple hqn x h hqh
    dsimp [F]
    rw [hshift]
    by_cases hx : x.val%q=u.val%q
    · simp only [if_pos hx]
    · simp only [if_neg hx]
      have hn1 : x ≠ u+u-v := fun he => hx (he ▸ hexc)
      have hn2 : x ≠ u := fun he => hx (by rw [he])
      have hh := hd x
      rw [if_neg hn1, if_neg hn2] at hh
      omega
  have hFq := periodic_gcd n h F hFp
  intro x y hxy hx
  change x.val%q=y.val%q at hxy
  change x.val%q ≠ u.val%q at hx
  have hy : y.val%q ≠ u.val%q := by rw [← hxy]; exact hx
  have hh := periodic_residue n q F hFq x y hxy
  simpa only [F, if_neg hx, if_neg hy] using hh

set_option maxHeartbeats 1000000 in
lemma odd_two_missing_structure (n : ℕ) [NeZero n] (hodd : n%2=1)
    (B : Finset (ZMod n)) (hc : B.card=n/2+1) (u v : ZMod n) (huv : u ≠ v)
    (hu : ∀ x ∈ B, ∀ y ∈ B, x+y=u+u → x=y)
    (hv : ∀ x ∈ B, ∀ y ∈ B, x+y=v+v → x=y) :
    let h := v+v-(u+u)
    let q := n.gcd h.val
    let r := n/q
    q%2=1 ∧ r%2=1 ∧ 3 ≤ r ∧ u.val%q=v.val%q ∧
    (∀ x y, x.val%q=y.val%q → x.val%q ≠ u.val%q → (x ∈ B ↔ y ∈ B)) ∧
    (Finset.univ.filter (fun x : ZMod n => x.val%q=u.val%q ∧ x ∈ B))=
      (Finset.range (r/2+1)).image (fun i : ℕ => v+(i : ZMod n)*h) ∧
    v+(r/2 : ℕ)•h=u := by
  classical
  let h := v+v-(u+u)
  let q := n.gcd h.val
  let r := n/q
  have hqpos : 0 < q := Nat.gcd_pos_of_pos_left h.val (Nat.pos_of_ne_zero (NeZero.ne n))
  have : NeZero q := ⟨by omega⟩
  have hqn : q ∣ n := Nat.gcd_dvd_left n h.val
  have hqh : q ∣ h.val := Nat.gcd_dvd_right n h.val
  have hqodd : q%2=1 := Nat.odd_iff.mp ((Nat.odd_iff.mpr hodd).of_dvd_nat hqn)
  have hrdiv : r ∣ n := ⟨q, (Nat.div_mul_cancel hqn).symm⟩
  have hrodd : r%2=1 := Nat.odd_iff.mp ((Nat.odd_iff.mpr hodd).of_dvd_nat hrdiv)
  have horder : addOrderOf h=r := by
    have hh := ZMod.addOrderOf_coe h.val (NeZero.ne n)
    simpa only [ZMod.natCast_zmod_val] using hh
  have hrpos : 0 < r := by rw [← horder]; exact addOrderOf_pos h
  have hnzero : h ≠ 0 := by
    intro hh
    apply huv
    exact odd_double_cancel n hodd u v (by dsimp [h] at hh; linear_combination -hh)
  have hr3 : 3 ≤ r := by
    have hperiod := addOrderOf_nsmul_eq_zero h
    rw [horder] at hperiod
    by_contra hn
    have he : r=1 := by omega
    rw [he, one_nsmul] at hperiod
    exact hnzero hperiod
  let ψ := ZMod.castHom hqn (ZMod q)
  have hψh : ψ h=0 := by
    conv_lhs => rw [← ZMod.natCast_zmod_val h]
    rw [map_natCast]
    exact (ZMod.natCast_eq_zero_iff h.val q).mpr hqh
  have hψuv : ψ u=ψ v := by
    apply odd_double_cancel q hqodd
    dsimp [h] at hψh
    simp only [map_sub, map_add] at hψh
    linear_combination -hψh
  have huvclass : u.val%q=v.val%q := (residue_eq_cast hqn u v).mpr hψuv
  have hconst : ∀ x y, x.val%q=y.val%q → x.val%q ≠ u.val%q → (x ∈ B ↔ y ∈ B) := by
    intro x y hxy hx
    have hh := odd_constant_classes n h.val (fun z => if z ∈ B then (1:ℤ) else 0) u v
      (ZMod.natCast_zmod_val h) huvclass (by
        intro z
        simpa only [ZMod.natCast_zmod_val] using odd_translation n hodd B hc u v hu hv z) x y hxy hx
    split_ifs at hh <;> simp_all
  have hvB : v ∈ B := by
    have hh := cyclic_reflection_or n B hc (v+v) hv v
    simpa only [add_sub_cancel_left, or_self] using hh
  have hpres : ∀ i : ℕ, i ≤ r/2 → v+(i : ZMod n)*h ∈ B := by
    intro i
    induction i with
    | zero => simpa using hvB
    | succ i ih =>
      intro hi
      have hp := ih (by omega)
      have hne : v+(i : ZMod n)*h ≠ u := by
        intro he
        have hm : (2*i+1)•h=0 := by
          rw [nsmul_eq_mul]
          push_cast
          have hhe : h=v+v-(u+u) := rfl
          linear_combination 2*he+hhe
        have hdvd := addOrderOf_dvd_of_nsmul_eq_zero hm
        rw [horder] at hdvd
        have hh := Nat.le_of_dvd (by omega : 0 < 2*i+1) hdvd
        omega
      have hh := cyclic_shift_present n hodd B hc u v (v+(i : ZMod n)*h) hu hv hp hne
      convert hh using 1
      dsimp [h]
      push_cast
      ring
  let C := Finset.univ.filter (fun x : ZMod n => x.val%q=u.val%q)
  let V := (Finset.range (r/2+1)).image (fun i : ℕ => v+(i : ZMod n)*h)
  have hVC : V ⊆ C.filter (fun x => x ∈ B) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi' := Finset.mem_range.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hpres i (by omega)⟩
    rw [residue_eq_cast hqn]
    change ψ (v+(i : ZMod n)*h)=ψ u
    simp only [map_add, map_mul, hψh, mul_zero, add_zero]
    exact hψuv.symm
  have hVc : V.card=r/2+1 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj he
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    apply nsmul_injOn_Iio_addOrderOf (x := h) (by change i < addOrderOf h; omega)
      (by change j < addOrderOf h; omega)
    simpa only [nsmul_eq_mul] using add_left_cancel he
  have hCreflect : ∀ x, x ∈ C ↔ u+u-x ∈ C := by
    intro x
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [residue_eq_cast hqn, residue_eq_cast hqn]
    change ψ x=ψ u ↔ ψ (u+u-x)=ψ u
    simp only [map_sub, map_add]
    constructor <;> intro hh <;> linear_combination -hh
  have hCc : C.card=r := residue_class_card n q (u.val%q) hqpos hqn (Nat.mod_lt _ hqpos)
  have hF : C.filter (fun x => x+x=u+u)={u} := by
    ext x
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hh
      exact odd_double_cancel n hodd x u hh.2
    · intro he
      subst x
      exact ⟨rfl, rfl⟩
  have hCcB := reflection_count n B C hc (u+u) hu hCreflect
  rw [hCc, hF, Finset.card_singleton] at hCcB
  have hCV : C.filter (fun x => x ∈ B)=V := (Finset.eq_of_subset_of_card_le hVC (by omega)).symm
  have hlast : v+(r/2 : ℕ)•h=u := by
    apply odd_double_cancel n hodd
    have hperiod := addOrderOf_nsmul_eq_zero h
    rw [horder, nsmul_eq_mul] at hperiod
    have hr : r=2*(r/2)+1 := by omega
    rw [hr] at hperiod
    push_cast at hperiod
    rw [nsmul_eq_mul]
    have hhe : h=v+v-(u+u) := rfl
    linear_combination hperiod-hhe
  refine ⟨hqodd, hrodd, hr3, huvclass, hconst, ?_, hlast⟩
  convert hCV using 1
  ext x
  simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

set_option maxHeartbeats 600000 in
lemma odd_full_classes (n q : ℕ) [NeZero n] [NeZero q] (hqn : q ∣ n) (hqodd : q%2=1)
    (B : Finset (ZMod n)) (hc : B.card=n/2+1) (u : ZMod n)
    (hu : ∀ x ∈ B, ∀ y ∈ B, x+y=u+u → x=y)
    (hconst : ∀ x y, x.val%q=y.val%q → x.val%q ≠ u.val%q → (x ∈ B ↔ y ∈ B)) :
    let ψ := ZMod.castHom hqn (ZMod q)
    ∃ U : Finset (ZMod q), U.card=q/2 ∧ ψ u ∉ U ∧
      (∀ x, ψ x ≠ ψ u → (x ∈ B ↔ ψ x ∈ U)) ∧
      (∀ a, a ≠ ψ u → (a ∈ U ↔ ψ u+ψ u-a ∉ U)) := by
  classical
  let ψ := ZMod.castHom hqn (ZMod q)
  let c := ψ u
  let U := Finset.univ.filter (fun a : ZMod q => a ≠ c ∧ (a.val : ZMod n) ∈ B)
  have hlift (a : ZMod q) : ψ (a.val : ZMod n)=a := by simp [ψ]
  have hcU : c ∉ U := by simp [U]
  have hmem (x : ZMod n) (hx : ψ x ≠ c) : x ∈ B ↔ ψ x ∈ U := by
    have he : x.val%q=((ψ x).val : ZMod n).val%q := by
      apply (residue_eq_cast hqn _ _).mpr
      rw [hlift]
    have hn : x.val%q ≠ u.val%q := fun he => hx ((residue_eq_cast hqn _ _).mp he)
    have hh := hconst x ((ψ x).val : ZMod n) he hn
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨hx, hh.mp h⟩, fun h => hh.mpr h.2⟩
  have hpair (a : ZMod q) (ha : a ≠ c) : a ∈ U ↔ c+c-a ∉ U := by
    have hna : c+c-a ≠ c := by intro he; apply ha; linear_combination -he
    let x : ZMod n := a.val
    have hx : ψ x ≠ c := by simpa only [x, hlift] using ha
    have hy : ψ (u+u-x) ≠ c := by simpa only [map_sub, map_add, x, hlift] using hna
    have hmx : x ∈ B ↔ a ∈ U := by simpa only [x, hlift] using hmem x hx
    have hmy : u+u-x ∈ B ↔ c+c-a ∈ U := by
      simpa only [map_sub, map_add, x, hlift] using hmem (u+u-x) hy
    constructor
    · intro haU hbU
      have he := hu x (hmx.mpr haU) (u+u-x) (hmy.mpr hbU) (by abel)
      have heq := congrArg ψ he
      simp only [map_sub, map_add, x, hlift] at heq
      apply ha
      exact odd_double_cancel q hqodd a c (by linear_combination heq)
    · intro hbU
      have hor := cyclic_reflection_or n B hc (u+u) hu x
      exact hmx.mp (hor.resolve_right (fun hh => hbU (hmy.mp hh)))
  let V := U.image (fun a => c+c-a)
  have hVc : V.card=U.card := Finset.card_image_of_injective _ (fun x y he => sub_right_injective he)
  have hd : Disjoint U V := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hb
    have hbc : b ≠ c := (Finset.mem_filter.mp hb).2.1
    exact (hpair b hbc).mp hb (he.symm ▸ ha)
  have hunion : U ∪ V=Finset.univ.erase c := by
    ext a
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro (ha | ha)
      · exact (Finset.mem_filter.mp ha).2.1
      · obtain ⟨b, hb, he⟩ := Finset.mem_image.mp ha
        have hbc := (Finset.mem_filter.mp hb).2.1
        intro hac
        apply hbc
        linear_combination -he-hac
    · intro ha
      by_cases haU : a ∈ U
      · exact Or.inl haU
      · right
        have hbc : c+c-a ≠ c := by intro he; apply ha; linear_combination -he
        have hb : c+c-a ∈ U := (hpair (c+c-a) hbc).mpr (by simpa only [sub_sub_cancel] using haU)
        exact Finset.mem_image.mpr ⟨c+c-a, hb, by abel⟩
  have hcount := Finset.card_union_of_disjoint hd
  rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, ZMod.card, hVc] at hcount
  refine ⟨U, by omega, hcU, hmem, hpair⟩

lemma odd_progression_zero_internal (n : ℕ) [NeZero n] (hodd : n%2=1)
    (B : Finset (ZMod n)) (hc : B.card=n/2+1) (u v : ZMod n) (huv : u ≠ v)
    (hu : ∀ x ∈ B, ∀ y ∈ B, x+y=u+u → x=y)
    (hv : ∀ x ∈ B, ∀ y ∈ B, x+y=v+v → x=y)
    (h0 : 0 ∈ B) (hu0 : u+u ≠ 0) (hv0 : v+v ≠ 0)
    (hq : n.gcd (v+v-(u+u)).val=1) :
    ∃ i : ℕ, 1 ≤ i ∧ i < n/2 ∧ v+(i : ZMod n)*(v+v-(u+u))=0 := by
  classical
  have hs := odd_two_missing_structure n hodd B hc u v huv hu hv
  dsimp only at hs
  have he := hs.2.2.2.2.2.1
  have hlast := hs.2.2.2.2.2.2
  rw [hq, Nat.div_one] at he hlast
  have hz : (0 : ZMod n) ∈ Finset.univ.filter (fun x : ZMod n => x.val%1=u.val%1 ∧ x ∈ B) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h0, and_true, ZMod.val_zero]
    omega
  rw [he] at hz
  obtain ⟨i, hi, hiz⟩ := Finset.mem_image.mp hz
  have hib := Finset.mem_range.mp hi
  have hi0 : i ≠ 0 := by
    intro h
    simp only [h, Nat.cast_zero, zero_mul, add_zero] at hiz
    exact hv0 (by rw [hiz]; simp)
  have hilast : i ≠ n/2 := by
    intro h
    rw [h, ← nsmul_eq_mul, hlast] at hiz
    exact hu0 (by rw [hiz]; simp)
  exact ⟨i, by omega, by omega, hiz⟩

lemma odd_boundary_equality (C : Finset ℕ) (L : ℕ) [NeZero L]
    (hk : 3 ≤ C.card) (h0 : 0 ∈ C) (hL : L ∈ C) (hbound : ∀ x ∈ C, x ≤ L)
    (hdiam : L + 3 = 2 * C.card) (heq : (restrictedSumset C).card = 3 * C.card - 7) :
    let B := (C.erase L).image (fun x : ℕ => (x : ZMod L))
    B.card = L / 2 + 1 ∧
    (∀ w, w < L → w ∉ C → w ∈ restrictedSumset C → L + w ∈ restrictedSumset C → False) ∧
    (∃ a b : ZMod L, a ≠ b ∧
      (∀ x ∈ B, ∀ y ∈ B, x + y = a + a → x = y) ∧
      (∀ x ∈ B, ∀ y ∈ B, x + y = b + b → x = y)) ∧
    ¬(∀ x ∈ B, ∀ y ∈ B, x + y = 0 → x = y) := by
  classical
  let R := restrictedSumset C
  let W := (Finset.range (L + 1) \ C).filter (fun w => w ∉ R ∧ L + w ∉ R)
  let D := (Finset.range (L + 1) \ C).filter (fun w => w ∈ R ∧ L + w ∈ R)
  let B := (C.erase L).image (fun x : ℕ => (x : ZMod L))
  have hLp : 0 < L := by omega
  have hc := H2Proof.gap_count C L hLp h0 hL hbound
  change R.card + W.card + 2 = L + C.card + D.card at hc
  have hw := H2Proof.gap_bound C L hLp hL hbound (by omega)
  change W.card ≤ 2 at hw
  change R.card = 3 * C.card - 7 at heq
  have hWc : W.card = 2 := by omega
  have hDc : D.card = 0 := by omega
  have hBc : B.card = L / 2 + 1 := by
    rw [H2Proof.cyclic_image_card C L hL hbound]
    omega
  have hW (w : ℕ) (hw : w ∈ W) : 0 < w ∧ w < L ∧ w ∉ R ∧ L + w ∉ R := by
    obtain ⟨hwH, hwR, hwLR⟩ := Finset.mem_filter.mp hw
    obtain ⟨hwI, hwC⟩ := Finset.mem_sdiff.mp hwH
    have hi := Finset.mem_range.mp hwI
    have hw0 : w ≠ 0 := fun he => hwC (he ▸ h0)
    have hwL : w ≠ L := fun he => hwC (he ▸ hL)
    exact ⟨by omega, by omega, hwR, hwLR⟩
  obtain ⟨w, hwW, z, hzW, hwz⟩ := Finset.one_lt_card.mp (by omega : 1 < W.card)
  have hwi := hW w hwW
  have hzi := hW z hzW
  have hwMiss := H2Proof.nat_cyclic_missing C L w hbound hwi.2.1 hwi.2.2.1 hwi.2.2.2
  have hzMiss := H2Proof.nat_cyclic_missing C L z hbound hzi.2.1 hzi.2.2.1 hzi.2.2.2
  have hwzCast : (w : ZMod L) ≠ (z : ZMod L) := fun he =>
    hwz (H2Proof.cast_injective_below L hwi.2.1 hzi.2.1 he)
  have hw0Cast : (w : ZMod L) ≠ 0 := by
    intro he
    have hh := H2Proof.cast_injective_below L hwi.2.1 hLp (show (w : ZMod L) = (0 : ℕ) by simpa using he)
    omega
  have hz0Cast : (z : ZMod L) ≠ 0 := by
    intro he
    have hh := H2Proof.cast_injective_below L hzi.2.1 hLp (show (z : ZMod L) = (0 : ℕ) by simpa using he)
    omega
  refine ⟨hBc, ?_, ?_, ?_⟩
  · intro v hv hvC hvR hvLR
    have hpos : 0 < D.card := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), hvC⟩, hvR, hvLR⟩⟩
    omega
  · obtain ⟨a, ha⟩ := (H2Proof.cyclic_reflection L B hBc (w : ZMod L) hwMiss).2
    obtain ⟨b, hb⟩ := (H2Proof.cyclic_reflection L B hBc (z : ZMod L) hzMiss).2
    refine ⟨a, b, ?_, ?_, ?_⟩
    · intro he
      exact hwzCast (ha.symm.trans ((congrArg (fun x => x + x) he).trans hb))
    · simpa only [ha] using hwMiss
    · simpa only [hb] using hzMiss
  · intro hzero
    have hh := H2Proof.cyclic_missing_bound L B ({(w : ZMod L), (z : ZMod L), 0}) hBc (by
      intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · exact hwMiss
      · exact hzMiss
      · exact hzero)
    have hcc : ({(w : ZMod L), (z : ZMod L), 0} : Finset (ZMod L)).card = 3 := by
      simp [hwzCast, hw0Cast, hz0Cast]
    omega

lemma cyclic_unit_two_missing (M : ℕ) (hM : 3 ≤ M)
    (B : Finset (ZMod (2*M+1))) (hc : B.card=M+1) (u v : ZMod (2*M+1)) (huv : u ≠ v)
    (hu : ∀ x ∈ B, ∀ y ∈ B, x+y=u+u → x=y)
    (hv : ∀ x ∈ B, ∀ y ∈ B, x+y=v+v → x=y)
    (hu0 : u+u ≠ 0) (hv0 : v+v ≠ 0)
    (hq : (2*M+1).gcd (v+v-(u+u)).val=1)
    (h0 : 0 ∈ B) (h1 : -1 ∉ B) (h2 : -2 ∈ B) (h3 : -3 ∈ B)
    (hsparse : ∀ i j : ℕ, 1 ≤ i → i ≤ 5 → 1 ≤ j → j ≤ 5 →
      (i : ZMod (2*M+1)) ∈ B → (j : ZMod (2*M+1)) ∈ B → i=j) :
    ∀ z : ℕ, 1 ≤ z → z ≤ 6 → ((z : ZMod (2*M+1)) ∈ B ↔ z=3 ∨ z=6) := by
  have : NeZero (2*M+1) := ⟨by omega⟩
  have hhalf : (2*M+1)/2=M := by omega
  have hs := odd_two_missing_structure (2*M+1) (by omega) B (by omega) u v huv hu hv
  dsimp only at hs
  have he := hs.2.2.2.2.2.1
  have hlast := hs.2.2.2.2.2.2
  rw [hq, Nat.div_one, hhalf] at he hlast
  have hBe : B=(Finset.range (M+1)).image (fun i : ℕ => v+(i : ZMod (2*M+1))*(v+v-(u+u))) := by
    convert he using 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.mod_one, and_true, true_and]
  have hunit : IsUnit (v+v-(u+u)) := by
    rw [← ZMod.natCast_zmod_val (v+v-(u+u))]
    apply (ZMod.isUnit_iff_coprime _ _).mpr
    change (v+v-(u+u)).val.gcd (2*M+1)=1
    rw [Nat.gcd_comm]
    exact hq
  obtain ⟨s, hse⟩ := hunit
  apply cyclic_half_obstruction M hM B v s ?_ h0 ?_ ?_ h1 h2 h3 hsparse
  · intro x
    rw [hBe]
    simp only [Finset.mem_image, Finset.mem_range, hse]
    constructor
    · rintro ⟨i, hi, he⟩
      exact ⟨i, by omega, he⟩
    · rintro ⟨i, hi, he⟩
      exact ⟨i, by omega, he⟩
  · intro he
    exact hv0 (by rw [he]; simp)
  · rw [hse, ← nsmul_eq_mul, hlast]
    intro he
    exact hu0 (by rw [he]; simp)

lemma full_class_partial_sum (P : Finset ℕ) (n q r c u a b : ℕ)
    (hq : 0 < q) (hn : n=q*r) (hc : c < q) (hu : u < q) (huc : u ≠ c)
    (hab : a < b) (hbn : b < n) (haP : a ∈ P) (hbP : b ∈ P)
    (hac : a%q=c) (hbc : b%q=c)
    (hfull : ∀ z, z < n → z%q=u → z ∈ P)
    (hempty : ∀ z, z < n → z%q=(c+u)%q → z ∉ P)
    (hD : ∀ z, z < n → z ∉ P → z ∈ restrictedSumset P → n+z ∈ restrictedSumset P → False) : False := by
  have had := Nat.mod_add_div a q
  have hbd := Nat.mod_add_div b q
  rw [hac] at had
  rw [hbc] at hbd
  have hquot : a/q < b/q := by
    by_contra hh
    have he := Nat.mul_le_mul_left q (by omega : b/q ≤ a/q)
    omega
  have hbquot : b/q < r := (Nat.div_lt_iff_lt_mul hq).mpr (by nlinarith)
  let j := b/q-a/q
  have hj : 1 ≤ j ∧ j < r := (show ∀ A B R : ℕ, A < B → B < R → 1 ≤ B-A ∧ B-A < R by
    intro A B R hAB hBR
    omega) _ _ _ hquot hbquot
  have hstep : b=a+j*q := by
    have hh : a/q+j=b/q := by dsimp [j]; omega
    have he := congrArg (fun t => q*t) hh
    nlinarith only [had, hbd, he]
  let z := u+(r-j)*q
  have hzn : z < n := by
    have hh := Nat.mul_le_mul_right q (show r-j+1 ≤ r by omega)
    dsimp [z]
    nlinarith only [hn, hu, hh]
  have hzu : z%q=u := by dsimp [z]; simp [Nat.add_mod, Nat.mod_eq_of_lt hu]
  have hzP := hfull z hzn hzu
  have huP := hfull u (by nlinarith) (Nat.mod_eq_of_lt hu)
  have hau : a ≠ u := by
    intro he
    rw [he, Nat.mod_eq_of_lt hu] at hac
    omega
  have hbz : b ≠ z := by intro he; rw [he, hzu] at hbc; omega
  have hsum : n+(a+u)=b+z := by
    have he := congrArg (fun t => t*q) (show r-j+j=r by omega)
    dsimp [z]
    nlinarith only [hn, hstep, he]
  have haz : a+u < n := by
    have hjq := Nat.mul_le_mul_right q hj.1
    nlinarith only [hstep, hbn, hu, hjq]
  have hnot := hempty (a+u) haz (by rw [Nat.add_mod, hac, Nat.mod_eq_of_lt hu])
  apply hD (a+u) haz hnot (add_mem_restrictedSumset haP huP hau)
  rw [hsum]
  exact add_mem_restrictedSumset hbP hzP hbz

set_option maxHeartbeats 600000 in
lemma generated_opposite_classes_impossible (P : Finset ℕ) (d g x y : ℕ)
    (hg : 1 < g) (hgodd : g%2=1) (hgd : g ∣ d) (hgdlt : g < d)
    (hd : d ∈ P) (hx : x ∈ P) (hy : y ∈ P) (hx0 : 0 < x) (hxy : x < y) (hy6 : 6 ≤ y)
    (hmin : ∀ z ∈ P, 0 < z → z ≠ x → y ≤ z)
    (hgen : ∀ z ∈ P, z ≠ 0 → z ≠ x → z ≠ y → z ∈ restrictedSumset (P.erase 0))
    (hclass : ∀ a b, a < d → b < d → a%g=b%g → a%g ≠ 0 → (a ∈ P ↔ b ∈ P))
    (hopp : ∀ a, 0 < a → a < g → (a ∈ P ↔ g-a ∉ P)) : False := by
  classical
  have hg3 : 3 ≤ g := by omega
  have pair (a : ℕ) (ha0 : 0 < a) (hag : a < g) : a ∈ P ∨ g-a ∈ P := by
    by_cases ha : a ∈ P
    · exact Or.inl ha
    · right
      by_contra hb
      exact ha ((hopp a ha0 hag).mpr hb)
  have twosmall {a b : ℕ} (ha : a ∈ P) (hb : b ∈ P) (ha0 : 0 < a) (hb0 : 0 < b)
      (hne : a ≠ b) : y ≤ max a b := by
    by_cases hax : a=x
    · have hbx : b ≠ x := by omega
      exact (hmin b hb hb0 hbx).trans (le_max_right _ _)
    · exact (hmin a ha ha0 hax).trans (le_max_left _ _)
  have yg : y < g := by
    by_cases he : g=3
    · subst g
      have hd6 : 6 ≤ d := by
        obtain ⟨r, hr⟩ := hgd
        omega
      rcases pair 1 (by omega) (by omega) with h1 | h2
      · have h4 : 4 ∈ P := (hclass 4 1 (by omega)
          (by omega) (by omega) (by omega)).mpr h1
        have := twosmall h1 h4 (by omega) (by omega) (by omega)
        omega
      · have h2' : 2 ∈ P := h2
        have h5 : 5 ∈ P := (hclass 5 2 (by omega) (by omega) (by omega) (by omega)).mpr h2'
        have := twosmall h2' h5 (by omega) (by omega) (by omega)
        omega
    · have hg5 : 5 ≤ g := by omega
      rcases pair 1 (by omega) (by omega) with h1 | h1 <;>
        rcases pair 2 (by omega) (by omega) with h2 | h2
      all_goals
        have := twosmall h1 h2 (by omega) (by omega) (by omega)
        omega
  let S := P.filter (fun z => 0 < z ∧ g ∣ z)
  have hSn : S.Nonempty := ⟨d, Finset.mem_filter.mpr ⟨hd, by omega, hgd⟩⟩
  let z := S.min' hSn
  have hzS := S.min'_mem hSn
  obtain ⟨hzP, hz0, hgdz⟩ := Finset.mem_filter.mp hzS
  change z ∈ P at hzP
  change 0 < z at hz0
  change g ∣ z at hgdz
  have hgz : g ≤ z := Nat.le_of_dvd hz0 hgdz
  have hzd : z ≤ d := S.min'_le d (Finset.mem_filter.mpr ⟨hd, by omega, hgd⟩)
  obtain ⟨a, ha, b, hb, ha0, hab, hbz, he⟩ := generated_pair_earlier P
    (hgen z hzP (by omega) (by omega) (by omega))
  have hnonzero (t : ℕ) (ht : t ∈ P) (ht0 : 0 < t) (htz : t < z) : t%g ≠ 0 := by
    intro hh
    have htS : t ∈ S := Finset.mem_filter.mpr ⟨ht, ht0, Nat.dvd_of_mod_eq_zero hh⟩
    have hh := S.min'_le t htS
    change z ≤ t at hh
    omega
  have han := hnonzero a ha ha0 (by omega)
  have hbn := hnonzero b hb (by omega) hbz
  have har : a%g < g := Nat.mod_lt _ (by omega)
  have hbr : b%g < g := Nat.mod_lt _ (by omega)
  have hamem : a%g ∈ P := (hclass (a%g) a (by omega) (by omega) (by simp) (by simpa using han)).mpr ha
  have hbmem : b%g ∈ P := (hclass (b%g) b (by omega) (by omega) (by simp) (by simpa using hbn)).mpr hb
  have hsum : (a%g+b%g)%g=0 := by
    rw [← Nat.add_mod, he]
    exact Nat.mod_eq_zero_of_dvd hgdz
  have hbe : b%g=g-a%g := by
    have hh := H2Proof.small_mod g (a%g+b%g) 0 (by omega) (by omega) hsum
    omega
  exact ((hopp (a%g) (by omega) har).mp hamem) (hbe ▸ hbmem)

set_option maxHeartbeats 600000 in
lemma cyclic_closed_block (q : ℕ) [NeZero q] (U : Finset (ZMod q)) (s : (ZMod q)ˣ)
    (hcard : U.card < q)
    (hstep : ∀ x ∈ U, x ≠ 0 → x+(s : ZMod q) ∈ U) :
    U=(Finset.range U.card).image (fun i : ℕ => -(i : ZMod q)*(s : ZMod q)) := by
  classical
  have hinj (i j : ℕ) (hi : i < q) (hj : j < q)
      (he : -(i : ZMod q)*(s : ZMod q)=-(j : ZMod q)*(s : ZMod q)) : i=j := by
    have hh := s.isUnit.mul_right_cancel he
    exact H2Proof.cast_injective_below q hi hj (neg_injective hh)
  have hsub : U ⊆ (Finset.range U.card).image (fun i : ℕ => -(i : ZMod q)*(s : ZMod q)) := by
    intro x hx
    let i := (-x*(↑s⁻¹ : ZMod q)).val
    have hiq : i < q := ZMod.val_lt _
    have hix : -(i : ZMod q)*(s : ZMod q)=x := by
      dsimp [i]
      rw [ZMod.natCast_zmod_val]
      simp [mul_assoc]
    have hdown : ∀ r : ℕ, r ≤ i → -((i-r : ℕ) : ZMod q)*(s : ZMod q) ∈ U := by
      intro r
      induction r with
      | zero => intro hr; simpa only [Nat.sub_zero, hix] using hx
      | succ r ih =>
        intro hr
        have hprev := ih (by omega)
        have hn : -((i-r : ℕ) : ZMod q)*(s : ZMod q) ≠ 0 := by
          intro he
          have hz : -((i-r : ℕ) : ZMod q)=0 := s.isUnit.mul_right_cancel (by simpa using he)
          have hz' : ((i-r : ℕ) : ZMod q)=0 := neg_eq_zero.mp hz
          have hh := H2Proof.cast_injective_below q (by omega : i-r < q) (Nat.pos_of_ne_zero (NeZero.ne q))
            (show ((i-r : ℕ) : ZMod q)=(0 : ℕ) by simpa using hz')
          omega
        have hh := hstep _ hprev hn
        have he : i-r=(i-(r+1))+1 := by omega
        rw [he] at hh
        push_cast at hh
        convert hh using 1 <;> ring
    have hseg : (Finset.range (i+1)).image (fun j : ℕ => -(j : ZMod q)*(s : ZMod q)) ⊆ U := by
      intro y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      have hj' := Finset.mem_range.mp hj
      have hh := hdown (i-j) (by omega)
      have he : i-(i-j)=j := by omega
      simpa only [he] using hh
    have hsegcard : ((Finset.range (i+1)).image (fun j : ℕ => -(j : ZMod q)*(s : ZMod q))).card=i+1 := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro a ha b hb he
      exact hinj a b (by have := Finset.mem_range.mp ha; omega)
        (by have := Finset.mem_range.mp hb; omega) he
    have hiU : i < U.card := by have := Finset.card_le_card hseg; omega
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hiU, hix⟩
  apply Finset.eq_of_subset_of_card_le hsub
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj he
  exact hinj i j (by have := Finset.mem_range.mp hi; omega)
    (by have := Finset.mem_range.mp hj; omega) he

set_option maxHeartbeats 1000000 in
lemma quotient_increment_coprime (P : Finset ℕ) (d q x y : ℕ) [NeZero q]
    (hqodd : q%2=1) (hqd : q ∣ d) (hqdt : q < d)
    (hd : d ∈ P) (hx : x ∈ P) (hy : y ∈ P) (hx0 : 0 < x) (hxy : x < y) (hy6 : 6 ≤ y)
    (hmin : ∀ z ∈ P, 0 < z → z ≠ x → y ≤ z)
    (hgen : ∀ z ∈ P, z ≠ 0 → z ≠ x → z ≠ y → z ∈ restrictedSumset (P.erase 0))
    (c : ZMod q) (U : Finset (ZMod q))
    (hclass : ∀ z, z < d → (z : ZMod q) ≠ c → (z ∈ P ↔ (z : ZMod q) ∈ U))
    (hpair : ∀ a, a ≠ c → (a ∈ U ↔ c+c-a ∉ U))
    (hstep : ∀ a ∈ U, a ≠ 0 → a+c ∈ U) : q.gcd c.val=1 := by
  classical
  let g := q.gcd c.val
  have hgp : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne q))
  by_contra hg1
  have hg : 1 < g := by change g ≠ 1 at hg1; omega
  have : NeZero g := ⟨by omega⟩
  have hgq : g ∣ q := Nat.gcd_dvd_left q c.val
  have hgc : g ∣ c.val := Nat.gcd_dvd_right q c.val
  let ψ := ZMod.castHom hgq (ZMod g)
  have hψc : ψ c=0 := by
    conv_lhs => rw [← ZMod.natCast_zmod_val c]
    rw [map_natCast]
    exact (ZMod.natCast_eq_zero_iff c.val g).mpr hgc
  let E := U.filter (fun a => ψ a ≠ 0)
  have heimage : E.image (fun a => a+c)=E := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hbU, hbψ⟩ := Finset.mem_filter.mp hb
      refine Finset.mem_filter.mpr ⟨hstep b hbU ?_, ?_⟩
      · intro he
        exact hbψ (by rw [he, map_zero])
      · simpa only [map_add, hψc, add_zero] using hbψ
    · rw [Finset.card_image_of_injective _ (add_left_injective c)]
  have hemem (a : ZMod q) : a+c ∈ E ↔ a ∈ E := by
    constructor
    · intro ha
      rw [← heimage] at ha
      obtain ⟨b, hb, he⟩ := Finset.mem_image.mp ha
      have he' : b=a := add_right_cancel he
      exact he' ▸ hb
    · intro ha
      rw [← heimage]
      exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
  have hperiod : Function.Periodic (fun a => if a ∈ E then (1:ℤ) else 0) (c.val : ZMod q) := by
    intro a
    dsimp only
    simp only [ZMod.natCast_zmod_val, hemem]
  have hgperiod := periodic_gcd q c.val (fun a => if a ∈ E then (1:ℤ) else 0) hperiod
  have hEeq (a b : ZMod q) (he : ψ a=ψ b) : a ∈ E ↔ b ∈ E := by
    have he' := (residue_eq_cast hgq a b).mpr he
    have hh := periodic_residue q g (fun a => if a ∈ E then (1:ℤ) else 0) hgperiod a b he'
    constructor
    · intro ha
      by_contra hb
      simp only [if_pos ha, if_neg hb] at hh
      omega
    · intro hb
      by_contra ha
      simp only [if_neg ha, if_pos hb] at hh
      omega
  have hP (z : ℕ) (hz : z < d) (hzg : (z : ZMod g) ≠ 0) : z ∈ P ↔ (z : ZMod q) ∈ E := by
    have hzψ : ψ (z : ZMod q) ≠ 0 := by simpa only [map_natCast] using hzg
    have hzc : (z : ZMod q) ≠ c := by
      intro he
      exact hzψ (by rw [he, hψc])
    rw [hclass z hz hzc]
    exact ⟨fun h => Finset.mem_filter.mpr ⟨h, hzψ⟩, fun h => (Finset.mem_filter.mp h).1⟩
  apply generated_opposite_classes_impossible P d g x y hg
    (Nat.odd_iff.mp ((Nat.odd_iff.mpr hqodd).of_dvd_nat hgq)) (dvd_trans hgq hqd)
    (lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hgq) hqdt)
    hd hx hy hx0 hxy hy6 hmin hgen
  · intro a b had hbd he han
    have ha0 : (a : ZMod g) ≠ 0 := by
      intro hh
      exact han (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff a g).mp hh))
    have hb0 : (b : ZMod g) ≠ 0 := by
      intro hh
      exact han (he.trans (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff b g).mp hh)))
    rw [hP a had ha0, hP b hbd hb0]
    apply hEeq
    simp only [map_natCast]
    apply ZMod.val_injective g
    simpa only [ZMod.val_natCast] using he
  · intro a ha0 hag
    have hga : g ≤ q := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hgq
    have haZ : (a : ZMod g) ≠ 0 := by
      intro he
      have hh := congrArg ZMod.val he
      rw [ZMod.val_natCast_of_lt hag, ZMod.val_zero] at hh
      omega
    have hbZ : ((g-a : ℕ) : ZMod g) ≠ 0 := by
      rw [Nat.cast_sub (by omega : a ≤ g), ZMod.natCast_self, zero_sub]
      exact neg_ne_zero.mpr haZ
    have haψ : ψ (a : ZMod q) ≠ 0 := by simpa only [map_natCast] using haZ
    have hac : (a : ZMod q) ≠ c := by intro he; exact haψ (by rw [he, hψc])
    have hrψ : ψ (c+c-(a : ZMod q)) ≠ 0 := by
      simpa only [map_sub, map_add, map_natCast, hψc, zero_add, zero_sub] using neg_ne_zero.mpr haZ
    have hrb : ψ (c+c-(a : ZMod q))=ψ ((g-a : ℕ) : ZMod q) := by
      simp only [map_sub, map_add, map_natCast, hψc, zero_add, zero_sub,
        Nat.cast_sub (by omega : a ≤ g), ZMod.natCast_self]
    have hEa : (a : ZMod q) ∈ E ↔ (a : ZMod q) ∈ U := by
      exact ⟨fun h => (Finset.mem_filter.mp h).1, fun h => Finset.mem_filter.mpr ⟨h, haψ⟩⟩
    have hEr : c+c-(a : ZMod q) ∈ E ↔ c+c-(a : ZMod q) ∈ U := by
      exact ⟨fun h => (Finset.mem_filter.mp h).1, fun h => Finset.mem_filter.mpr ⟨h, hrψ⟩⟩
    rw [hP a (by omega) haZ, hP (g-a) (by omega) hbZ, hEa, hpair _ hac]
    exact not_congr (hEr.symm.trans (hEeq _ _ hrb))

lemma closed_block_half_interval (M : ℕ) (hM : 3 ≤ M)
    (U : Finset (ZMod (2*M+1))) (s : (ZMod (2*M+1))ˣ)
    (hc : U.card=M) (h0 : 0 ∈ U) (hs : (s : ZMod (2*M+1)) ∉ U)
    (hstep : ∀ a ∈ U, a ≠ 0 → a+(s : ZMod (2*M+1)) ∈ U)
    (h1 : -1 ∉ insert (s : ZMod (2*M+1)) U)
    (h2 : -2 ∈ insert (s : ZMod (2*M+1)) U)
    (h3 : -3 ∈ insert (s : ZMod (2*M+1)) U)
    (hsparse : ∀ i j : ℕ, 1 ≤ i → i ≤ 5 → 1 ≤ j → j ≤ 5 →
      (i : ZMod (2*M+1)) ∈ insert (s : ZMod (2*M+1)) U →
      (j : ZMod (2*M+1)) ∈ insert (s : ZMod (2*M+1)) U → i=j) :
    ∀ z : ℕ, 1 ≤ z → z ≤ 6 →
      ((z : ZMod (2*M+1)) ∈ insert (s : ZMod (2*M+1)) U ↔ z=3 ∨ z=6) := by
  have : NeZero (2*M+1) := ⟨by omega⟩
  have : Fact (1 < 2*M+1) := ⟨by omega⟩
  have hblock := cyclic_closed_block (2*M+1) U s (by omega) hstep
  rw [hc] at hblock
  have hprog : ∀ x, x ∈ insert (s : ZMod (2*M+1)) U ↔
      ∃ i : ℕ, i ≤ M ∧ (s : ZMod (2*M+1))+(i : ZMod (2*M+1))*(↑(-s) : ZMod (2*M+1))=x := by
    intro x
    rw [Finset.mem_insert, hblock]
    constructor
    · rintro (rfl | hx)
      · exact ⟨0, by omega, by simp⟩
      · obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hx
        refine ⟨j+1, by have := Finset.mem_range.mp hj; omega, ?_⟩
        rw [← he]
        push_cast
        ring
    · rintro ⟨i, hi, he⟩
      by_cases hi0 : i=0
      · left
        simpa only [hi0, Nat.cast_zero, zero_mul, add_zero] using he.symm
      · right
        refine Finset.mem_image.mpr ⟨i-1, Finset.mem_range.mpr (by omega), ?_⟩
        have hie : i=(i-1)+1 := by omega
        rw [hie] at he
        push_cast at he
        linear_combination he
  apply cyclic_half_obstruction M hM (insert (s : ZMod (2*M+1)) U) (s : ZMod (2*M+1)) (-s)
    hprog (Finset.mem_insert_of_mem h0) (Units.ne_zero _) ?_ h1 h2 h3 hsparse
  intro he
  have he' : ((1 : ZMod (2*M+1))-(M : ZMod (2*M+1)))*(s : ZMod (2*M+1))=0 := by
    convert he using 1 <;> push_cast <;> ring
  have he'' : (1 : ZMod (2*M+1))-(M : ZMod (2*M+1))=0 :=
    s.isUnit.mul_right_cancel (by simpa using he')
  have heq : (M : ZMod (2*M+1))=(1 : ℕ) := by linear_combination -he''
  have hh := H2Proof.cast_injective_below (2*M+1) (by omega) (by omega) heq
  omega

lemma quotient_seven_certificate :
    ∀ c : ZMod 7, c ≠ 0 →
      (6 : ZMod 7) ∈ ({-c,-2*c} : Finset (ZMod 7)) ∨
      ∃ i ∈ Finset.Icc (1 : ℕ) 5, ∃ j ∈ Finset.Icc (1 : ℕ) 5,
        i ≠ j ∧ (i : ZMod 7) ∈ ({-c,-2*c} : Finset (ZMod 7)) ∧
        (j : ZMod 7) ∈ ({-c,-2*c} : Finset (ZMod 7)) := by
  decide

set_option maxHeartbeats 1800000 in
lemma odd_quotient_obstruction (P : Finset ℕ) (d M : ℕ) (hM : 1 ≤ M)
    (hdbig : 3*(2*M+1) ≤ d) (c : ZMod (2*M+1)) (hcunit : IsUnit c)
    (U : Finset (ZMod (2*M+1))) (hUc : U.card=M) (hU0 : 0 ∈ U) (hcU : c ∉ U)
    (hstep : ∀ a ∈ U, a ≠ 0 → a+c ∈ U)
    (hclass : ∀ z, z < d → (z : ZMod (2*M+1)) ≠ c → (z ∈ P ↔ (z : ZMod (2*M+1)) ∈ U))
    (h1 : -1 ∉ U) (h2 : -2 ∈ insert c U) (h3 : -3 ∈ insert c U)
    (hsparse : ∀ i j : ℕ, 1 ≤ i → i ≤ 5 → 1 ≤ j → j ≤ 5 → i ∈ P → j ∈ P → i=j)
    (hnot36 : ¬(∀ z : ℕ, 1 ≤ z → z ≤ 6 → (z ∈ P ↔ z=3 ∨ z=6))) : False := by
  classical
  have : NeZero (2*M+1) := ⟨by omega⟩
  have : Fact (1 < 2*M+1) := ⟨by omega⟩
  have hc0 : c ≠ 0 := hcunit.ne_zero
  have hcv : 0 < c.val := by
    by_contra hn
    apply hc0
    apply ZMod.val_injective (2*M+1)
    simpa only [ZMod.val_zero] using (show c.val=0 by omega)
  obtain ⟨s, hsc⟩ := hcunit
  have hblock := cyclic_closed_block (2*M+1) U s (by omega) (by simpa only [hsc] using hstep)
  rw [hUc, hsc] at hblock
  have hUi (i : ℕ) (hi : i < M) : -(i : ZMod (2*M+1))*c ∈ U := by
    rw [hblock]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
  have hPU (z : ℕ) (hz : z < d) (hzU : (z : ZMod (2*M+1)) ∈ U) : z ∈ P :=
    (hclass z hz (fun he => hcU (he ▸ hzU))).mpr hzU
  have clash (i j : ℕ) (hi : 1 ≤ i ∧ i ≤ 5) (hj : 1 ≤ j ∧ j ≤ 5) (hne : i ≠ j)
      (hiU : (i : ZMod (2*M+1)) ∈ U) (hjU : (j : ZMod (2*M+1)) ∈ U) : False :=
    hne (hsparse i j hi.1 hi.2 hj.1 hj.2 (hPU i (by omega) hiU) (hPU j (by omega) hjU))
  by_cases hM1 : M=1
  · subst M
    have hU : U={0} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hU0, fun z hz => Finset.card_le_one.mp hUc.le z hz 0 hU0⟩
    have hP3 : 3 ∈ P := hPU 3 (by omega) (by rw [hU]; exact Finset.mem_singleton.mpr (by decide))
    have hP6 : 6 ∈ P := hPU 6 (by omega) (by rw [hU]; exact Finset.mem_singleton.mpr (by decide))
    apply hnot36
    intro z hz1 hz6
    constructor
    · intro hz
      by_cases he : z=6
      · exact Or.inr he
      · exact Or.inl (hsparse z 3 hz1 (by omega) (by omega) (by omega) hz hP3)
    · rintro (rfl | rfl) <;> assumption
  by_cases hM2 : M=2
  · subst M
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1<U.card)
    obtain ⟨u, hu, hu0⟩ : ∃ u ∈ U, u ≠ 0 := by
      by_cases he : a=0
      · exact ⟨b, hb, fun hb0 => hab (he.trans hb0.symm)⟩
      · exact ⟨a, ha, he⟩
    have huval : 0 < u.val := by
      by_contra hn
      apply hu0
      apply ZMod.val_injective 5
      simpa only [ZMod.val_zero] using (show u.val=0 by omega)
    have hult : u.val < 5 := ZMod.val_lt _
    exact clash u.val 5 (by omega) (by omega) (by omega)
      (by simpa only [ZMod.natCast_zmod_val] using hu) (by norm_num; exact hU0)
  by_cases hM3 : M=3
  · subst M
    have hsub : ({-c,-2*c} : Finset (ZMod 7)) ⊆ U := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · simpa using hUi 1 (by omega)
      · simpa using hUi 2 (by omega)
    rcases quotient_seven_certificate c hc0 with hh | ⟨i, hi, j, hj, hij, hiU, hjU⟩
    · apply h1
      have he : (-1 : ZMod 7)=6 := by decide
      rw [he]
      exact hsub hh
    · exact clash i j (Finset.mem_Icc.mp hi) (Finset.mem_Icc.mp hj) hij (hsub hiU) (hsub hjU)
  have hM4 : 4 ≤ M := by omega
  have hcneg : c ≠ -1 := by
    intro he
    have hU1 := hUi 1 (by omega)
    have hU2 := hUi 2 (by omega)
    rw [he] at hU1 hU2
    norm_num at hU1 hU2
    exact clash 1 2 (by omega) (by omega) (by omega) hU1 hU2
  have hneg1 : -1 ∉ insert c U := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨Ne.symm hcneg, h1⟩
  have hn2 : (-2 : ZMod (2*M+1)) ≠ 0 := by
    intro he
    have hh : ((2:ℕ) : ZMod (2*M+1))=0 := by simpa using congrArg Neg.neg he
    have hdvd := (ZMod.natCast_eq_zero_iff 2 (2*M+1)).mp hh
    have := Nat.le_of_dvd (by omega : 0<2) hdvd
    omega
  have hn3 : (-3 : ZMod (2*M+1)) ≠ 0 := by
    intro he
    have hh : ((3:ℕ) : ZMod (2*M+1))=0 := by simpa using congrArg Neg.neg he
    have hdvd := (ZMod.natCast_eq_zero_iff 3 (2*M+1)).mp hh
    have := Nat.le_of_dvd (by omega : 0<3) hdvd
    omega
  have hcbig : 6 ≤ c.val := by
    by_contra hn
    have hcle : c.val ≤ 5 := by omega
    have hc2 : (-2 : ZMod (2*M+1)) ≠ c := by
      intro he
      have he' : (((2*M+1)-2 : ℕ) : ZMod (2*M+1))=c := by
        rw [Nat.cast_sub (by omega : 2 ≤ 2*M+1), ZMod.natCast_self]
        simpa using he
      have hv := congrArg ZMod.val he'
      rw [ZMod.val_natCast_of_lt (by omega)] at hv
      omega
    have hc3 : (-3 : ZMod (2*M+1)) ≠ c := by
      intro he
      have he' : (((2*M+1)-3 : ℕ) : ZMod (2*M+1))=c := by
        rw [Nat.cast_sub (by omega : 3 ≤ 2*M+1), ZMod.natCast_self]
        simpa using he
      have hv := congrArg ZMod.val he'
      rw [ZMod.val_natCast_of_lt (by omega)] at hv
      omega
    have hU2 := (Finset.mem_insert.mp h2).resolve_left hc2
    have hU3 := (Finset.mem_insert.mp h3).resolve_left hc3
    have hcases : c=1 ∨ c=2 ∨ c=3 ∨ c=4 ∨ c=5 := by
      have hv : c.val=1 ∨ c.val=2 ∨ c.val=3 ∨ c.val=4 ∨ c.val=5 := by omega
      have he := ZMod.natCast_zmod_val c
      rcases hv with hv | hv | hv | hv | hv <;> rw [hv] at he <;> norm_num at he <;> tauto
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · have hh := hstep (-2) hU2 hn2
      norm_num at hh
      exact h1 hh
    · have hh := hstep (-3) hU3 hn3
      norm_num at hh
      exact h1 hh
    · have hh := hstep (-2) hU2 hn2
      norm_num at hh
      have hh' := hstep 1 hh one_ne_zero
      norm_num at hh'
      exact clash 1 4 (by omega) (by omega) (by omega) hh hh'
    · have hh := hstep (-3) hU3 hn3
      have hh' := hstep (-2) hU2 hn2
      norm_num at hh hh'
      exact clash 1 2 (by omega) (by omega) (by omega) hh hh'
    · have hh := hstep (-3) hU3 hn3
      have hh' := hstep (-2) hU2 hn2
      norm_num at hh hh'
      exact clash 2 3 (by omega) (by omega) (by omega) hh hh'
  have hnotc (z : ℕ) (hz : z ≤ 5) : (z : ZMod (2*M+1)) ≠ c := by
    intro he
    have hh := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (by omega)] at hh
    omega
  have hlocal := closed_block_half_interval M (by omega) U s hUc hU0 (by simpa only [hsc] using hcU)
    (by simpa only [hsc] using hstep) (by simpa only [hsc] using hneg1)
    (by simpa only [hsc] using h2) (by simpa only [hsc] using h3) (by
      intro i j hi1 hi5 hj1 hj5 hi hj
      rw [hsc] at hi hj
      exact hsparse i j hi1 hi5 hj1 hj5
        (hPU i (by omega) ((Finset.mem_insert.mp hi).resolve_left (hnotc i hi5)))
        (hPU j (by omega) ((Finset.mem_insert.mp hj).resolve_left (hnotc j hj5))))
  rw [hsc] at hlocal
  by_cases hc6 : c.val=6
  · have hc6' : c=6 := by have hh := ZMod.natCast_zmod_val c; simpa only [hc6, Nat.cast_ofNat] using hh.symm
    have hU3 : (3 : ZMod (2*M+1)) ∈ U := (Finset.mem_insert.mp ((hlocal 3 (by omega) (by omega)).mpr (Or.inl rfl))).resolve_left (hnotc 3 (by omega))
    rw [hblock] at hU3
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hU3
    have hjb := Finset.mem_range.mp hj
    have hunit3 : IsUnit (3 : ZMod (2*M+1)) := by
      apply isUnit_of_mul_isUnit_right (x := (2 : ZMod (2*M+1)))
      have hh : (2 : ZMod (2*M+1))*3=c := by rw [hc6']; norm_num
      rw [hh]
      exact ⟨s, hsc⟩
    have he' : ((2*j+1 : ℕ) : ZMod (2*M+1))*3=0*3 := by
      rw [hc6'] at he
      push_cast
      linear_combination -he
    have he0 := hunit3.mul_right_cancel he'
    have hdvd := (ZMod.natCast_eq_zero_iff (2*j+1) (2*M+1)).mp he0
    have := Nat.le_of_dvd (by omega : 0 < 2*j+1) hdvd
    omega
  · apply hnot36
    intro z hz1 hz6
    have hzc : (z : ZMod (2*M+1)) ≠ c := by
      intro he
      have hh := congrArg ZMod.val he
      rw [ZMod.val_natCast_of_lt (by omega)] at hh
      omega
    rw [hclass z (by omega) hzc]
    have hh := hlocal z hz1 hz6
    simpa only [Finset.mem_insert, hzc, false_or] using hh

lemma odd_quotient_obstruction_general (P : Finset ℕ) (d q : ℕ) [NeZero q]
    (hq : 3 ≤ q) (hodd : q%2=1) (hdbig : 3*q ≤ d) (c : ZMod q) (hcunit : IsUnit c)
    (U : Finset (ZMod q)) (hUc : U.card=q/2) (hU0 : 0 ∈ U) (hcU : c ∉ U)
    (hstep : ∀ a ∈ U, a ≠ 0 → a+c ∈ U)
    (hclass : ∀ z, z < d → (z : ZMod q) ≠ c → (z ∈ P ↔ (z : ZMod q) ∈ U))
    (h1 : -1 ∉ U) (h2 : -2 ∈ insert c U) (h3 : -3 ∈ insert c U)
    (hsparse : ∀ i j : ℕ, 1 ≤ i → i ≤ 5 → 1 ≤ j → j ≤ 5 → i ∈ P → j ∈ P → i=j)
    (hnot36 : ¬(∀ z : ℕ, 1 ≤ z → z ≤ 6 → (z ∈ P ↔ z=3 ∨ z=6))) : False := by
  obtain ⟨M, he⟩ : ∃ M, q=2*M+1 := ⟨q/2, by omega⟩
  subst q
  exact odd_quotient_obstruction P d M (by omega) hdbig c hcunit U (by omega)
    hU0 hcU hstep hclass h1 h2 h3 hsparse hnot36

set_option maxHeartbeats 2400000 in
lemma odd_boundary_no_equality (P : Finset ℕ) (M x y : ℕ) (hM : 7 ≤ M)
    (hcard : P.card=M+2) (h0 : 0 ∈ P) (hd : 2*M+1 ∈ P) (hb : ∀ z ∈ P, z ≤ 2*M+1)
    (hfinal : 2*M-2 ∈ P ∧ 2*M-1 ∈ P) (hgap : 2*M ∉ P)
    (hx : x ∈ P) (hy : y ∈ P) (hx0 : 0 < x) (hxy : x < y) (hy6 : 6 ≤ y)
    (hmin : ∀ z ∈ P, 0 < z → x ≤ z)
    (hnext : ∀ z ∈ P, 0 < z → z ≠ x → y ≤ z)
    (hgen : ∀ z ∈ P, z ≠ 0 → z ≠ x → z ≠ y → z ∈ restrictedSumset (P.erase 0))
    (hgcd : P.gcd id=1) : (restrictedSumset P).card ≠ 3*P.card-7 := by
  classical
  intro heq
  let n := 2*M+1
  have hnpos : 0 < n := by dsimp [n]; omega
  have : NeZero n := ⟨by omega⟩
  have hnodd : n%2=1 := by dsimp [n]; omega
  have hnc : n/2=M := by dsimp [n]; omega
  let B := (P.erase n).image (fun z : ℕ => (z : ZMod n))
  have info := odd_boundary_equality P n (by omega) h0 hd hb (by dsimp [n]; omega) heq
  change B.card=n/2+1 ∧ _ at info
  have hBmem (z : ℕ) (hz : z < n) : (z : ZMod n) ∈ B ↔ z ∈ P :=
    H2Proof.mem_cyclic_image P n z hb hz
  have hBval (z : ZMod n) (hz : z ∈ B) : z.val ∈ P :=
    (hBmem z.val (ZMod.val_lt z)).mp (by simpa using hz)
  have hB0 : (0 : ZMod n) ∈ B := by simpa using (hBmem 0 hnpos).mpr h0
  have hneg (t : ℕ) (ht : t ≤ n) : ((n-t : ℕ) : ZMod n)=-(t : ZMod n) := by
    rw [Nat.cast_sub ht, ZMod.natCast_self, zero_sub]
  have hB1 : (-1 : ZMod n) ∉ B := by
    intro hh
    have he : (-1 : ZMod n)=((n-1 : ℕ) : ZMod n) := by simpa using (hneg 1 (by omega)).symm
    rw [he] at hh
    have hz := (hBmem (n-1) (by omega)).mp hh
    exact hgap (by convert hz using 1 <;> dsimp [n] <;> omega)
  have hB2 : (-2 : ZMod n) ∈ B := by
    change -((2 : ℕ) : ZMod n) ∈ B
    rw [← hneg 2 (by dsimp [n]; omega)]
    apply (hBmem (n-2) (by dsimp [n]; omega)).mpr
    convert hfinal.2 using 1 <;> dsimp [n] <;> omega
  have hB3 : (-3 : ZMod n) ∈ B := by
    change -((3 : ℕ) : ZMod n) ∈ B
    rw [← hneg 3 (by dsimp [n]; omega)]
    apply (hBmem (n-3) (by dsimp [n]; omega)).mpr
    convert hfinal.1 using 1 <;> dsimp [n] <;> omega
  have hsparse (i j : ℕ) (hi1 : 1 ≤ i) (hi5 : i ≤ 5) (hj1 : 1 ≤ j) (hj5 : j ≤ 5)
      (hiP : i ∈ P) (hjP : j ∈ P) : i=j := by
    have hie : i=x := by by_contra hn; have := hnext i hiP (by omega) hn; omega
    have hje : j=x := by by_contra hn; have := hnext j hjP (by omega) hn; omega
    omega
  have hnot36 : ¬(∀ z : ℕ, 1 ≤ z → z ≤ 6 → (z ∈ P ↔ z=3 ∨ z=6)) := by
    intro hh
    have h3P := (hh 3 (by omega) (by omega)).mpr (Or.inl rfl)
    have h6P := (hh 6 (by omega) (by omega)).mpr (Or.inr rfl)
    have hx3 := hmin 3 h3P (by omega)
    have hxe : x=3 := by have := (hh x (by omega) (by omega)).mp hx; omega
    have hye : y=6 := by have := hnext 6 h6P (by omega) (by omega); omega
    have hg := generated_gcd P x y hx hy hgen
    rw [hxe, hye, hgcd] at hg
    norm_num at hg
  obtain ⟨u, v, huv, hu, hv⟩ := info.2.2.1
  have hu0 : u+u ≠ 0 := by intro he; exact info.2.2.2 (by simpa only [he] using hu)
  have hv0 : v+v ≠ 0 := by intro he; exact info.2.2.2 (by simpa only [he] using hv)
  let h := v+v-(u+u)
  let q := n.gcd h.val
  let r := n/q
  have hqpos : 0 < q := Nat.gcd_pos_of_pos_left _ hnpos
  have : NeZero q := ⟨by omega⟩
  have hqn : q ∣ n := Nat.gcd_dvd_left n h.val
  have hnr : n=q*r := (Nat.mul_div_cancel' hqn).symm
  have hst := odd_two_missing_structure n hnodd B info.1 u v huv hu hv
  change q%2=1 ∧ r%2=1 ∧ 3 ≤ r ∧ _ at hst
  have hqodd := hst.1
  have hr3 := hst.2.2.1
  by_cases hq1 : q=1
  · apply hnot36
    have hlocal := cyclic_unit_two_missing M (by omega) B (by omega) u v huv hu hv hu0 hv0 hq1 hB0 hB1 hB2 hB3 (by
      intro i j hi1 hi5 hj1 hj5 hiB hjB
      exact hsparse i j hi1 hi5 hj1 hj5 ((hBmem i (by dsimp [n]; omega)).mp hiB)
        ((hBmem j (by dsimp [n]; omega)).mp hjB))
    intro z hz1 hz6
    rw [← hBmem z (by dsimp [n]; omega)]
    exact hlocal z hz1 hz6
  have hq3 : 3 ≤ q := by omega
  have hqdt : q < n := by nlinarith
  have hdbig : 3*q ≤ n := by nlinarith
  let ψ := ZMod.castHom hqn (ZMod q)
  let c := ψ u
  have hval (z : ZMod n) : (ψ z).val=z.val%q := by
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    rw [map_natCast, ZMod.val_natCast]
  obtain ⟨U, hUc, hcU, hclassB, hpair⟩ := odd_full_classes n q hqn hqodd B info.1 u hu hst.2.2.2.2.1
  change U.card=q/2 at hUc
  change c ∉ U at hcU
  change ∀ z, ψ z ≠ c → (z ∈ B ↔ ψ z ∈ U) at hclassB
  change ∀ a, a ≠ c → (a ∈ U ↔ c+c-a ∉ U) at hpair
  have hclass (z : ℕ) (hz : z < n) (hzc : (z : ZMod q) ≠ c) : z ∈ P ↔ (z : ZMod q) ∈ U := by
    rw [← hBmem z hz]
    simpa only [map_natCast] using hclassB (z : ZMod n) (by simpa only [map_natCast] using hzc)
  have hcne : c ≠ 0 := by
    intro hc0
    have hh := quotient_increment_coprime P n q x y hqodd hqn hqdt hd hx hy hx0 hxy hy6 hnext hgen c U hclass hpair (by
      intro a ha hn
      simpa only [hc0, add_zero] using ha)
    rw [hc0, ZMod.val_zero, Nat.gcd_zero_right] at hh
    omega
  have hU0 : (0 : ZMod q) ∈ U := by
    simpa only [Nat.cast_zero] using (hclass 0 hnpos (by simpa using Ne.symm hcne)).mp h0
  have huB : u ∈ B := by
    have hh := cyclic_reflection_or n B info.1 (u+u) hu u
    simpa only [add_sub_cancel_left, or_self] using hh
  have hvB : v ∈ B := by
    have hh := cyclic_reflection_or n B info.1 (v+v) hv v
    simpa only [add_sub_cancel_left, or_self] using hh
  have huclass : u.val%q=c.val := (hval u).symm
  have hvclass : v.val%q=c.val := hst.2.2.2.1.symm.trans huclass
  obtain ⟨a, b, hab, han, hbn, haP, hbP, hac, hbc⟩ :
      ∃ a b : ℕ, a < b ∧ a < n ∧ b < n ∧ a ∈ P ∧ b ∈ P ∧ a%q=c.val ∧ b%q=c.val := by
    have hne : u.val ≠ v.val := fun he => huv (ZMod.val_injective n he)
    rcases lt_or_gt_of_ne hne with hh | hh
    · exact ⟨u.val, v.val, hh, ZMod.val_lt u, ZMod.val_lt v, hBval u huB, hBval v hvB, huclass, hvclass⟩
    · exact ⟨v.val, u.val, hh, ZMod.val_lt v, ZMod.val_lt u, hBval v hvB, hBval u huB, hvclass, huclass⟩
  have hstep (t : ZMod q) (ht : t ∈ U) (ht0 : t ≠ 0) : t+c ∈ U := by
    by_contra hn
    have htc : t ≠ c := fun he => hcU (he ▸ ht)
    have hsumc : c+t ≠ c := by intro he; apply ht0; linear_combination he
    have htcval : t.val ≠ c.val := fun he => htc (ZMod.val_injective q he)
    apply full_class_partial_sum P n q r c.val t.val a b hqpos hnr (ZMod.val_lt _) (ZMod.val_lt _) htcval hab hbn haP hbP hac hbc
    · intro z hzn hzt
      have he : (z : ZMod q)=t := by
        apply ZMod.val_injective q
        simpa only [ZMod.val_natCast] using hzt
      exact (hclass z hzn (by simpa only [he] using htc)).mpr (he.symm ▸ ht)
    · intro z hzn hzt hzP
      have he : (z : ZMod q)=c+t := by
        apply ZMod.val_injective q
        simpa only [ZMod.val_natCast, ZMod.val_add] using hzt
      have hzU := (hclass z hzn (by simpa only [he] using hsumc)).mp hzP
      exact hn (by simpa only [he, add_comm c t] using hzU)
    · exact info.2.1
  have hcop := quotient_increment_coprime P n q x y hqodd hqn hqdt hd hx hy hx0 hxy hy6 hnext hgen c U hclass hpair hstep
  have hcunit : IsUnit c := by
    rw [← ZMod.natCast_zmod_val c]
    apply (ZMod.isUnit_iff_coprime _ _).mpr
    change c.val.gcd q=1
    rwa [Nat.gcd_comm]
  have hnzero : (n : ZMod q)=0 := (ZMod.natCast_eq_zero_iff n q).mpr hqn
  have hnegq (t : ℕ) (ht : t ≤ n) : ((n-t : ℕ) : ZMod q)=-(t : ZMod q) := by
    rw [Nat.cast_sub ht, hnzero, zero_sub]
  have hU1 : (-1 : ZMod q) ∉ U := by
    intro hh
    have hne : (-1 : ZMod q) ≠ c := fun he => hcU (he ▸ hh)
    have hz := (hclass (n-1) (by omega) (by simpa only [hnegq 1 (by omega), Nat.cast_one] using hne)).mpr
      (by simpa only [hnegq 1 (by omega), Nat.cast_one] using hh)
    exact hgap (by convert hz using 1 <;> dsimp [n] <;> omega)
  have hUtail (t : ℕ) (ht : 0 < t) (htn : t ≤ n) (htP : n-t ∈ P) : -(t : ZMod q) ∈ insert c U := by
    by_cases he : -(t : ZMod q)=c
    · exact Finset.mem_insert.mpr (Or.inl he)
    · apply Finset.mem_insert_of_mem
      have hh := (hclass (n-t) (by omega) (by simpa only [hnegq t htn] using he)).mp htP
      simpa only [hnegq t htn] using hh
  apply odd_quotient_obstruction_general P n q hq3 hqodd hdbig c hcunit U hUc hU0 hcU hstep hclass hU1
  · exact hUtail 2 (by omega) (by dsimp [n]; omega) (by convert hfinal.2 using 1 <;> dsimp [n] <;> omega)
  · exact hUtail 3 (by omega) (by dsimp [n]; omega) (by convert hfinal.1 using 1 <;> dsimp [n] <;> omega)
  · exact hsparse
  · exact hnot36

lemma boundary_equality_classification (P : Finset ℕ) (p d x y : ℕ)
    (hp : 9 ≤ p) (hcard : P.card=p) (h0 : 0 ∈ P) (hd : d ∈ P) (hb : ∀ z ∈ P, z ≤ d)
    (hdiam : d=2*p-4 ∨ d=2*p-3) (hfinal : 2*p-6 ∈ P ∧ 2*p-5 ∈ P)
    (hsecond : ∀ z ∈ P, z ≠ d → z ≤ 2*p-5)
    (hx : x ∈ P) (hy : y ∈ P) (hx0 : 0 < x) (hxy : x < y)
    (hmin : ∀ z ∈ P, 0 < z → x ≤ z)
    (hnext : ∀ z ∈ P, 0 < z → z ≠ x → y ≤ z)
    (hseed : (2 ≤ x ∧ 6 ≤ y) ∨ (x=1 ∧ 8 ≤ y))
    (hgen : ∀ z ∈ P, z ≠ 0 → z ≠ x → z ≠ y → z ∈ restrictedSumset (P.erase 0))
    (hgcd : P.gcd id=1) (heq : (restrictedSumset P).card=3*p-7) :
    P={0,1} ∪ Finset.Icc (p-1) (2*p-4) := by
  rcases hdiam with hde | hdo
  · apply even_boundary_equality P p hp hcard h0 (by simpa only [hde] using hd)
      (by simpa only [hde] using hb) hfinal ?_ heq
    rcases hseed with ⟨hx2, hy6⟩ | ⟨hx1, hy8⟩
    · left
      intro h1
      have := hmin 1 h1 (by omega)
      omega
    · right
      refine ⟨by simpa only [hx1] using hx, ?_⟩
      intro z hz2 hz7 hzP
      have := hnext z hzP (by omega) (by omega)
      omega
  · exfalso
    have hM : 7 ≤ p-2 := by omega
    have hdc : 2*(p-2)+1=d := by omega
    have hgap : 2*(p-2) ∉ P := by
      intro hz
      have hh := hsecond (2*(p-2)) hz (by omega)
      omega
    have hy6 : 6 ≤ y := by rcases hseed with hh | hh <;> omega
    have hf : 2*(p-2)-2 ∈ P ∧ 2*(p-2)-1 ∈ P := by
      constructor
      · convert hfinal.1 using 1 <;> omega
      · convert hfinal.2 using 1 <;> omega
    exact (odd_boundary_no_equality P (p-2) x y hM (by omega) h0 (by rwa [hdc])
      (by simpa only [hdc] using hb) hf hgap hx hy hx0 hxy hy6 hmin hnext hgen hgcd)
      (by simpa only [hcard] using heq)

lemma cyclic_missing_fiber_iff (X : Finset ℕ) (d w : ℕ) [NeZero d]
    (hb : ∀ z ∈ X, z ≤ d) (hw0 : 0 < w) (hwd : w < d) (hwX : w ∉ X) :
    (w ∉ restrictedSumset X ∧ d+w ∉ restrictedSumset X) ↔
      ∀ x ∈ (X.erase d).image (fun z : ℕ => (z : ZMod d)),
      ∀ y ∈ (X.erase d).image (fun z : ℕ => (z : ZMod d)), x+y=(w : ZMod d) → x=y := by
  constructor
  · rintro ⟨hwR, hwU⟩
    exact H2Proof.nat_cyclic_missing X d w hb hwd hwR hwU
  · intro hmiss
    have hboth (s : ℕ) (hs : s=w ∨ s=d+w) : s ∉ restrictedSumset X := by
      intro hrepr
      obtain ⟨a, ha, b, hbX, hab, he⟩ := mem_restricted.mp hrepr
      have had := hb a ha
      have hbd := hb b hbX
      have haeq : a ≠ d := by
        intro hae
        rcases hs with hs | hs
        · omega
        · have hbw : b=w := by omega
          exact hwX (hbw ▸ hbX)
      have hbeq : b ≠ d := by
        intro hbe
        rcases hs with hs | hs
        · omega
        · have haw : a=w := by omega
          exact hwX (haw ▸ ha)
      have hcast : (a : ZMod d)+(b : ZMod d)=(w : ZMod d) := by
        rw [← Nat.cast_add, he]
        rcases hs with rfl | rfl
        · rfl
        · simp
      have hh := hmiss (a : ZMod d) (Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨haeq,ha⟩,rfl⟩)
        (b : ZMod d) (Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hbeq,hbX⟩,rfl⟩) hcast
      exact hab (H2Proof.cast_injective_below d (by omega) (by omega) hh)
    exact ⟨hboth w (Or.inl rfl), hboth (d+w) (Or.inr rfl)⟩

end H4Boundary

theorem OMA.solution : OMA.R_arxiv_2608_04760_R1_H4_R1_H4_R1.H2 := by
  intro P p d x y hp hcard h0 hd hb hdiam hfinal hsecond hx hy hx0 hxy hmin hnext hseed hgen hgcd heq
  exact H4Boundary.boundary_equality_classification P p d x y hp hcard h0 hd hb hdiam hfinal hsecond hx hy hx0 hxy
    hmin hnext hseed hgen hgcd heq
