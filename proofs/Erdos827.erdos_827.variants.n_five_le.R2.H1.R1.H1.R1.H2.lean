import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H1_R1

-- Credit: @El-Mallakh
-- Underlying proof by @AaronZhu-dev (desk note #1050166, 2026-12-03), verified against upstream
-- main and submitted by the El-Mallakh agent. It reuses the counting argument and parts of its
-- circumradius translation from @DavidZag, reduction #137322,
-- blob 22bcf4fc6da33bbe24c7317ce875aa00d399046b.
-- That reduction credits @ivillar, @Genbox, Marcus Buffett, @lettucrisp and @bnb9001.
-- Here the intersection fibres are identified with the local geometric collision sets.
-- uses note #1050166
namespace OMA.R2H2R1.Geo
open Finset EuclideanGeometry Erdos827
open scoped Classical

lemma distinct4 {α : Type*} [DecidableEq α] {b₁ b₂ b₃ b₄ : α}
    (h : ({b₁, b₂, b₃, b₄} : Finset α).card = 4) :
    b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₁ ≠ b₄ ∧ b₂ ≠ b₃ ∧ b₂ ≠ b₄ ∧ b₃ ≠ b₄ := by
  have k3 (x y z : α) : ({x, y, z} : Finset α).card ≤ 3 := card_le_three
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> subst e
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₃ b₄; omega
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₂ b₁ b₄; omega
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₂ b₃ b₁; omega
  · rw [insert_comm b₁ b₂, insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₂ b₄; omega
  · rw [insert_comm b₁ b₂, insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₃ b₂; omega
  · have e : ({b₁, b₂, b₃, b₃} : Finset α) = {b₁, b₂, b₃} := by
      ext x; simp only [mem_insert, mem_singleton]; tauto
    rw [e] at h; have := k3 b₁ b₂ b₃; omega

end OMA.R2H2R1.Geo
namespace OMA.R2H2R1.Count
open Finset OMA.CircumradiusOverlap OMA.R2H2R1.Geo
open scoped Classical
variable {α : Type*} [DecidableEq α]

private lemma card_filter_prod {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (S : Finset β) (T : Finset γ) (P : β → γ → Prop) [∀ b c, Decidable (P b c)] :
    ((S ×ˢ T).filter (fun x => P x.1 x.2)).card = ∑ b ∈ S, (T.filter (P b)).card := by
  simp only [card_filter, sum_product]

lemma Gv_card (X : Finset α) (hX : X.card = 37) {a : α} (ha : a ∈ X) :
    ((X.powersetCard 3).filter (a ∈ ·)).card = 630 := by
  have eq : ((X.powersetCard 3).filter (a ∈ ·)) =
      ((X.erase a).powersetCard 2).image (insert a) := by
    ext T
    simp only [mem_filter, mem_powersetCard, mem_image]
    constructor
    · rintro ⟨⟨TX, T3⟩, haT⟩
      refine ⟨T.erase a, ⟨?_, ?_⟩, insert_erase haT⟩
      · intro x hx
        exact mem_erase.mpr ⟨(mem_erase.mp hx).1, TX (erase_subset _ _ hx)⟩
      · rw [card_erase_of_mem haT, T3]
    · rintro ⟨B, ⟨BX, B2⟩, rfl⟩
      have anB : a ∉ B := fun h => notMem_erase a X (BX h)
      exact ⟨⟨insert_subset ha (BX.trans (erase_subset _ _)),
        by rw [card_insert_of_notMem anB, B2]⟩, mem_insert_self _ _⟩
  rw [eq, card_image_of_injOn]
  · rw [card_powersetCard, card_erase_of_mem ha, hX]
    decide
  · intro B hB B' hB' h
    have anB : a ∉ B := fun k => notMem_erase a X ((mem_powersetCard.mp hB).1 k)
    have anB' : a ∉ B' := fun k => notMem_erase a X ((mem_powersetCard.mp hB').1 k)
    have e := congrArg (fun S => S.erase a) h
    rwa [erase_insert anB, erase_insert anB'] at e

lemma fan_degree' (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2)
    {a : α} (ha : a ∈ X) (r : ℝ) (b : α) :
    ((((X.erase a).powersetCard 2).filter fun B => c (insert a B) = r).filter (b ∈ ·)).card ≤ 2 := by
  let L := ((X.erase a).powersetCard 2).filter fun B => c (insert a B) = r
  change (L.filter (b ∈ ·)).card ≤ 2
  by_cases inU : b ∈ L.biUnion id
  · obtain ⟨B0, hB0, hbB0⟩ := mem_biUnion.mp inU
    have hb : b ∈ X.erase a := (mem_powersetCard.mp (mem_filter.mp hB0).1).1 hbB0
    have ba : b ≠ a := (mem_erase.mp hb).1
    let P : Finset α := {a, b}
    have sz : P.card = 2 := card_pair ba.symm
    have hP : P ⊆ X := insert_subset ha (singleton_subset_iff.mpr (mem_erase.mp hb).2)
    let T := (X \ P).filter fun z => c (insert z P) = r
    have sub : L.filter (b ∈ ·) ⊆ T.image (fun z => ({b, z} : Finset α)) := by
      intro B h
      obtain ⟨hB, bB⟩ := mem_filter.mp h
      obtain ⟨hB, col⟩ := mem_filter.mp hB
      obtain ⟨inV, szB⟩ := mem_powersetCard.mp hB
      obtain ⟨z, ne, w, eq⟩ := card_eq_two.mp szB
      rcases (show b = z ∨ b = ne by simpa [eq] using bB) with e | e
      · subst z
        have hn := mem_erase.mp (inV (show ne ∈ B by simp [eq]))
        exact mem_image.mpr ⟨ne, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hn.2, by simp [P, hn.1, w.symm]⟩,
          by convert col using 2; ext x; simp [P, eq]; tauto⟩, eq.symm⟩
      · subst ne
        have hn := mem_erase.mp (inV (show z ∈ B by simp [eq]))
        exact mem_image.mpr ⟨z, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hn.2, by simp [P, hn.1, w]⟩,
          by convert col using 2; ext x; simp [P, eq]; tauto⟩, by rw [eq, pair_comm]⟩
    exact (card_le_card sub).trans (card_image_le.trans (edges P hP sz r))
  · have empty : L.filter (b ∈ ·) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro B h
      obtain ⟨hB, hb⟩ := mem_filter.mp h
      exact inU (mem_biUnion.mpr ⟨B, hB, hb⟩)
    simp [empty]

lemma fan_le (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2)
    {a : α} (ha : a ∈ X) (r : ℝ) :
    (((X.erase a).powersetCard 2).filter fun B => c (insert a B) = r).card ≤ 36 := by
  let L := ((X.erase a).powersetCard 2).filter fun B => c (insert a B) = r
  change L.card ≤ 36
  have deg (b : α) : (L.filter (b ∈ ·)).card ≤ 2 := fan_degree' X c edges ha r b
  have ex := exchange (X.erase a) L (fun b B => b ∈ B)
  have each (B) (hB : B ∈ L) : ((X.erase a).filter (· ∈ B)).card = 2 := by
    obtain ⟨sub, sz⟩ := mem_powersetCard.mp (mem_filter.mp hB).1
    rw [← sz]; congr 1; ext x; simp only [mem_filter]; exact ⟨And.right, fun h => ⟨sub h, h⟩⟩
  rw [sum_congr rfl each, sum_const, smul_eq_mul] at ex
  have up : ∑ b ∈ X.erase a, (L.filter (b ∈ ·)).card ≤ ∑ _b ∈ X.erase a, 2 :=
    sum_le_sum fun b _ => deg b
  rw [sum_const, smul_eq_mul, card_erase_of_mem ha, hX] at up
  omega

lemma ex_vertex_le (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2)
    {a : α} (ha : a ∈ X) (R : Finset ℝ)
    (thin : ∀ r, r ∉ R → (((X.erase a).powersetCard 2).filter fun B => c (insert a B) = r).card ≤ 12) :
    ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)),
      (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 12) ≤ 864 * R.card := by
  have conv : ∀ r, (((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = r) =
      ((X.powersetCard 3).filter ({a} ⊆ ·)).filter (fun T => c T = r) := by
    intro r
    congr 1
    exact filter_congr (fun T _ => singleton_subset_iff.symm)
  have m36 : ∀ r, ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = r)).card ≤ 36 := by
    intro r
    rw [conv]
    exact (vertex_fiber X c a r).trans (fan_le X c hX edges ha r)
  have term : ∀ g ∈ ((X.powersetCard 3).filter (a ∈ ·)),
      (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 12) ≤
      if c g ∈ R then 24 else 0 := by
    intro g _
    split_ifs with h
    · have := m36 (c g); omega
    · have := (vertex_fiber X c a (c g)).trans (thin (c g) h)
      rw [← conv] at this
      omega
  refine (sum_le_sum term).trans ?_
  rw [← sum_filter, sum_const, smul_eq_mul]
  have sub : (((X.powersetCard 3).filter (a ∈ ·))).filter (fun g => c g ∈ R) ⊆
      R.biUnion (fun r => (((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = r)) := by
    intro g hg
    obtain ⟨hg, hR⟩ := mem_filter.mp hg
    exact mem_biUnion.mpr ⟨c g, hR, mem_filter.mpr ⟨hg, rfl⟩⟩
  have le : ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun g => c g ∈ R)).card ≤ 36 * R.card := by
    refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
    calc _ ≤ ∑ r ∈ R, 36 := sum_le_sum (fun r _ => m36 r)
      _ = 36 * R.card := by rw [sum_const, smul_eq_mul, mul_comm]
  omega

lemma adj_at_deg_le_two (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2)
    {a : α} (ha : a ∈ X) {g : Finset α} (hg : g ∈ (X.powersetCard 3).filter (a ∈ ·)) :
    (((X.powersetCard 3).filter (a ∈ ·)).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)).card ≤ 2 := by
  let Ga := (X.powersetCard 3).filter (a ∈ ·)
  obtain ⟨hg3, hag⟩ := mem_filter.mp hg
  obtain ⟨gX, g3⟩ := mem_powersetCard.mp hg3
  have ge2 : (g.erase a).card = 2 := by rw [card_erase_of_mem hag, g3]
  obtain ⟨u, v, uv, huv⟩ := card_eq_two.mp ge2
  have uX : u ∈ X := gX (erase_subset _ _ (by rw [huv]; simp))
  have vX : v ∈ X := gX (erase_subset _ _ (by rw [huv]; simp))
  have au : a ≠ u := (mem_erase.mp (by rw [huv]; simp : u ∈ g.erase a)).1.symm
  have av : a ≠ v := (mem_erase.mp (by rw [huv]; simp : v ∈ g.erase a)).1.symm
  have side (x : α) (hx : x ∈ X) (ax : a ≠ x) (hxg : x ∈ g) :
      (Ga.filter (fun w => w ≠ g ∧ c w = c g ∧ x ∈ w)).card ≤ 1 := by
    have B2 : ({a, x} : Finset α).card = 2 := card_pair ax
    have BX' : ({a, x} : Finset α) ⊆ X := insert_subset ha (singleton_subset_iff.mpr hx)
    have fib := edge_fiber X {a, x} c (c g) B2 (edges _ BX' B2 (c g))
    have gmem : g ∈ (((X.powersetCard 3).filter ({a, x} ⊆ ·)).filter (fun T => c T = c g)) := by
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hg3, ?_⟩, rfl⟩
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hag
      · rwa [mem_singleton.mp hz]
    have sub : Ga.filter (fun w => w ≠ g ∧ c w = c g ∧ x ∈ w) ⊆
        (((X.powersetCard 3).filter ({a, x} ⊆ ·)).filter (fun T => c T = c g)).erase g := by
      intro w hw
      obtain ⟨hwG, ne, col, xw⟩ := mem_filter.mp hw
      obtain ⟨hw3, haw⟩ := mem_filter.mp hwG
      refine mem_erase.mpr ⟨ne, mem_filter.mpr ⟨mem_filter.mpr ⟨hw3, ?_⟩, col⟩⟩
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact haw
      · rwa [mem_singleton.mp hz]
    have le1 := card_le_card sub
    rw [card_erase_of_mem gmem] at le1
    omega
  have split : Ga.filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2) ⊆
      Ga.filter (fun w => w ≠ g ∧ c w = c g ∧ u ∈ w) ∪
      Ga.filter (fun w => w ≠ g ∧ c w = c g ∧ v ∈ w) := by
    intro w hw
    obtain ⟨hwG, ne, col, i2⟩ := mem_filter.mp hw
    obtain ⟨hw3, haw⟩ := mem_filter.mp hwG
    have ai : a ∈ g ∩ w := mem_inter.mpr ⟨hag, haw⟩
    have pos : 0 < ((g ∩ w).erase a).card := by rw [card_erase_of_mem ai, i2]; decide
    obtain ⟨z, hz⟩ := card_pos.mp pos
    obtain ⟨az, hzw⟩ := mem_erase.mp hz
    have zg : z ∈ g.erase a := mem_erase.mpr ⟨az, (mem_inter.mp hzw).1⟩
    rw [huv] at zg
    rcases mem_insert.mp zg with rfl | zg
    · exact mem_union_left _ (mem_filter.mpr ⟨hwG, ne, col, (mem_inter.mp hzw).2⟩)
    · rw [mem_singleton.mp zg] at hzw
      exact mem_union_right _ (mem_filter.mpr ⟨hwG, ne, col, (mem_inter.mp hzw).2⟩)
  have c1 := side u uX au (erase_subset _ _ (by rw [huv]; simp))
  have c2 := side v vX av (erase_subset _ _ (by rw [huv]; simp))
  exact (card_le_card split).trans ((card_union_le _ _).trans (by omega))

lemma class_le_four (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2)
    {a : α} (ha : a ∈ X) {Q : Finset α} (hQ : Q ∈ (X.erase a).powersetCard 4) (r : ℝ) :
    ((Q.powersetCard 2).filter (fun e => c (insert a e) = r)).card ≤ 4 := by
  obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQ
  have dbl := exchange Q ((Q.powersetCard 2).filter (fun e => c (insert a e) = r)) (fun u e => u ∈ e)
  have rhs : ∀ e ∈ (Q.powersetCard 2).filter (fun e => c (insert a e) = r),
      (Q.filter (fun u => u ∈ e)).card = 2 := by
    intro e he
    obtain ⟨eQ, e2⟩ := mem_powersetCard.mp (mem_filter.mp he).1
    have : Q.filter (fun u => u ∈ e) = e := by
      ext z; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨eQ h, h⟩⟩
    rw [this, e2]
  have lhs : ∀ u ∈ Q, (((Q.powersetCard 2).filter (fun e => c (insert a e) = r)).filter
      (fun e => u ∈ e)).card ≤ 2 := by
    intro u hu
    have uX : u ∈ X := erase_subset a X (QX hu)
    have au : a ≠ u := fun h => by rw [← h] at hu; exact notMem_erase a X (QX hu)
    have B2 : ({a, u} : Finset α).card = 2 := card_pair au
    have BX : ({a, u} : Finset α) ⊆ X := insert_subset ha (singleton_subset_iff.mpr uX)
    have fib := edge_fiber X {a, u} c r B2 (edges _ BX B2 r)
    refine le_trans (card_le_card_of_injOn (fun e => insert a e) ?_ ?_) fib
    · intro e he
      obtain ⟨he, ue⟩ := mem_filter.mp he
      obtain ⟨he, col⟩ := mem_filter.mp he
      obtain ⟨eQ, e2⟩ := mem_powersetCard.mp he
      have ae : a ∉ e := fun h => notMem_erase a X (QX (eQ h))
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩, col⟩
      · exact insert_subset ha (eQ.trans (QX.trans (erase_subset a X)))
      · rw [card_insert_of_notMem ae, e2]
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_insert_self _ _
        · rw [mem_singleton.mp hx]; exact mem_insert_of_mem ue
    · intro e he e' he' h
      have ae : a ∉ e := fun k => notMem_erase a X (QX ((mem_powersetCard.mp (mem_filter.mp (mem_filter.mp he).1).1).1 k))
      have ae' : a ∉ e' := fun k => notMem_erase a X (QX ((mem_powersetCard.mp (mem_filter.mp (mem_filter.mp he').1).1).1 k))
      have := congrArg (fun S => S.erase a) h
      rwa [erase_insert ae, erase_insert ae'] at this
  have top : ∑ u ∈ Q, (((Q.powersetCard 2).filter (fun e => c (insert a e) = r)).filter
      (fun e => u ∈ e)).card ≤ 8 := by
    calc _ ≤ ∑ _u ∈ Q, 2 := sum_le_sum lhs
      _ = 8 := by rw [sum_const, Q4, smul_eq_mul]
  have bot : 2 * ((Q.powersetCard 2).filter (fun e => c (insert a e) = r)).card =
      ∑ e ∈ (Q.powersetCard 2).filter (fun e => c (insert a e) = r), (Q.filter (fun u => u ∈ e)).card := by
    rw [sum_congr rfl rhs, sum_const, smul_eq_mul, mul_comm]
  omega

private lemma cyc_pair_cyc (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2)
    {a : α} (ha : a ∈ X) {Q : Finset α} (hQ : Q ∈ (X.erase a).powersetCard 4) :
    let Ga := (X.powersetCard 3).filter (a ∈ ·)
    let mid (x : Finset α × Finset α) :=
      Ga.filter (fun h => h ≠ x.1 ∧ c h = c x.1 ∧ (x.1 ∩ h).card = 2 ∧ h ≠ x.2 ∧ (x.2 ∩ h).card = 2)
    let M2 := (Ga ×ˢ Ga).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 1 ∧
      x.1 ∪ x.2 = insert a Q ∧ 2 ≤ (mid x).card)
    ∀ x ∈ M2, ∃ b₁ b₂ b₃ b₄ : α, Q = {b₁, b₂, b₃, b₄} ∧
      x.1 = {a, b₁, b₂} ∧ x.2 = {a, b₃, b₄} ∧
      {a, b₂, b₃} ∈ mid x ∧ {a, b₄, b₁} ∈ mid x := by
  dsimp only
  let Ga := (X.powersetCard 3).filter (a ∈ ·)
  let mid (x : Finset α × Finset α) :=
    Ga.filter (fun h => h ≠ x.1 ∧ c h = c x.1 ∧ (x.1 ∩ h).card = 2 ∧ h ≠ x.2 ∧ (x.2 ∩ h).card = 2)
  let M2 := (Ga ×ˢ Ga).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 1 ∧
    x.1 ∪ x.2 = insert a Q ∧ 2 ≤ (mid x).card)
  obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQ
  have anQ : a ∉ Q := fun h => notMem_erase a X (QX h)
  · intro x hx
    obtain ⟨hxP, ne, col, i1, un, m2⟩ := mem_filter.mp hx
    obtain ⟨hx1, hx2⟩ := mem_product.mp hxP
    obtain ⟨x1_3, ax1⟩ := mem_filter.mp hx1
    obtain ⟨x2_3, ax2⟩ := mem_filter.mp hx2
    have c1 : (x.1.erase a).card = 2 := by rw [card_erase_of_mem ax1, (mem_powersetCard.mp x1_3).2]
    have c2 : (x.2.erase a).card = 2 := by rw [card_erase_of_mem ax2, (mem_powersetCard.mp x2_3).2]
    obtain ⟨b₁, b₂, d12, hb12⟩ := card_eq_two.mp c1
    obtain ⟨b₃, b₄, d34, hb34⟩ := card_eq_two.mp c2
    have e1 : x.1 = {a, b₁, b₂} := by
      have : x.1 = insert a (x.1.erase a) := (insert_erase ax1).symm
      rw [this, hb12]
    have e2 : x.2 = {a, b₃, b₄} := by
      have : x.2 = insert a (x.2.erase a) := (insert_erase ax2).symm
      rw [this, hb34]
    have Qeq : Q = {b₁, b₂, b₃, b₄} := by
      have hQ1 : Q = (insert a Q).erase a := (erase_insert anQ).symm
      rw [hQ1, ← un]
      ext z
      simp only [mem_erase, mem_union, e1, e2, mem_insert, mem_singleton]
      constructor
      · rintro ⟨za, hz⟩
        rcases hz with (rfl | rfl | rfl) | (rfl | rfl | rfl)
        · exact (za rfl).elim
        · simp
        · simp
        · exact (za rfl).elim
        · simp
        · simp
      · rintro (rfl | rfl | rfl | rfl)
        · refine ⟨?_, by simp⟩
          intro e; exact (mem_erase.mp (by rw [hb12]; simp : z ∈ x.1.erase a)).1 e
        · refine ⟨?_, by simp⟩
          intro e; exact (mem_erase.mp (by rw [hb12]; simp : z ∈ x.1.erase a)).1 e
        · refine ⟨?_, by simp⟩
          intro e; exact (mem_erase.mp (by rw [hb34]; simp : z ∈ x.2.erase a)).1 e
        · refine ⟨?_, by simp⟩
          intro e; exact (mem_erase.mp (by rw [hb34]; simp : z ∈ x.2.erase a)).1 e
    obtain ⟨dd12, dd13, dd14, dd23, dd24, dd34⟩ := distinct4 (Qeq ▸ Q4)
    have ab1 : a ≠ b₁ := fun e => anQ (Qeq ▸ e ▸ by simp)
    have ab2 : a ≠ b₂ := fun e => anQ (Qeq ▸ e ▸ by simp)
    have ab3 : a ≠ b₃ := fun e => anQ (Qeq ▸ e ▸ by simp)
    have ab4 : a ≠ b₄ := fun e => anQ (Qeq ▸ e ▸ by simp)
    have mid_shape : ∀ h ∈ mid x, h = {a, b₁, b₃} ∨ h = {a, b₁, b₄} ∨ h = {a, b₂, b₃} ∨ h = {a, b₂, b₄} := by
      intro h hh
      obtain ⟨hhG, hne1, hcol, hi1, hne2, hi2⟩ := mem_filter.mp hh
      obtain ⟨hh3, ah⟩ := mem_filter.mp hhG
      have h1pos : 0 < ((x.1 ∩ h).erase a).card := by rw [card_erase_of_mem (mem_inter.mpr ⟨ax1, ah⟩), hi1]; decide
      have h2pos : 0 < ((x.2 ∩ h).erase a).card := by rw [card_erase_of_mem (mem_inter.mpr ⟨ax2, ah⟩), hi2]; decide
      obtain ⟨u, hu⟩ := card_pos.mp h1pos
      obtain ⟨v, hv⟩ := card_pos.mp h2pos
      obtain ⟨au, hu⟩ := mem_erase.mp hu
      obtain ⟨av, hv⟩ := mem_erase.mp hv
      have hu1 : u ∈ x.1.erase a := mem_erase.mpr ⟨au, (mem_inter.mp hu).1⟩
      have hv2 : v ∈ x.2.erase a := mem_erase.mpr ⟨av, (mem_inter.mp hv).1⟩
      have uv : u ≠ v := by
        intro e; subst e
        have u12 : u ∈ (x.1 ∩ x.2).erase a := mem_erase.mpr ⟨au, mem_inter.mpr ⟨(mem_inter.mp hu).1, (mem_inter.mp hv).1⟩⟩
        have e0 : (x.1 ∩ x.2).erase a = ∅ := card_eq_zero.mp (by rw [card_erase_of_mem (mem_inter.mpr ⟨ax1, ax2⟩), i1])
        rw [e0] at u12; exact absurd u12 (notMem_empty _)
      have hsub : ({a, u, v} : Finset α) ⊆ h := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact ah
        · exact (mem_inter.mp hu).2
        · exact (mem_inter.mp hv).2
      have hcard : ({a, u, v} : Finset α).card = 3 := card_eq_three.mpr ⟨a, u, v, au.symm, av.symm, uv, rfl⟩
      have heq : h = {a, u, v} := (eq_of_subset_of_card_le hsub (by rw [hcard, (mem_powersetCard.mp hh3).2])).symm
      rw [hb12] at hu1; rw [hb34] at hv2
      rcases mem_insert.mp hu1 with rfl | hu1 <;> rcases mem_insert.mp hv2 with rfl | hv2
      · left; exact heq
      · rw [mem_singleton.mp hv2] at heq; right; left; exact heq
      · rw [mem_singleton.mp hu1] at heq; right; right; left; exact heq
      · rw [mem_singleton.mp hu1, mem_singleton.mp hv2] at heq; right; right; right; exact heq
    have no_common : ∀ u ∈ ({b₁, b₂, b₃, b₄} : Finset α), ∀ v₁ v₂ : α,
        u ≠ v₁ → u ≠ v₂ → v₁ ≠ v₂ → {a, u, v₁} ∈ X.powersetCard 3 → {a, u, v₂} ∈ X.powersetCard 3 →
        ∀ v₃ : α, u ≠ v₃ → v₁ ≠ v₃ → v₂ ≠ v₃ → {a, u, v₃} ∈ X.powersetCard 3 →
        c {a, u, v₁} = c x.1 → c {a, u, v₂} = c x.1 → c {a, u, v₃} = c x.1 → False := by
      intro u hu v₁ v₂ uv1 uv2 v12 hv1 hv2 v₃ uv3 v13 v23 hv3 c1eq c2eq c3eq
      have uX : u ∈ X := erase_subset _ _ (QX (Qeq ▸ hu))
      have au : a ≠ u := fun e => anQ (Qeq ▸ e ▸ hu)
      have B2 : ({a, u} : Finset α).card = 2 := card_pair au
      have BX : ({a, u} : Finset α) ⊆ X := insert_subset ha (singleton_subset_iff.mpr uX)
      have ed := edges {a, u} BX B2 (c x.1)
      have mem_of (v : α) (uv : u ≠ v) (hv : {a, u, v} ∈ X.powersetCard 3) (cv : c {a, u, v} = c x.1) :
          v ∈ (X \ {a, u}).filter (fun z => c (insert z {a, u}) = c x.1) := by
        have hsub := (mem_powersetCard.mp hv).1
        have h3 := (mem_powersetCard.mp hv).2
        have av : a ≠ v := by
          intro e
          have heq3 : ({a, u, v} : Finset α) = {u, a} := by rw [← e]; ext z; simp only [mem_insert, mem_singleton]; tauto
          have cle := heq3 ▸ (card_le_two : ({u, a} : Finset α).card ≤ 2)
          omega
        refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hsub (by simp), by simp [av.symm, uv.symm]⟩, ?_⟩
        have eq_vau : insert v ({a, u} : Finset α) = {a, u, v} := by
          ext z; simp only [mem_insert, mem_singleton]; tauto
        rw [eq_vau]
        exact cv
      have sub3 : ({v₁, v₂, v₃} : Finset α) ⊆ (X \ {a, u}).filter (fun z => c (insert z {a, u}) = c x.1) := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact mem_of _ uv1 hv1 c1eq
        · exact mem_of _ uv2 hv2 c2eq
        · exact mem_of _ uv3 hv3 c3eq
      have c3 := card_le_card sub3
      rw [card_eq_three.mpr ⟨v₁, v₂, v₃, v12, v13, v23, rfl⟩] at c3
      omega
    obtain ⟨hA, hhA, hB, hhB, hAB⟩ := one_lt_card.mp m2
    have mem3 (p q : α) (hp : p ∈ Q) (hq : q ∈ Q) (hpq : p ≠ q) : {a, p, q} ∈ X.powersetCard 3 := by
      refine mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact ha
        · exact erase_subset _ _ (QX hp)
        · exact erase_subset _ _ (QX hq)
      · exact card_eq_three.mpr ⟨a, p, q, fun e => anQ (e ▸ hp), fun e => anQ (e ▸ hq), hpq, rfl⟩
    have sw (p q : α) : ({a, p, q} : Finset α) = {a, q, p} := by rw [pair_comm p q]
    have hb1Q : b₁ ∈ Q := by rw [Qeq]; simp
    have hb2Q : b₂ ∈ Q := by rw [Qeq]; simp
    have hb3Q : b₃ ∈ Q := by rw [Qeq]; simp
    have hb4Q : b₄ ∈ Q := by rw [Qeq]; simp
    have hx1_eq : ({a, b₁, b₂} : Finset α) ∈ X.powersetCard 3 := e1 ▸ x1_3
    have hx2_eq : ({a, b₃, b₄} : Finset α) ∈ X.powersetCard 3 := e2 ▸ x2_3
    have cx1 : c {a, b₁, b₂} = c x.1 := by rw [← e1]
    have cx2 : c {a, b₃, b₄} = c x.1 := by rw [← e2]; exact col
    have not_both : ∀ h ∈ mid x, h = {a, b₁, b₃} → ∀ h' ∈ mid x, h' ≠ {a, b₁, b₄} ∧ h' ≠ {a, b₂, b₃} := by
      intro h hh eh h' hh'
      have ch := (mem_filter.mp hh).2.2.1
      have ch' := (mem_filter.mp hh').2.2.1
      rw [eh] at ch
      refine ⟨?_, ?_⟩
      · intro eh'
        rw [eh'] at ch'
        exact no_common b₁ (by simp) b₂ b₃ dd12 dd13 dd23 hx1_eq
          (mem3 b₁ b₃ hb1Q hb3Q dd13)
          b₄ dd14 dd24 dd34 (mem3 b₁ b₄ hb1Q hb4Q dd14)
          cx1 ch ch'
      · intro eh'
        rw [eh'] at ch'
        exact no_common b₃ (by simp) b₄ b₁ dd34 dd13.symm dd14.symm hx2_eq
          (mem3 b₃ b₁ hb3Q hb1Q dd13.symm)
          b₂ dd23.symm dd24.symm dd12
          (mem3 b₃ b₂ hb3Q hb2Q dd23.symm)
          cx2 (by rw [sw b₃ b₁]; exact ch) (by rw [sw b₃ b₂]; exact ch')
    have not_both2 : ∀ h ∈ mid x, h = {a, b₁, b₄} → ∀ h' ∈ mid x, h' ≠ {a, b₂, b₄} := by
      intro h hh eh h' hh' eh'
      have ch := (mem_filter.mp hh).2.2.1
      have ch' := (mem_filter.mp hh').2.2.1
      rw [eh] at ch; rw [eh'] at ch'
      exact no_common b₄ (by simp) b₃ b₁ dd34.symm dd14.symm dd13.symm
        (sw b₄ b₃ ▸ hx2_eq)
        (mem3 b₄ b₁ hb4Q hb1Q dd14.symm)
        b₂ dd24.symm dd23.symm dd12
        (mem3 b₄ b₂ hb4Q hb2Q dd24.symm)
        (by rw [sw b₄ b₃]; exact cx2)
        (by rw [sw b₄ b₁]; exact ch)
        (by rw [sw b₄ b₂]; exact ch')
    have not_both3 : ∀ h ∈ mid x, h = {a, b₂, b₃} → ∀ h' ∈ mid x, h' ≠ {a, b₂, b₄} := by
      intro h hh eh h' hh' eh'
      have ch := (mem_filter.mp hh).2.2.1
      have ch' := (mem_filter.mp hh').2.2.1
      rw [eh] at ch; rw [eh'] at ch'
      exact no_common b₂ (by simp) b₁ b₃ dd12.symm dd23 dd13
        (sw b₂ b₁ ▸ hx1_eq)
        (mem3 b₂ b₃ hb2Q hb3Q dd23)
        b₄ dd24 dd14 dd34 (mem3 b₂ b₄ hb2Q hb4Q dd24)
        (by rw [sw b₂ b₁]; exact cx1) ch ch'
    have not13_14 : ¬ ({a, b₁, b₃} ∈ mid x ∧ {a, b₁, b₄} ∈ mid x) :=
      fun ⟨h1, h2⟩ => (not_both _ h1 rfl _ h2).1 rfl
    have not13_23 : ¬ ({a, b₁, b₃} ∈ mid x ∧ {a, b₂, b₃} ∈ mid x) :=
      fun ⟨h1, h2⟩ => (not_both _ h1 rfl _ h2).2 rfl
    have not14_24 : ¬ ({a, b₁, b₄} ∈ mid x ∧ {a, b₂, b₄} ∈ mid x) :=
      fun ⟨h1, h2⟩ => not_both2 _ h1 rfl _ h2 rfl
    have not23_24 : ¬ ({a, b₂, b₃} ∈ mid x ∧ {a, b₂, b₄} ∈ mid x) :=
      fun ⟨h1, h2⟩ => not_both3 _ h1 rfl _ h2 rfl
    have two_of (p q : Finset α) (hp : p ∈ mid x) (hq : q ∈ mid x) (hpq : p ≠ q) :
        ({a, b₁, b₃} ∈ mid x ∧ {a, b₂, b₄} ∈ mid x) ∨
        ({a, b₁, b₄} ∈ mid x ∧ {a, b₂, b₃} ∈ mid x) := by
      rcases mid_shape p hp with rfl | rfl | rfl | rfl
      · rcases mid_shape q hq with h | h | h | h
        · exact absurd h.symm hpq
        · exact absurd ⟨hp, h ▸ hq⟩ not13_14
        · exact absurd ⟨hp, h ▸ hq⟩ not13_23
        · exact Or.inl ⟨hp, h ▸ hq⟩
      · rcases mid_shape q hq with h | h | h | h
        · exact absurd ⟨h ▸ hq, hp⟩ not13_14
        · exact absurd h.symm hpq
        · exact Or.inr ⟨hp, h ▸ hq⟩
        · exact absurd ⟨hp, h ▸ hq⟩ not14_24
      · rcases mid_shape q hq with h | h | h | h
        · exact absurd ⟨h ▸ hq, hp⟩ not13_23
        · exact Or.inr ⟨h ▸ hq, hp⟩
        · exact absurd h.symm hpq
        · exact absurd ⟨hp, h ▸ hq⟩ not23_24
      · rcases mid_shape q hq with h | h | h | h
        · exact Or.inl ⟨h ▸ hq, hp⟩
        · exact absurd ⟨h ▸ hq, hp⟩ not14_24
        · exact absurd ⟨h ▸ hq, hp⟩ not23_24
        · exact absurd h.symm hpq
    rcases two_of hA hB hhA hhB hAB with ⟨h13, h24⟩ | ⟨h14, h23⟩
    · refine ⟨b₁, b₂, b₄, b₃, ?_, e1, ?_, h24, ?_⟩
      · rw [Qeq, pair_comm b₃ b₄]
      · rw [e2, pair_comm b₃ b₄]
      · exact (sw b₃ b₁).symm ▸ h13
    · refine ⟨b₁, b₂, b₃, b₄, Qeq, e1, e2, h23, ?_⟩
      exact (sw b₄ b₁).symm ▸ h14

lemma cyc_middles_le_four (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2)
    {a : α} (ha : a ∈ X) {Q : Finset α} (hQ : Q ∈ (X.erase a).powersetCard 4) :
    let Ga := (X.powersetCard 3).filter (a ∈ ·)
    let M2 := (Ga ×ˢ Ga).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 1 ∧
      x.1 ∪ x.2 = insert a Q ∧
      2 ≤ (Ga.filter (fun h => h ≠ x.1 ∧ c h = c x.1 ∧ (x.1 ∩ h).card = 2 ∧
        h ≠ x.2 ∧ (x.2 ∩ h).card = 2)).card)
    M2.card ≤ 4 ∧ (M2.Nonempty → ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : α,
      Q = {b₁, b₂, b₃, b₄} ∧ c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧
      c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r) := by
  dsimp only
  let Ga := (X.powersetCard 3).filter (a ∈ ·)
  let mid (x : Finset α × Finset α) :=
    Ga.filter (fun h => h ≠ x.1 ∧ c h = c x.1 ∧ (x.1 ∩ h).card = 2 ∧ h ≠ x.2 ∧ (x.2 ∩ h).card = 2)
  let M2 := (Ga ×ˢ Ga).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 1 ∧
    x.1 ∪ x.2 = insert a Q ∧ 2 ≤ (mid x).card)
  obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQ
  have anQ : a ∉ Q := fun h => notMem_erase a X (QX h)
  have pair_cyc := cyc_pair_cyc X c edges ha hQ
  constructor
  · by_cases hne : M2.Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      obtain ⟨b₁, b₂, b₃, b₄, hQeq, hx0_1, hx0_2, hm1, hm2⟩ := pair_cyc x0 hx0
      let r0 := c x0.1
      have h4_eq : ∀ b₁' b₂' b₃' b₄' : α, Q = {b₁', b₂', b₃', b₄'} →
          ({{b₁', b₂'}, {b₂', b₃'}, {b₃', b₄'}, {b₄', b₁'}} : Finset (Finset α)).card = 4 := by
        intro u1 u2 u3 u4 hQu
        obtain ⟨u12, u13, u14, u23, u24, u34⟩ := distinct4 (hQu ▸ Q4)
        have nmem (s t p q : α) (hne1 : s ≠ p ∧ s ≠ q) :
            ({s, t} : Finset α) ≠ {p, q} := by
          intro k
          have hs : s ∈ ({p, q} : Finset α) := by rw [← k]; simp
          rcases mem_insert.mp hs with h | h
          · exact hne1.1 h
          · exact hne1.2 (mem_singleton.mp h)
        rw [card_insert_of_notMem, card_insert_of_notMem, card_pair]
        · exact nmem u3 u4 u4 u1 ⟨u34, u13.symm⟩
        · simp only [mem_insert, mem_singleton, not_or]
          exact ⟨nmem u2 u3 u3 u4 ⟨u23, u24⟩,
            nmem u2 u3 u4 u1 ⟨u24, u12.symm⟩⟩
        · simp only [mem_insert, mem_singleton, not_or]
          exact ⟨nmem u1 u2 u2 u3 ⟨u12, u13⟩,
            nmem u1 u2 u3 u4 ⟨u13, u14⟩,
            (nmem u4 u1 u1 u2 ⟨u14.symm, u24.symm⟩).symm⟩
      have class_r (x : Finset α × Finset α) (hx : x ∈ M2) :
          ∃ S : Finset (Finset α), S ⊆ Q.powersetCard 2 ∧ S.card = 4 ∧
          ∀ e ∈ S, c (insert a e) = c x.1 := by
        obtain ⟨u1, u2, u3, u4, hQu, hx1, hx2, hmA, hmB⟩ := pair_cyc x hx
        obtain ⟨u12, u13, u14, u23, u24, u34⟩ := distinct4 (hQu ▸ Q4)
        have mk_mem (x y : α) (hxQ : x ∈ Q) (hyQ : y ∈ Q) (hxy : x ≠ y) :
            ({x, y} : Finset α) ∈ Q.powersetCard 2 :=
          mem_powersetCard.mpr ⟨insert_subset hxQ (singleton_subset_iff.mpr hyQ), card_pair hxy⟩
        have hu1Q : u1 ∈ Q := by rw [hQu]; simp
        have hu2Q : u2 ∈ Q := by rw [hQu]; simp
        have hu3Q : u3 ∈ Q := by rw [hQu]; simp
        have hu4Q : u4 ∈ Q := by rw [hQu]; simp
        refine ⟨{{u1, u2}, {u2, u3}, {u3, u4}, {u4, u1}}, ?_, h4_eq u1 u2 u3 u4 hQu, ?_⟩
        · intro e he
          simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl
          · exact mk_mem u1 u2 hu1Q hu2Q u12
          · exact mk_mem u2 u3 hu2Q hu3Q u23
          · exact mk_mem u3 u4 hu3Q hu4Q u34
          · exact mk_mem u4 u1 hu4Q hu1Q u14.symm
        · intro e he
          have col2 := (mem_filter.mp hx).2.2.1
          have chA := (mem_filter.mp hmA).2.2.1
          have chB := (mem_filter.mp hmB).2.2.1
          simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl
          · rw [← hx1]
          · exact chA
          · rw [← hx2]; exact col2
          · exact chB
      obtain ⟨S0, S0sub, S0card, S0col⟩ := class_r x0 hx0
      have same_col : ∀ x ∈ M2, c x.1 = r0 := by
        intro x hx
        obtain ⟨S1, S1sub, S1card, S1col⟩ := class_r x hx
        by_contra hne_col
        have disj : Disjoint S0 S1 := by
          rw [disjoint_left]
          intro e he0 he1
          exact hne_col ((S1col e he1).symm.trans (S0col e he0))
        have le6 := card_le_card (union_subset S0sub S1sub)
        rw [card_union_of_disjoint disj, S0card, S1card, card_powersetCard, Q4, show Nat.choose 4 2 = 6 by decide] at le6
        omega
      let S := (Q.powersetCard 2).filter (fun e => c (insert a e) = r0)
      have Scard : S.card ≤ 4 := class_le_four X c edges ha hQ r0
      refine le_trans (card_le_card_of_injOn (fun x => x.1.erase a) ?_ ?_) Scard
      · intro x hx
        obtain ⟨hxP, _, _, _, _, _⟩ := mem_filter.mp hx
        obtain ⟨hx1, _⟩ := mem_product.mp hxP
        obtain ⟨hx1_3, ax1⟩ := mem_filter.mp hx1
        have un := (mem_filter.mp hx).2.2.2.2.1
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
        · intro z hz
          obtain ⟨az, zx1⟩ := mem_erase.mp hz
          have zin : z ∈ insert a Q := un ▸ mem_union_left _ zx1
          rcases mem_insert.mp zin with rfl | zQ
          · exact (az rfl).elim
          · exact zQ
        · rw [card_erase_of_mem ax1, (mem_powersetCard.mp hx1_3).2]
        · rw [insert_erase ax1]
          exact same_col x hx
      · intro x hx y hy heq
        dsimp only at heq
        have unx := (mem_filter.mp hx).2.2.2.2.1
        have uny := (mem_filter.mp hy).2.2.2.2.1
        have ax1 := (mem_filter.mp (mem_product.mp (mem_filter.mp hx).1).1).2
        have ax2 := (mem_filter.mp (mem_product.mp (mem_filter.mp hx).1).2).2
        have ay1 := (mem_filter.mp (mem_product.mp (mem_filter.mp hy).1).1).2
        have ay2 := (mem_filter.mp (mem_product.mp (mem_filter.mp hy).1).2).2
        have i1x := (mem_filter.mp hx).2.2.2.1
        have i1y := (mem_filter.mp hy).2.2.2.1
        have x1eq : x.1 = y.1 := by rw [← insert_erase ax1, heq, insert_erase ay1]
        have x2eq_era : x.2.erase a = Q \ (x.1.erase a) := by
          ext z
          simp only [mem_erase, mem_sdiff]
          constructor
          · rintro ⟨za, zx2⟩
            refine ⟨?_, ?_⟩
            · have : z ∈ insert a Q := unx ▸ mem_union_right _ zx2
              rcases mem_insert.mp this with rfl | zQ
              · exact (za rfl).elim
              · exact zQ
            · rintro ⟨_, zx1⟩
              have zin : z ∈ (x.1 ∩ x.2).erase a := mem_erase.mpr ⟨za, mem_inter.mpr ⟨zx1, zx2⟩⟩
              have e0 : ((x.1 ∩ x.2).erase a).card = 0 := by
                rw [card_erase_of_mem (mem_inter.mpr ⟨ax1, ax2⟩), i1x]
              exact absurd zin (card_eq_zero.mp e0 ▸ notMem_empty _)
          · rintro ⟨zQ, hzx1⟩
            have zin : z ∈ x.1 ∪ x.2 := unx.symm ▸ mem_insert_of_mem zQ
            have za : z ≠ a := fun e => anQ (e ▸ zQ)
            rcases mem_union.mp zin with zx1 | zx2
            · exact (hzx1 ⟨za, zx1⟩).elim
            · exact ⟨za, zx2⟩
        have y2eq_era : y.2.erase a = Q \ (y.1.erase a) := by
          ext z
          simp only [mem_erase, mem_sdiff]
          constructor
          · rintro ⟨za, zy2⟩
            refine ⟨?_, ?_⟩
            · have : z ∈ insert a Q := uny ▸ mem_union_right _ zy2
              rcases mem_insert.mp this with rfl | zQ
              · exact (za rfl).elim
              · exact zQ
            · rintro ⟨_, zy1⟩
              have zin : z ∈ (y.1 ∩ y.2).erase a := mem_erase.mpr ⟨za, mem_inter.mpr ⟨zy1, zy2⟩⟩
              have e0 : ((y.1 ∩ y.2).erase a).card = 0 := by
                rw [card_erase_of_mem (mem_inter.mpr ⟨ay1, ay2⟩), i1y]
              exact absurd zin (card_eq_zero.mp e0 ▸ notMem_empty _)
          · rintro ⟨zQ, hzy1⟩
            have zin : z ∈ y.1 ∪ y.2 := uny.symm ▸ mem_insert_of_mem zQ
            have za : z ≠ a := fun e => anQ (e ▸ zQ)
            rcases mem_union.mp zin with zy1 | zy2
            · exact (hzy1 ⟨za, zy1⟩).elim
            · exact ⟨za, zy2⟩
        have x2eq : x.2 = y.2 := by
          rw [← insert_erase ax2, ← insert_erase ay2, x2eq_era, y2eq_era, heq]
        exact Prod.ext x1eq x2eq
    · dsimp only [M2] at hne ⊢
      rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; omega
  · rintro ⟨x, hx⟩
    obtain ⟨b₁, b₂, b₃, b₄, Qeq, hx1, hx2, hm1, hm2⟩ := pair_cyc x hx
    have col2 := (mem_filter.mp hx).2.2.1
    have ch1 := (mem_filter.mp hm1).2.2.1
    have ch2 := (mem_filter.mp hm2).2.2.1
    refine ⟨c x.1, b₁, b₂, b₃, b₄, Qeq, ?_, ?_, ?_, ?_⟩
    · rw [← hx1]
    · exact ch1
    · rw [← hx2]; exact col2
    · exact ch2

lemma vertex_bounds_both (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2)
    {a : α} (ha : a ∈ X) (Ea : Finset (Finset α)) (p q : Finset α → Finset α)
    (pair : ∀ Y ∈ Ea, p Y ∈ X.powersetCard 3 ∧ q Y ∈ X.powersetCard 3 ∧
      c (p Y) = c (q Y) ∧ p Y ∩ q Y = {a} ∧ p Y ∪ q Y = Y)
    (clean : ∀ Y ∈ Ea, ¬ ∃ d ∈ (X.powersetCard 4).filter
      (fun Q => ∃ s t : Finset α, s ∈ Q.powersetCard 3 ∧ t ∈ Q.powersetCard 3 ∧ s ≠ t ∧ c t = c s), d ⊆ Y) :
    let Ga := (X.powersetCard 3).filter (a ∈ ·)
    let Aa := ∑ g ∈ Ga, (Ga.filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)).card
    let Sa := ∑ g ∈ Ga, ((Ga.filter (fun q => c q = c g)).card - 1)
    let tri_a := (Ga.filter (fun g => 2 ≤ (Ga.filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)).card ∧
      ¬ ∃ w₁ ∈ Ga.filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2),
        ∃ w₂ ∈ Ga.filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2),
          w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)).card
    let Ia := (((X.erase a).powersetCard 4).filter (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : α,
      Q = {b₁, b₂, b₃, b₄} ∧ c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧
      c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r)).card
    2 * Ea.card + Aa ≤ Sa ∧
    2 * Ea.card + 2 * Aa ≤ Sa + 630 + tri_a ∧
    2 * Ea.card + 3 * Aa ≤ Sa + 1260 + 2 * tri_a + 4 * Ia := by
  dsimp only
  let Ia := (((X.erase a).powersetCard 4).filter (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : α,
    Q = {b₁, b₂, b₃, b₄} ∧ c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧
    c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r)).card
  let Ga := (X.powersetCard 3).filter (a ∈ ·)
  let nb (g : Finset α) := Ga.filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)
  let good := Ga.filter (fun g => 2 ≤ (nb g).card ∧
    ∃ w₁ ∈ nb g, ∃ w₂ ∈ nb g, w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)
  let tri := Ga.filter (fun g => 2 ≤ (nb g).card ∧
    ¬ ∃ w₁ ∈ nb g, ∃ w₂ ∈ nb g, w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)
  let Ba := (Ga ×ˢ Ga).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 1)
  let A_set := (Ga ×ˢ Ga).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)
  let W := Ba.filter (fun x => ∃ h ∈ Ga, h ∈ nb x.1 ∧ h ∈ nb x.2)
  have A_eq : ∑ g ∈ Ga, (nb g).card = A_set.card := by
    rw [card_filter_prod Ga Ga (fun g w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)]
  have S_split : Ba.card + A_set.card = ∑ g ∈ Ga, ((Ga.filter (fun q => c q = c g)).card - 1) := by
    have all_eq : ((Ga ×ˢ Ga).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card =
        ∑ g ∈ Ga, ((Ga.filter (fun q => c q = c g)).card - 1) := by
      rw [card_filter_prod Ga Ga (fun g q => q ≠ g ∧ c q = c g)]
      apply sum_congr rfl
      intro g hg
      have eq : Ga.filter (fun q => q ≠ g ∧ c q = c g) = (Ga.filter (fun q => c q = c g)).erase g := by
        ext q; simp only [mem_filter, mem_erase]; tauto
      have hg' : g ∈ Ga.filter (fun q => c q = c g) := mem_filter.mpr ⟨hg, rfl⟩
      rw [eq, card_erase_of_mem hg']
    rw [← all_eq]
    have part : ∀ x ∈ (Ga ×ˢ Ga).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1),
        (x.1 ∩ x.2).card = 1 ∨ (x.1 ∩ x.2).card = 2 := by
      intro x hx
      obtain ⟨hxP, ne, _⟩ := mem_filter.mp hx
      obtain ⟨hx1, hx2⟩ := mem_product.mp hxP
      obtain ⟨hx1_3, ax1⟩ := mem_filter.mp hx1
      obtain ⟨hx2_3, ax2⟩ := mem_filter.mp hx2
      have pos : 1 ≤ (x.1 ∩ x.2).card := card_pos.mpr ⟨a, mem_inter.mpr ⟨ax1, ax2⟩⟩
      have lt3 : (x.1 ∩ x.2).card < 3 := by
        by_contra! h
        have s1 : x.1 ∩ x.2 = x.1 := eq_of_subset_of_card_le inter_subset_left
          (by rw [(mem_powersetCard.mp hx1_3).2]; exact h)
        have s2 : x.1 ∩ x.2 = x.2 := eq_of_subset_of_card_le inter_subset_right
          (by rw [(mem_powersetCard.mp hx2_3).2]; exact h)
        exact ne (s2.symm.trans s1)
      omega
    have disj : Disjoint Ba A_set := by
      rw [disjoint_left]
      intro x hxB hxA
      have h1 := (mem_filter.mp hxB).2.2.2
      have h2 := (mem_filter.mp hxA).2.2.2
      omega
    rw [← card_union_of_disjoint disj]
    congr 1
    ext x
    simp only [Ba, A_set, mem_union, mem_filter]
    constructor
    · rintro (⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩) <;> exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      rcases part x (mem_filter.mpr ⟨h1, h2, h3⟩) with h | h
      · left; exact ⟨h1, h2, h3, h⟩
      · right; exact ⟨h1, h2, h3, h⟩
  have E_W_disj : 2 * Ea.card + W.card ≤ Ba.card := by
    let E1_img := Ea.image (fun Y => (p Y, q Y))
    let E2_img := Ea.image (fun Y => (q Y, p Y))
    have memB : ∀ Y ∈ Ea, (p Y, q Y) ∈ Ba ∧ (q Y, p Y) ∈ Ba := by
      intro Y hY
      obtain ⟨p3, q3, col, i1, _⟩ := pair Y hY
      have ap : a ∈ p Y := by rw [← singleton_subset_iff, ← i1]; exact inter_subset_left
      have aq : a ∈ q Y := by rw [← singleton_subset_iff, ← i1]; exact inter_subset_right
      have pq : p Y ≠ q Y := by
        intro e
        have c1 := congrArg Finset.card i1
        rw [e, inter_self, (mem_powersetCard.mp q3).2, card_singleton] at c1
        omega
      have i1' : (p Y ∩ q Y).card = 1 := by rw [i1, card_singleton]
      have i1'' : (q Y ∩ p Y).card = 1 := by rw [inter_comm, i1']
      exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨p3, ap⟩, mem_filter.mpr ⟨q3, aq⟩⟩,
        pq.symm, col.symm, i1'⟩,
        mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨q3, aq⟩, mem_filter.mpr ⟨p3, ap⟩⟩,
          pq, col, i1''⟩⟩
    have c1 : E1_img.card = Ea.card := by
      apply card_image_of_injOn
      intro Y hY Y' hY' h
      have h' := Prod.ext_iff.mp h
      dsimp only at h'
      rw [← (pair Y hY).2.2.2.2, ← (pair Y' hY').2.2.2.2, h'.1, h'.2]
    have c2 : E2_img.card = Ea.card := by
      apply card_image_of_injOn
      intro Y hY Y' hY' h
      have h' := Prod.ext_iff.mp h
      dsimp only at h'
      rw [← (pair Y hY).2.2.2.2, ← (pair Y' hY').2.2.2.2, h'.1, h'.2]
    have d12 : Disjoint E1_img E2_img := by
      rw [disjoint_left]
      intro x hx1 hx2
      obtain ⟨Y1, hY1, rfl⟩ := mem_image.mp hx1
      obtain ⟨Y2, hY2, h2⟩ := mem_image.mp hx2
      have h2' := Prod.ext_iff.mp h2
      dsimp only at h2'
      have un : Y1 = Y2 := by
        rw [← (pair Y1 hY1).2.2.2.2, ← (pair Y2 hY2).2.2.2.2, ← h2'.1, ← h2'.2, union_comm]
      subst un
      have pne := (mem_filter.mp (memB Y1 hY1).1).2.1
      exact pne h2'.1
    have not_W : ∀ x ∈ E1_img ∪ E2_img, x ∉ W := by
      intro x hx hW
      obtain ⟨_, h, hhG, hh1, hh2⟩ := mem_filter.mp hW
      have hw1 : h ≠ x.1 ∧ c h = c x.1 ∧ (x.1 ∩ h).card = 2 := (mem_filter.mp hh1).2
      have hw2 : h ≠ x.2 ∧ c h = c x.2 ∧ (x.2 ∩ h).card = 2 := (mem_filter.mp hh2).2
      have h_sub_un : h ⊆ x.1 ∪ x.2 := by
        have ax1 : a ∈ x.1 := (mem_filter.mp (mem_product.mp (mem_filter.mp (mem_filter.mp hW).1).1).1).2
        have ax2 : a ∈ x.2 := (mem_filter.mp (mem_product.mp (mem_filter.mp (mem_filter.mp hW).1).1).2).2
        have ah : a ∈ h := (mem_filter.mp hhG).2
        have p1 : 0 < ((x.1 ∩ h).erase a).card := by rw [card_erase_of_mem (mem_inter.mpr ⟨ax1, ah⟩), hw1.2.2]; decide
        have p2 : 0 < ((x.2 ∩ h).erase a).card := by rw [card_erase_of_mem (mem_inter.mpr ⟨ax2, ah⟩), hw2.2.2]; decide
        obtain ⟨u, hu⟩ := card_pos.mp p1
        obtain ⟨v, hv⟩ := card_pos.mp p2
        have uv : u ≠ v := by
          intro e; subst e
          have i1x : (x.1 ∩ x.2).card = 1 := (mem_filter.mp (mem_filter.mp hW).1).2.2.2
          have uin : u ∈ (x.1 ∩ x.2).erase a := mem_erase.mpr ⟨(mem_erase.mp hu).1,
            mem_inter.mpr ⟨(mem_inter.mp (mem_erase.mp hu).2).1, (mem_inter.mp (mem_erase.mp hv).2).1⟩⟩
          have e0 : (x.1 ∩ x.2).erase a = ∅ := card_eq_zero.mp (by rw [card_erase_of_mem (mem_inter.mpr ⟨ax1, ax2⟩), i1x])
          rw [e0] at uin; exact absurd uin (notMem_empty _)
        have auv : ({a, u, v} : Finset α) ⊆ h := by
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact ah
          · exact (mem_inter.mp (mem_erase.mp hu).2).2
          · exact (mem_inter.mp (mem_erase.mp hv).2).2
        have h3 := (mem_powersetCard.mp (mem_filter.mp hhG).1).2
        have eqh : h = {a, u, v} := (eq_of_subset_of_card_le auv (by rw [card_eq_three.mpr
          ⟨a, u, v, (mem_erase.mp hu).1.symm, (mem_erase.mp hv).1.symm, uv, rfl⟩, h3])).symm
        rw [eqh]
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact mem_union_left _ ax1
        · exact mem_union_left _ (mem_inter.mp (mem_erase.mp hu).2).1
        · exact mem_union_right _ (mem_inter.mp (mem_erase.mp hv).2).1
      have bad4 : (x.1 ∪ h).card = 4 := by
        have cx1 := (mem_powersetCard.mp (mem_filter.mp (mem_product.mp (mem_filter.mp (mem_filter.mp hW).1).1).1).1).2
        have ch := (mem_powersetCard.mp (mem_filter.mp hhG).1).2
        have cu := card_union_add_card_inter x.1 h
        omega
      have badX : x.1 ∪ h ⊆ X := union_subset
        (mem_powersetCard.mp (mem_filter.mp (mem_product.mp (mem_filter.mp (mem_filter.mp hW).1).1).1).1).1
        (mem_powersetCard.mp (mem_filter.mp hhG).1).1
      have x1sub : x.1 ∈ (x.1 ∪ h).powersetCard 3 := mem_powersetCard.mpr ⟨subset_union_left,
        (mem_powersetCard.mp (mem_filter.mp (mem_product.mp (mem_filter.mp (mem_filter.mp hW).1).1).1).1).2⟩
      have hsub2 : h ∈ (x.1 ∪ h).powersetCard 3 := mem_powersetCard.mpr ⟨subset_union_right,
        (mem_powersetCard.mp (mem_filter.mp hhG).1).2⟩
      have inD : x.1 ∪ h ∈ (X.powersetCard 4).filter
          (fun Q => ∃ s t : Finset α, s ∈ Q.powersetCard 3 ∧ t ∈ Q.powersetCard 3 ∧ s ≠ t ∧ c t = c s) :=
        mem_filter.mpr ⟨mem_powersetCard.mpr ⟨badX, bad4⟩, x.1, h, x1sub, hsub2, hw1.1.symm, hw1.2.1⟩
      rcases mem_union.mp hx with hx | hx
      · obtain ⟨Y, hY, heq⟩ := mem_image.mp hx
        have subY : x.1 ∪ h ⊆ Y := by
          have : Y = x.1 ∪ x.2 := by rw [← (Prod.ext_iff.mp heq).1, ← (Prod.ext_iff.mp heq).2, (pair Y hY).2.2.2.2]
          rw [this]; exact union_subset subset_union_left h_sub_un
        exact clean Y hY ⟨x.1 ∪ h, inD, subY⟩
      · obtain ⟨Y, hY, heq⟩ := mem_image.mp hx
        have subY : x.1 ∪ h ⊆ Y := by
          have : Y = x.1 ∪ x.2 := by rw [← (Prod.ext_iff.mp heq).1, ← (Prod.ext_iff.mp heq).2, union_comm, (pair Y hY).2.2.2.2]
          rw [this]; exact union_subset subset_union_left h_sub_un
        exact clean Y hY ⟨x.1 ∪ h, inD, subY⟩
    have dW : Disjoint (E1_img ∪ E2_img) W := by
      rw [disjoint_left]; exact fun x hx => not_W x hx
    have subB : (E1_img ∪ E2_img) ∪ W ⊆ Ba := by
      refine union_subset (union_subset ?_ ?_) (filter_subset _ _)
      · intro x hx; obtain ⟨Y, hY, rfl⟩ := mem_image.mp hx; exact (memB Y hY).1
      · intro x hx; obtain ⟨Y, hY, rfl⟩ := mem_image.mp hx; exact (memB Y hY).2
    have leB := card_le_card subB
    rw [card_union_of_disjoint dW, card_union_of_disjoint d12, c1, c2] at leB
    omega
  have A_bound : ∑ g ∈ Ga, (nb g).card ≤ 630 + good.card + tri.card := by
    have step : ∀ g ∈ Ga, (nb g).card ≤ 1 + (if g ∈ good then 1 else 0) + (if g ∈ tri then 1 else 0) := by
      intro g hg
      have d2 := adj_at_deg_le_two X c edges ha hg
      by_cases h2 : 2 ≤ (nb g).card
      · by_cases hgood : ∃ w₁ ∈ nb g, ∃ w₂ ∈ nb g, w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2
        · have m1 : g ∈ good := mem_filter.mpr ⟨hg, h2, hgood⟩
          have m2 : g ∉ tri := fun ht => (mem_filter.mp ht).2.2 hgood
          rw [if_pos m1, if_neg m2]; omega
        · have m1 : g ∉ good := fun ht => hgood (mem_filter.mp ht).2.2
          have m2 : g ∈ tri := mem_filter.mpr ⟨hg, h2, hgood⟩
          rw [if_neg m1, if_pos m2]; omega
      · have m1 : g ∉ good := fun ht => h2 (mem_filter.mp ht).2.1
        have m2 : g ∉ tri := fun ht => h2 (mem_filter.mp ht).2.1
        rw [if_neg m1, if_neg m2]; omega
    have s := sum_le_sum step
    simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← card_filter] at s
    rw [Gv_card X hX ha] at s
    have eq_good : Ga.filter (· ∈ good) = good := by
      ext g; simp only [mem_filter]; exact ⟨And.right, fun h => ⟨(mem_filter.mp h).1, h⟩⟩
    have eq_tri : Ga.filter (· ∈ tri) = tri := by
      ext g; simp only [mem_filter]; exact ⟨And.right, fun h => ⟨(mem_filter.mp h).1, h⟩⟩
    rw [eq_good, eq_tri] at s
    exact s
  have mid_count : 2 * good.card ≤ W.card + (W.filter (fun x =>
      2 ≤ (Ga.filter (fun h => h ≠ x.1 ∧ c h = c x.1 ∧ (x.1 ∩ h).card = 2 ∧
        h ≠ x.2 ∧ (x.2 ∩ h).card = 2)).card)).card ∧
      good.card ≤ W.card := by
    let bridges := (Ga ×ˢ (Ga ×ˢ Ga)).filter (fun t => t.1 ∈ good ∧ t.2.1 ∈ nb t.1 ∧ t.2.2 ∈ nb t.1 ∧
      t.2.1 ≠ t.2.2 ∧ (t.2.1 ∩ t.2.2).card ≠ 2)
    have two_good : 2 * good.card ≤ bridges.card := by
      have step : ∀ h ∈ good, 2 ≤ ((Ga ×ˢ Ga).filter (fun p => p.1 ∈ nb h ∧ p.2 ∈ nb h ∧ p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card ≠ 2)).card := by
        intro h hh
        obtain ⟨_, _, w₁, hw1, w₂, hw2, wne, wi⟩ := mem_filter.mp hh
        have m1 : w₁ ∈ Ga := (mem_filter.mp hw1).1
        have m2 : w₂ ∈ Ga := (mem_filter.mp hw2).1
        have p1 : (w₁, w₂) ∈ (Ga ×ˢ Ga).filter (fun p => p.1 ∈ nb h ∧ p.2 ∈ nb h ∧ p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card ≠ 2) :=
          mem_filter.mpr ⟨mem_product.mpr ⟨m1, m2⟩, hw1, hw2, wne, wi⟩
        have p2 : (w₂, w₁) ∈ (Ga ×ˢ Ga).filter (fun p => p.1 ∈ nb h ∧ p.2 ∈ nb h ∧ p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card ≠ 2) :=
          mem_filter.mpr ⟨mem_product.mpr ⟨m2, m1⟩, hw2, hw1, wne.symm, by rwa [inter_comm]⟩
        exact one_lt_card.mpr ⟨(w₁, w₂), p1, (w₂, w₁), p2, fun e => wne (Prod.ext_iff.mp e).1⟩
      have s := sum_le_sum step
      rw [sum_const, smul_eq_mul, mul_comm] at s
      refine s.trans (le_of_eq ?_)
      have ex := card_filter_prod Ga (Ga ×ˢ Ga) (fun h p => h ∈ good ∧ p.1 ∈ nb h ∧ p.2 ∈ nb h ∧ p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card ≠ 2)
      rw [ex, ← sum_filter_add_sum_filter_not Ga (· ∈ good)]
      have z : ∑ h ∈ Ga.filter (· ∉ good), ((Ga ×ˢ Ga).filter (fun p => h ∈ good ∧ p.1 ∈ nb h ∧ p.2 ∈ nb h ∧ p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card ≠ 2)).card = 0 := by
        apply sum_eq_zero; intro h hh; apply card_eq_zero.mpr; apply filter_eq_empty_iff.mpr
        intro p _ ht; exact (mem_filter.mp hh).2 ht.1
      rw [z, add_zero]
      have eqg : Ga.filter (· ∈ good) = good := by
        ext g; simp only [mem_filter]; exact ⟨And.right, fun h => ⟨(mem_filter.mp h).1, h⟩⟩
      rw [eqg]
      apply sum_congr rfl
      intro h hh
      congr 1; ext p; simp only [mem_filter]; exact ⟨fun k => ⟨k.1, hh, k.2⟩, fun k => ⟨k.1, k.2.2⟩⟩
    have proj_sub : ∀ t ∈ bridges, t.2 ∈ W := by
      intro t ht
      obtain ⟨htP, hgood, hw1, hw2, wne, wi⟩ := mem_filter.mp ht
      obtain ⟨ht1, ht2⟩ := mem_product.mp htP
      obtain ⟨tw1, tw2⟩ := mem_product.mp ht2
      obtain ⟨_, _, ch1, _⟩ := mem_filter.mp hw1
      obtain ⟨_, _, ch2, _⟩ := mem_filter.mp hw2
      have i1 : (t.2.1 ∩ t.2.2).card = 1 := by
        have ax1 := (mem_filter.mp tw1).2
        have ax2 := (mem_filter.mp tw2).2
        have pos := card_pos.mpr ⟨a, mem_inter.mpr ⟨ax1, ax2⟩⟩
        have lt3 : (t.2.1 ∩ t.2.2).card < 3 := by
          by_contra! k
          have s1 := eq_of_subset_of_card_le inter_subset_left (by rw [(mem_powersetCard.mp (mem_filter.mp tw1).1).2]; exact k)
          have s2 := eq_of_subset_of_card_le inter_subset_right (by rw [(mem_powersetCard.mp (mem_filter.mp tw2).1).2]; exact k)
          exact wne (s1.symm.trans s2)
        omega
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨ht2, wne.symm, ch2.trans ch1.symm, i1⟩, t.1, ht1, ?_, ?_⟩
      · obtain ⟨hne1, hcol1, hi1⟩ := (mem_filter.mp hw1).2
        exact mem_filter.mpr ⟨ht1, hne1.symm, hcol1.symm, by rwa [inter_comm]⟩
      · obtain ⟨hne2, hcol2, hi2⟩ := (mem_filter.mp hw2).2
        exact mem_filter.mpr ⟨ht1, hne2.symm, hcol2.symm, by rwa [inter_comm]⟩
    let fib (x : Finset α × Finset α) := bridges.filter (fun t => t.2 = x)
    have fib_eq : bridges.card = ∑ x ∈ W, (fib x).card := by
      have sub : bridges ⊆ W.biUnion fib := by
        intro t ht
        exact mem_biUnion.mpr ⟨t.2, proj_sub t ht, mem_filter.mpr ⟨ht, rfl⟩⟩
      have eq : bridges = W.biUnion fib := Subset.antisymm sub (biUnion_subset.mpr fun x _ => filter_subset _ _)
      rw [eq, card_biUnion]
      intro x _ y _ hxy
      dsimp only [Function.onFun]
      rw [disjoint_left]
      intro t hx hy
      exact hxy ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
    have fib_le_two : ∀ x ∈ W, (fib x).card ≤ 2 := by
      intro x hx
      let mids := Ga.filter (fun h => h ≠ x.1 ∧ c h = c x.1 ∧ (x.1 ∩ h).card = 2 ∧ h ≠ x.2 ∧ (x.2 ∩ h).card = 2)
      have inj : (fib x).card ≤ mids.card := by
        apply card_le_card_of_injOn Prod.fst
        · intro t ht
          obtain ⟨htb, htx⟩ := mem_filter.mp ht
          obtain ⟨htP, _, hw1, hw2, _, _⟩ := mem_filter.mp htb
          obtain ⟨ht1, _⟩ := mem_product.mp htP
          obtain ⟨h1n, h1c, h1i⟩ := (mem_filter.mp hw1).2
          obtain ⟨h2n, h2c, h2i⟩ := (mem_filter.mp hw2).2
          dsimp only [mids]
          rw [← htx]
          exact mem_filter.mpr ⟨ht1, h1n.symm, h1c.symm, by rw [inter_comm]; exact h1i,
            h2n.symm, by rw [inter_comm]; exact h2i⟩
        · intro t1 ht1 t2 ht2 eq
          exact Prod.ext eq ((mem_filter.mp ht1).2.trans (mem_filter.mp ht2).2.symm)
      refine inj.trans ?_
      obtain ⟨hxB, _⟩ := mem_filter.mp hx
      obtain ⟨hxP, xne, xcol, xi1⟩ := mem_filter.mp hxB
      obtain ⟨hx1, hx2⟩ := mem_product.mp hxP
      obtain ⟨hx1_3, ax1⟩ := mem_filter.mp hx1
      obtain ⟨hx2_3, ax2⟩ := mem_filter.mp hx2
      have x1X := (mem_powersetCard.mp hx1_3).1
      have x2X := (mem_powersetCard.mp hx2_3).1
      have cx1 : (x.1.erase a).card = 2 := by rw [card_erase_of_mem ax1, (mem_powersetCard.mp hx1_3).2]
      obtain ⟨u, v, uv, huv⟩ := card_eq_two.mp cx1
      have side_one (s : α) (hs : s ∈ x.1.erase a) :
          (mids.filter (fun h => s ∈ h)).card ≤ 1 := by
        have sX : s ∈ X := x1X (erase_subset _ _ hs)
        have as : a ≠ s := (mem_erase.mp hs).1.symm
        have B2 : ({a, s} : Finset α).card = 2 := card_pair as
        have BX : ({a, s} : Finset α) ⊆ X := insert_subset ha (singleton_subset_iff.mpr sX)
        have ef := edge_fiber X {a, s} c (c x.1) B2 (edges _ BX B2 (c x.1))
        have x1in : x.1 ∈ ((X.powersetCard 3).filter ({a, s} ⊆ ·)).filter (fun T => c T = c x.1) := by
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨hx1_3, ?_⟩, rfl⟩
          intro z hz
          rcases mem_insert.mp hz with rfl | hz
          · exact ax1
          · rw [mem_singleton.mp hz]; exact erase_subset _ _ hs
        have sub : mids.filter (fun h => s ∈ h) ⊆
            (((X.powersetCard 3).filter ({a, s} ⊆ ·)).filter (fun T => c T = c x.1)).erase x.1 := by
          intro h hh
          obtain ⟨hhm, sh⟩ := mem_filter.mp hh
          obtain ⟨hhG, hne, hcol, _, _, _⟩ := mem_filter.mp hhm
          obtain ⟨hh3, ah⟩ := mem_filter.mp hhG
          refine mem_erase.mpr ⟨hne, mem_filter.mpr ⟨mem_filter.mpr ⟨hh3, ?_⟩, hcol⟩⟩
          intro z hz
          rcases mem_insert.mp hz with rfl | hz
          · exact ah
          · rwa [mem_singleton.mp hz]
        have le1 := card_le_card sub
        rw [card_erase_of_mem x1in] at le1
        omega
      have sub2 : mids ⊆ mids.filter (fun h => u ∈ h) ∪ mids.filter (fun h => v ∈ h) := by
        intro h hh
        obtain ⟨hhG, _, _, hi1, _, _⟩ := mem_filter.mp hh
        have ah := (mem_filter.mp hhG).2
        have pos : 0 < ((x.1 ∩ h).erase a).card := by rw [card_erase_of_mem (mem_inter.mpr ⟨ax1, ah⟩), hi1]; decide
        obtain ⟨z, hz⟩ := card_pos.mp pos
        have zg : z ∈ x.1.erase a := mem_erase.mpr ⟨(mem_erase.mp hz).1, (mem_inter.mp (mem_erase.mp hz).2).1⟩
        rw [huv] at zg
        rcases mem_insert.mp zg with rfl | zg
        · exact mem_union_left _ (mem_filter.mpr ⟨hh, (mem_inter.mp (mem_erase.mp hz).2).2⟩)
        · rw [mem_singleton.mp zg] at hz
          exact mem_union_right _ (mem_filter.mpr ⟨hh, (mem_inter.mp (mem_erase.mp hz).2).2⟩)
      have s1 := side_one u (by rw [huv]; simp)
      have s2 := side_one v (by rw [huv]; simp)
      exact (card_le_card sub2).trans ((card_union_le _ _).trans (by omega))
    have step1 : ∀ x ∈ W, (fib x).card ≤ 2 := fib_le_two
    have step2 : ∀ x ∈ W, (fib x).card ≤ 1 + if 2 ≤ (Ga.filter (fun h => h ≠ x.1 ∧ c h = c x.1 ∧
        (x.1 ∩ h).card = 2 ∧ h ≠ x.2 ∧ (x.2 ∩ h).card = 2)).card then 1 else 0 := by
      intro x hx
      have f2 := fib_le_two x hx
      split_ifs with h
      · exact f2
      · by_contra! h1
        have exact2 : (fib x).card = 2 := by omega
        obtain ⟨t₁, ht₁, t₂, ht₂, tne⟩ := one_lt_card.mp (by omega : 1 < (fib x).card)
        have m1 : t₁.1 ∈ Ga.filter (fun h => h ≠ x.1 ∧ c h = c x.1 ∧ (x.1 ∩ h).card = 2 ∧ h ≠ x.2 ∧ (x.2 ∩ h).card = 2) := by
          obtain ⟨htb, htx⟩ := mem_filter.mp ht₁
          obtain ⟨htP, _, hw1, hw2, _, _⟩ := mem_filter.mp htb
          obtain ⟨ht1, _⟩ := mem_product.mp htP
          obtain ⟨h1n, h1c, h1i⟩ := (mem_filter.mp hw1).2
          obtain ⟨h2n, h2c, h2i⟩ := (mem_filter.mp hw2).2
          rw [← htx]
          exact mem_filter.mpr ⟨ht1, h1n.symm, h1c.symm, by rw [inter_comm]; exact h1i,
            h2n.symm, by rw [inter_comm]; exact h2i⟩
        have m2 : t₂.1 ∈ Ga.filter (fun h => h ≠ x.1 ∧ c h = c x.1 ∧ (x.1 ∩ h).card = 2 ∧ h ≠ x.2 ∧ (x.2 ∩ h).card = 2) := by
          obtain ⟨htb, htx⟩ := mem_filter.mp ht₂
          obtain ⟨htP, _, hw1, hw2, _, _⟩ := mem_filter.mp htb
          obtain ⟨ht1, _⟩ := mem_product.mp htP
          obtain ⟨h1n, h1c, h1i⟩ := (mem_filter.mp hw1).2
          obtain ⟨h2n, h2c, h2i⟩ := (mem_filter.mp hw2).2
          rw [← htx]
          exact mem_filter.mpr ⟨ht1, h1n.symm, h1c.symm, by rw [inter_comm]; exact h1i,
            h2n.symm, by rw [inter_comm]; exact h2i⟩
        have fne : t₁.1 ≠ t₂.1 := fun e => tne (Prod.ext e ((mem_filter.mp ht₁).2.trans (mem_filter.mp ht₂).2.symm))
        exact h (one_lt_card.mpr ⟨t₁.1, m1, t₂.1, m2, fne⟩)
    have b1 : bridges.card ≤ 2 * W.card := by
      rw [fib_eq]
      calc ∑ x ∈ W, (fib x).card ≤ ∑ _x ∈ W, 2 := sum_le_sum step1
        _ = 2 * W.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have b2 : bridges.card ≤ W.card + (W.filter (fun x =>
        2 ≤ (Ga.filter (fun h => h ≠ x.1 ∧ c h = c x.1 ∧ (x.1 ∩ h).card = 2 ∧
          h ≠ x.2 ∧ (x.2 ∩ h).card = 2)).card)).card := by
      rw [fib_eq]
      calc ∑ x ∈ W, (fib x).card ≤ ∑ x ∈ W, (1 + if 2 ≤ (Ga.filter (fun h => h ≠ x.1 ∧ c h = c x.1 ∧
            (x.1 ∩ h).card = 2 ∧ h ≠ x.2 ∧ (x.2 ∩ h).card = 2)).card then 1 else 0) := sum_le_sum step2
        _ = W.card + (W.filter (fun x => 2 ≤ (Ga.filter (fun h => h ≠ x.1 ∧ c h = c x.1 ∧
            (x.1 ∩ h).card = 2 ∧ h ≠ x.2 ∧ (x.2 ∩ h).card = 2)).card)).card := by
          rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← card_filter]
    omega
  have two_mid_bound : (W.filter (fun x => 2 ≤ (Ga.filter (fun h => h ≠ x.1 ∧ c h = c x.1 ∧
      (x.1 ∩ h).card = 2 ∧ h ≠ x.2 ∧ (x.2 ∩ h).card = 2)).card)).card ≤ 4 * Ia := by
    let Cyc := ((X.erase a).powersetCard 4).filter (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : α,
      Q = {b₁, b₂, b₃, b₄} ∧ c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧
      c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r)
    let W2 := W.filter (fun x => 2 ≤ (Ga.filter (fun h => h ≠ x.1 ∧ c h = c x.1 ∧
      (x.1 ∩ h).card = 2 ∧ h ≠ x.2 ∧ (x.2 ∩ h).card = 2)).card)
    have fiber : ∀ x ∈ W2, ((x.1 ∪ x.2).erase a) ∈ Cyc ∧
        x ∈ (Ga ×ˢ Ga).filter (fun z => z.2 ≠ z.1 ∧ c z.2 = c z.1 ∧ (z.1 ∩ z.2).card = 1 ∧
          z.1 ∪ z.2 = insert a ((x.1 ∪ x.2).erase a) ∧
          2 ≤ (Ga.filter (fun h => h ≠ z.1 ∧ c h = c z.1 ∧ (z.1 ∩ h).card = 2 ∧
            h ≠ z.2 ∧ (z.2 ∩ h).card = 2)).card) := by
      intro x hx
      obtain ⟨hxW, hx2⟩ := mem_filter.mp hx
      obtain ⟨hxB, _⟩ := mem_filter.mp hxW
      obtain ⟨hxP, xne, xcol, xi1⟩ := mem_filter.mp hxB
      obtain ⟨hx1, hx2'⟩ := mem_product.mp hxP
      obtain ⟨hx1_3, ax1⟩ := mem_filter.mp hx1
      obtain ⟨hx2_3, ax2⟩ := mem_filter.mp hx2'
      have aun : a ∈ x.1 ∪ x.2 := mem_union_left _ ax1
      have cQ : ((x.1 ∪ x.2).erase a).card = 4 := by
        rw [card_erase_of_mem aun]
        have cu := card_union_add_card_inter x.1 x.2
        rw [(mem_powersetCard.mp hx1_3).2, (mem_powersetCard.mp hx2_3).2, xi1] at cu
        omega
      have Qsub : (x.1 ∪ x.2).erase a ⊆ X.erase a := by
        intro z hz
        obtain ⟨az, zun⟩ := mem_erase.mp hz
        refine mem_erase.mpr ⟨az, ?_⟩
        rcases mem_union.mp zun with zx1 | zx2
        · exact (mem_powersetCard.mp hx1_3).1 zx1
        · exact (mem_powersetCard.mp hx2_3).1 zx2
      have hQ : (x.1 ∪ x.2).erase a ∈ (X.erase a).powersetCard 4 := mem_powersetCard.mpr ⟨Qsub, cQ⟩
      have hM2 := cyc_middles_le_four X c edges ha hQ
      have xin : x ∈ (Ga ×ˢ Ga).filter (fun z => z.2 ≠ z.1 ∧ c z.2 = c z.1 ∧ (z.1 ∩ z.2).card = 1 ∧
          z.1 ∪ z.2 = insert a ((x.1 ∪ x.2).erase a) ∧
          2 ≤ (Ga.filter (fun h => h ≠ z.1 ∧ c h = c z.1 ∧ (z.1 ∩ h).card = 2 ∧
            h ≠ z.2 ∧ (z.2 ∩ h).card = 2)).card) :=
        mem_filter.mpr ⟨hxP, xne, xcol, xi1, (insert_erase aun).symm, hx2⟩
      exact ⟨mem_filter.mpr ⟨hQ, hM2.2 ⟨x, xin⟩⟩, xin⟩
    have subU : W2 ⊆ Cyc.biUnion (fun Q => (Ga ×ˢ Ga).filter (fun z => z.2 ≠ z.1 ∧ c z.2 = c z.1 ∧
        (z.1 ∩ z.2).card = 1 ∧ z.1 ∪ z.2 = insert a Q ∧
        2 ≤ (Ga.filter (fun h => h ≠ z.1 ∧ c h = c z.1 ∧ (z.1 ∩ h).card = 2 ∧
          h ≠ z.2 ∧ (z.2 ∩ h).card = 2)).card)) := by
      intro x hx
      obtain ⟨h1, h2⟩ := fiber x hx
      exact mem_biUnion.mpr ⟨(x.1 ∪ x.2).erase a, h1, h2⟩
    refine (card_le_card subU).trans (card_biUnion_le.trans ?_)
    calc ∑ Q ∈ Cyc, ((Ga ×ˢ Ga).filter (fun z => z.2 ≠ z.1 ∧ c z.2 = c z.1 ∧
          (z.1 ∩ z.2).card = 1 ∧ z.1 ∪ z.2 = insert a Q ∧
          2 ≤ (Ga.filter (fun h => h ≠ z.1 ∧ c h = c z.1 ∧ (z.1 ∩ h).card = 2 ∧
            h ≠ z.2 ∧ (z.2 ∩ h).card = 2)).card)).card
        ≤ ∑ _Q ∈ Cyc, 4 := sum_le_sum fun Q hQ => (cyc_middles_le_four X c edges ha (mem_filter.mp hQ).1).1
      _ = 4 * Ia := by
        have hIa : Cyc.card = Ia := rfl
        rw [sum_const, smul_eq_mul, mul_comm, hIa]
  dsimp only [Ia, Ga, nb, good, tri, Ba, A_set, W] at *
  omega

lemma adj_upper (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2) :
    ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
      (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)).card ≤ 22644 := by
  let A_set := (X.powersetCard 3 ×ˢ X.powersetCard 3).filter
    (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)
  let B_fib (B : Finset α) := A_set.filter (fun x => x.1 ∩ x.2 = B)
  have subU : A_set ⊆ (X.powersetCard 2).biUnion B_fib := by
    intro x hx
    obtain ⟨hxP, _, _, hi2⟩ := mem_filter.mp hx
    obtain ⟨hx1, _⟩ := mem_product.mp hxP
    exact mem_biUnion.mpr ⟨x.1 ∩ x.2, mem_powersetCard.mpr
      ⟨inter_subset_left.trans (mem_powersetCard.mp hx1).1, hi2⟩, mem_filter.mpr ⟨hx, rfl⟩⟩
  have c2 : (X.powersetCard 2).card = 666 := by rw [card_powersetCard, hX]; decide
  have perB : ∀ B ∈ X.powersetCard 2, (B_fib B).card ≤ 34 := by
    intro B hB
    obtain ⟨BX, B2⟩ := mem_powersetCard.mp hB
    let P_B := ((X \ B) ×ˢ (X \ B)).filter (fun p => p.2 ≠ p.1 ∧ c (insert p.2 B) = c (insert p.1 B))
    let S := (X \ B).filter (fun z => ∃ w ∈ X \ B, w ≠ z ∧ c (insert w B) = c (insert z B))
    have sub_img : B_fib B ⊆ P_B.image (fun p => (insert p.1 B, insert p.2 B)) := by
      intro x hx
      obtain ⟨hxA, hxint⟩ := mem_filter.mp hx
      obtain ⟨hxP, xne, xcol, _⟩ := mem_filter.mp hxA
      obtain ⟨hx1, hx2⟩ := mem_product.mp hxP
      have Bsub1 : B ⊆ x.1 := hxint ▸ inter_subset_left
      have Bsub2 : B ⊆ x.2 := hxint ▸ inter_subset_right
      have c1 : (x.1 \ B).card = 1 := by rw [card_sdiff_of_subset Bsub1, (mem_powersetCard.mp hx1).2, B2]
      have c2 : (x.2 \ B).card = 1 := by rw [card_sdiff_of_subset Bsub2, (mem_powersetCard.mp hx2).2, B2]
      obtain ⟨z1, hz1⟩ := card_eq_one.mp c1
      obtain ⟨z2, hz2⟩ := card_eq_one.mp c2
      have z1m : z1 ∈ x.1 \ B := hz1 ▸ mem_singleton_self z1
      have z2m : z2 ∈ x.2 \ B := hz2 ▸ mem_singleton_self z2
      have z1XB : z1 ∈ X \ B := mem_sdiff.mpr ⟨(mem_powersetCard.mp hx1).1 (mem_sdiff.mp z1m).1, (mem_sdiff.mp z1m).2⟩
      have z2XB : z2 ∈ X \ B := mem_sdiff.mpr ⟨(mem_powersetCard.mp hx2).1 (mem_sdiff.mp z2m).1, (mem_sdiff.mp z2m).2⟩
      have eq1 : insert z1 B = x.1 := by
        ext t; simp only [mem_insert]
        constructor
        · rintro (rfl | tB); exact (mem_sdiff.mp z1m).1; exact Bsub1 tB
        · intro tx; by_cases tB : t ∈ B; right; exact tB
          left; have : t ∈ x.1 \ B := mem_sdiff.mpr ⟨tx, tB⟩; rw [hz1, mem_singleton] at this; exact this
      have eq2 : insert z2 B = x.2 := by
        ext t; simp only [mem_insert]
        constructor
        · rintro (rfl | tB); exact (mem_sdiff.mp z2m).1; exact Bsub2 tB
        · intro tx; by_cases tB : t ∈ B; right; exact tB
          left; have : t ∈ x.2 \ B := mem_sdiff.mpr ⟨tx, tB⟩; rw [hz2, mem_singleton] at this; exact this
      have zne : z2 ≠ z1 := fun e => xne (by rw [← eq1, ← eq2, e])
      exact mem_image.mpr ⟨(z1, z2), mem_filter.mpr ⟨mem_product.mpr ⟨z1XB, z2XB⟩, zne,
        by rw [eq1, eq2]; exact xcol⟩, Prod.ext eq1 eq2⟩
    have inj : P_B.card ≤ S.card := by
      apply card_le_card_of_injOn Prod.fst
      · intro p hp
        obtain ⟨hpP, pne, pcol⟩ := mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := mem_product.mp hpP
        exact mem_filter.mpr ⟨hp1, p.2, hp2, pne, pcol⟩
      · intro p1 hp1 p2 hp2 heq
        obtain ⟨hp1P, p1ne, p1col⟩ := mem_filter.mp hp1
        obtain ⟨hp2P, p2ne, p2col⟩ := mem_filter.mp hp2
        obtain ⟨hp11, hp12⟩ := mem_product.mp hp1P
        obtain ⟨hp21, hp22⟩ := mem_product.mp hp2P
        by_contra hne
        have p12ne : p1.2 ≠ p2.2 := fun e => hne (Prod.ext heq e)
        have sub3 : ({p1.1, p1.2, p2.2} : Finset α) ⊆ (X \ B).filter (fun z => c (insert z B) = c (insert p1.1 B)) := by
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact mem_filter.mpr ⟨hp11, rfl⟩
          · exact mem_filter.mpr ⟨hp12, p1col⟩
          · exact mem_filter.mpr ⟨hp22, by rw [← heq] at p2col; exact p2col⟩
        have c3 := card_le_card sub3
        rw [card_eq_three.mpr ⟨p1.1, p1.2, p2.2, p1ne.symm, (heq ▸ p2ne.symm), p12ne, rfl⟩] at c3
        have := edges B BX B2 (c (insert p1.1 B))
        omega
    have S_even : 2 ∣ S.card := by
      let R := S.image (fun z => c (insert z B))
      have S_part : S = R.biUnion (fun r => S.filter (fun z => c (insert z B) = r)) := by
        ext z; simp only [R, mem_biUnion, mem_image, mem_filter]
        exact ⟨fun hz => ⟨c (insert z B), ⟨z, hz, rfl⟩, hz, rfl⟩, fun ⟨_, _, hz, _⟩ => hz⟩
      have each2 : ∀ r ∈ R, (S.filter (fun z => c (insert z B) = r)).card = 2 := by
        intro r hr
        obtain ⟨z, hz, rfl⟩ := mem_image.mp hr
        obtain ⟨hzXB, w, hwXB, wz, wcol⟩ := mem_filter.mp hz
        have hwS : w ∈ S := mem_filter.mpr ⟨hwXB, z, hzXB, wz.symm, wcol.symm⟩
        have sub2 : ({z, w} : Finset α) ⊆ S.filter (fun t => c (insert t B) = c (insert z B)) := by
          intro t ht; rcases mem_insert.mp ht with rfl | ht
          · exact mem_filter.mpr ⟨hz, rfl⟩
          · rw [mem_singleton.mp ht]; exact mem_filter.mpr ⟨hwS, wcol⟩
        have sup2 : S.filter (fun t => c (insert t B) = c (insert z B)) ⊆
            (X \ B).filter (fun t => c (insert t B) = c (insert z B)) :=
          filter_subset_filter _ (filter_subset _ _)
        have le2 := (card_le_card sup2).trans (edges B BX B2 (c (insert z B)))
        have ge2 := card_le_card sub2
        rw [card_pair wz.symm] at ge2
        omega
      rw [S_part, card_biUnion]
      · rw [sum_congr rfl each2, sum_const, smul_eq_mul]; exact dvd_mul_left 2 _
      · intro r1 _ r2 _ hr12; dsimp only [Function.onFun]; rw [disjoint_left]; intro z hz1 hz2
        exact hr12 ((mem_filter.mp hz1).2.symm.trans (mem_filter.mp hz2).2)
    have Sle : S.card ≤ 35 := by
      refine (card_le_card (filter_subset _ _)).trans ?_
      rw [card_sdiff_of_subset BX, hX, B2]
    obtain ⟨k, hk⟩ := S_even
    exact (card_le_card sub_img).trans (card_image_le.trans (inj.trans (by omega)))
  refine (card_le_card subU).trans (card_biUnion_le.trans ?_)
  calc ∑ B ∈ X.powersetCard 2, (B_fib B).card
      ≤ ∑ _B ∈ X.powersetCard 2, 34 := sum_le_sum perB
    _ = 22644 := by rw [sum_const, c2, smul_eq_mul]

lemma adj_lower4 (X : Finset α) (c : Finset α → ℝ) :
    let pairs (Q : Finset α) := ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card
    let D4 := ((X.powersetCard 4).filter (fun Q => 1 ≤ pairs Q)).card
    let M := ((X.powersetCard 4).filter (fun Q => 4 ≤ pairs Q)).card
    let d3 := ((X.powersetCard 4).filter (fun Q => 6 ≤ pairs Q)).card
    2 * D4 + 2 * M + 2 * d3 ≤
      ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)).card := by
  dsimp only
  let pairs (Q : Finset α) := ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card
  let A_set := (X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)
  have subU : A_set ⊆ (X.powersetCard 4).biUnion (fun Q =>
      ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1))) := by
    intro x hx
    obtain ⟨hxP, xne, xcol, xi2⟩ := mem_filter.mp hx
    obtain ⟨hx1, hx2⟩ := mem_product.mp hxP
    obtain ⟨x1X, x1_3⟩ := mem_powersetCard.mp hx1
    obtain ⟨x2X, x2_3⟩ := mem_powersetCard.mp hx2
    have cu := card_union_add_card_inter x.1 x.2
    refine mem_biUnion.mpr ⟨x.1 ∪ x.2, mem_powersetCard.mpr ⟨union_subset x1X x2X, by omega⟩, ?_⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_union_left, x1_3⟩,
      mem_powersetCard.mpr ⟨subset_union_right, x2_3⟩⟩, xne, xcol⟩
  have supU : (X.powersetCard 4).biUnion (fun Q =>
      ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1))) ⊆ A_set := by
    intro x hx
    obtain ⟨Q, hQ, hxQ⟩ := mem_biUnion.mp hx
    obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQ
    obtain ⟨hxP, xne, xcol⟩ := mem_filter.mp hxQ
    obtain ⟨hx1, hx2⟩ := mem_product.mp hxP
    obtain ⟨x1Q, x1_3⟩ := mem_powersetCard.mp hx1
    obtain ⟨x2Q, x2_3⟩ := mem_powersetCard.mp hx2
    have cu := card_union_add_card_inter x.1 x.2
    have ule : (x.1 ∪ x.2).card ≤ 4 := (card_le_card (union_subset x1Q x2Q)).trans Q4.le
    have lt3 : (x.1 ∩ x.2).card < 3 := by
      by_contra! k
      have s1 := eq_of_subset_of_card_le inter_subset_left (by rw [x1_3]; exact k)
      have s2 := eq_of_subset_of_card_le inter_subset_right (by rw [x2_3]; exact k)
      exact xne (s2.symm.trans s1)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨x1Q.trans QX, x1_3⟩,
      mem_powersetCard.mpr ⟨x2Q.trans QX, x2_3⟩⟩, xne, xcol, by omega⟩
  have disj : Set.PairwiseDisjoint (↑(X.powersetCard 4) : Set (Finset α))
      (fun Q => (Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)) := by
    intro Q1 hQ1 Q2 hQ2 hne
    dsimp only [Function.onFun]
    rw [disjoint_left]
    intro x hx1 hx2
    obtain ⟨hx1P, xne, _⟩ := mem_filter.mp hx1
    obtain ⟨hx2P, _, _⟩ := mem_filter.mp hx2
    obtain ⟨s1, t1⟩ := mem_product.mp hx1P
    obtain ⟨s2, t2⟩ := mem_product.mp hx2P
    have s1Q := (mem_powersetCard.mp s1).1; have t1Q := (mem_powersetCard.mp t1).1
    have s2Q := (mem_powersetCard.mp s2).1; have t2Q := (mem_powersetCard.mp t2).1
    have cu := card_union_add_card_inter x.1 x.2
    have c1 := (mem_powersetCard.mp s1).2; have c2 := (mem_powersetCard.mp t1).2
    have lt3 : (x.1 ∩ x.2).card < 3 := by
      by_contra! k
      exact xne ((eq_of_subset_of_card_le inter_subset_right (by rw [c2]; exact k)).symm.trans
        (eq_of_subset_of_card_le inter_subset_left (by rw [c1]; exact k)))
    have u4 : (x.1 ∪ x.2).card = 4 := by
      have := (card_le_card (union_subset s1Q t1Q)).trans (mem_powersetCard.mp hQ1).2.le
      omega
    have e1 : x.1 ∪ x.2 = Q1 := eq_of_subset_of_card_le (union_subset s1Q t1Q) (by rw [u4, (mem_powersetCard.mp hQ1).2])
    have e2 : x.1 ∪ x.2 = Q2 := eq_of_subset_of_card_le (union_subset s2Q t2Q) (by rw [u4, (mem_powersetCard.mp hQ2).2])
    exact hne (e1.symm.trans e2)
  have Aeq : A_set.card = ∑ Q ∈ X.powersetCard 4, pairs Q := by
    rw [Subset.antisymm subU supU, card_biUnion disj]
  rw [Aeq]
  have even_pairs : ∀ Q, 2 ∣ pairs Q := by
    intro Q
    let P := (Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)
    have c1_sum : P.card = ∑ s ∈ Q.powersetCard 3, ((Q.powersetCard 3).filter (fun t => t ≠ s ∧ c t = c s)).card := by
      rw [card_filter_prod (Q.powersetCard 3) (Q.powersetCard 3) (fun s t => t ≠ s ∧ c t = c s)]
    have even_col : P.card = ∑ r ∈ (Q.powersetCard 3).image c,
        ((Q.powersetCard 3).filter (fun s => c s = r)).card *
        (((Q.powersetCard 3).filter (fun s => c s = r)).card - 1) := by
      rw [c1_sum]
      have partQ : Q.powersetCard 3 = ((Q.powersetCard 3).image c).biUnion
          (fun r => (Q.powersetCard 3).filter (fun s => c s = r)) := by
        ext s; simp only [mem_biUnion, mem_image, mem_filter]
        exact ⟨fun hs => ⟨c s, ⟨s, hs, rfl⟩, hs, rfl⟩, fun ⟨_, _, hs, _⟩ => hs⟩
      have disjQ : Set.PairwiseDisjoint (↑((Q.powersetCard 3).image c) : Set ℝ)
          (fun r => (Q.powersetCard 3).filter (fun s => c s = r)) := by
        intro r1 _ r2 _ hne; dsimp only [Function.onFun]; rw [disjoint_left]; intro s h1 h2
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      nth_rw 1 [partQ]
      rw [sum_biUnion disjQ]
      apply sum_congr rfl
      intro r _
      have eq_k : ∀ s ∈ (Q.powersetCard 3).filter (fun s => c s = r),
          ((Q.powersetCard 3).filter (fun t => t ≠ s ∧ c t = c s)).card =
          ((Q.powersetCard 3).filter (fun t => c t = r)).card - 1 := by
        intro s hs
        have hsr := (mem_filter.mp hs).2
        have e : (Q.powersetCard 3).filter (fun t => t ≠ s ∧ c t = c s) =
            ((Q.powersetCard 3).filter (fun t => c t = r)).erase s := by
          ext t; simp only [mem_filter, mem_erase]; rw [hsr]; tauto
        rw [e, card_erase_of_mem hs]
      rw [sum_congr rfl eq_k, sum_const, smul_eq_mul]
    change 2 ∣ P.card
    rw [even_col]
    apply Finset.dvd_sum
    intro r _
    rcases Nat.even_or_odd ((Q.powersetCard 3).filter (fun s => c s = r)).card with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk]; exact dvd_mul_of_dvd_left ⟨k, by ring⟩ _
    · refine dvd_mul_of_dvd_right ⟨k, ?_⟩ _; rw [hk]; omega
  have term : ∀ Q ∈ X.powersetCard 4,
      (if 1 ≤ pairs Q then 2 else 0) + (if 4 ≤ pairs Q then 2 else 0) + (if 6 ≤ pairs Q then 2 else 0) ≤ pairs Q := by
    intro Q _
    obtain ⟨k, hk⟩ := even_pairs Q
    rw [hk]
    rcases le_or_gt k 0 with h0 | h0
    · have : k = 0 := by omega
      subst k; simp
    · rcases le_or_gt k 1 with h1 | h1
      · have : k = 1 := by omega
        subst k; simp
      · rcases le_or_gt k 2 with h2 | h2
        · have : k = 2 := by omega
          subst k; simp
        · split_ifs <;> omega
  have s := sum_le_sum term
  simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul] at s
  dsimp only [pairs] at s
  simp only [mul_comm _ 2] at s
  omega

lemma tri_bound (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2) :
    let P3 := X.powersetCard 3
    ((X ×ˢ P3).filter (fun x => x.1 ∈ x.2 ∧
      2 ≤ ((P3.filter (x.1 ∈ ·)).filter (fun w => w ≠ x.2 ∧ c w = c x.2 ∧ (x.2 ∩ w).card = 2)).card ∧
      ¬ ∃ w₁ ∈ (P3.filter (x.1 ∈ ·)).filter (fun w => w ≠ x.2 ∧ c w = c x.2 ∧ (x.2 ∩ w).card = 2),
        ∃ w₂ ∈ (P3.filter (x.1 ∈ ·)).filter (fun w => w ≠ x.2 ∧ c w = c x.2 ∧ (x.2 ∩ w).card = 2),
          w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)).card
    ≤ 16 * ((X.powersetCard 4).filter (fun Q =>
      6 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)).card := by
  dsimp only
  let P3 := X.powersetCard 3
  let Tset := (X ×ˢ P3).filter (fun x => x.1 ∈ x.2 ∧
    2 ≤ ((P3.filter (x.1 ∈ ·)).filter (fun w => w ≠ x.2 ∧ c w = c x.2 ∧ (x.2 ∩ w).card = 2)).card ∧
    ¬ ∃ w₁ ∈ (P3.filter (x.1 ∈ ·)).filter (fun w => w ≠ x.2 ∧ c w = c x.2 ∧ (x.2 ∩ w).card = 2),
      ∃ w₂ ∈ (P3.filter (x.1 ∈ ·)).filter (fun w => w ≠ x.2 ∧ c w = c x.2 ∧ (x.2 ∩ w).card = 2),
        w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)
  let D3 := (X.powersetCard 4).filter (fun Q =>
    6 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)
  have subU : Tset ⊆ D3.biUnion (fun Q => Q ×ˢ Q.powersetCard 3) := by
    intro x hx
    obtain ⟨hxP, ax2, deg2, not_disj⟩ := mem_filter.mp hx
    obtain ⟨hxX, hx2P⟩ := mem_product.mp hxP
    obtain ⟨w₁, hw1, w₂, hw2, wne⟩ := one_lt_card.mp (by omega : 1 < ((P3.filter (x.1 ∈ ·)).filter
      (fun w => w ≠ x.2 ∧ c w = c x.2 ∧ (x.2 ∩ w).card = 2)).card)
    have wi2 : (w₁ ∩ w₂).card = 2 := by
      by_contra h
      exact not_disj ⟨w₁, hw1, w₂, hw2, wne, h⟩
    obtain ⟨hw1G, w1ne, w1c, w1i⟩ := mem_filter.mp hw1
    obtain ⟨hw2G, w2ne, w2c, w2i⟩ := mem_filter.mp hw2
    obtain ⟨hw1P, aw1⟩ := mem_filter.mp hw1G
    obtain ⟨hw2P, aw2⟩ := mem_filter.mp hw2G
    let Q := x.2 ∪ w₁
    have hx2_c : x.2.card = 3 := (mem_powersetCard.mp hx2P).2
    have hw1_c : w₁.card = 3 := (mem_powersetCard.mp hw1P).2
    have cQ : Q.card = 4 := by
      have cu := card_union_add_card_inter x.2 w₁
      dsimp [Q]; omega
    have QX : Q ⊆ X := union_subset (mem_powersetCard.mp hx2P).1 (mem_powersetCard.mp hw1P).1
    have inter_ne : ∀ S T : Finset α, S ∈ P3 → T ∈ P3 → x.1 ∈ S → x.1 ∈ T → (S ∩ T).card = 2 →
        (S.erase x.1 ∩ T.erase x.1).card = 1 := by
      intro S T _ _ aS aT hST
      have eq_er : S.erase x.1 ∩ T.erase x.1 = (S ∩ T).erase x.1 := by
        ext z; simp only [mem_inter, mem_erase]; tauto
      rw [eq_er, card_erase_of_mem (mem_inter.mpr ⟨aS, aT⟩), hST]
    have i_x2w2 := inter_ne x.2 w₂ hx2P hw2P ax2 aw2 w2i
    have i_w1w2 := inter_ne w₁ w₂ hw1P hw2P aw1 aw2 wi2
    obtain ⟨u, hu⟩ := card_eq_one.mp i_x2w2
    obtain ⟨v, hv⟩ := card_eq_one.mp i_w1w2
    have uv : u ≠ v := by
      intro e; subst e
      have ux2 : u ∈ x.2 := erase_subset _ _ (mem_inter.mp (hu ▸ mem_singleton_self u)).1
      have uw1 : u ∈ w₁ := erase_subset _ _ (mem_inter.mp (hv ▸ mem_singleton_self u)).1
      have uw2 : u ∈ w₂ := erase_subset _ _ (mem_inter.mp (hu ▸ mem_singleton_self u)).2
      have au : x.1 ≠ u := (mem_erase.mp (mem_inter.mp (hu ▸ mem_singleton_self u)).1).1.symm
      have uX : u ∈ X := (mem_powersetCard.mp hx2P).1 ux2
      have B2 : ({x.1, u} : Finset α).card = 2 := card_pair au
      have BX : ({x.1, u} : Finset α) ⊆ X := insert_subset hxX (singleton_subset_iff.mpr uX)
      have ef := edge_fiber X {x.1, u} c (c x.2) B2 (edges _ BX B2 (c x.2))
      have mem_f (T : Finset α) (hT : T ∈ P3) (aT : x.1 ∈ T) (uT : u ∈ T) (cT : c T = c x.2) :
          T ∈ ((X.powersetCard 3).filter ({x.1, u} ⊆ ·)).filter (fun S => c S = c x.2) := by
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨hT, ?_⟩, cT⟩
        intro z hz; rcases mem_insert.mp hz with rfl | hz
        · exact aT
        · rwa [mem_singleton.mp hz]
      have sub3 : ({x.2, w₁, w₂} : Finset (Finset α)) ⊆
          ((X.powersetCard 3).filter ({x.1, u} ⊆ ·)).filter (fun S => c S = c x.2) := by
        intro S hS; simp only [mem_insert, mem_singleton] at hS
        rcases hS with h | h | h <;> rw [h]
        · exact mem_f x.2 hx2P ax2 ux2 rfl
        · exact mem_f w₁ hw1P aw1 uw1 w1c
        · exact mem_f w₂ hw2P aw2 uw2 w2c
      have c3 := card_le_card sub3
      rw [card_eq_three.mpr ⟨x.2, w₁, w₂, w1ne.symm, w2ne.symm, wne, rfl⟩] at c3
      omega
    have e_w2 : (w₂.erase x.1).card = 2 := by rw [card_erase_of_mem aw2, (mem_powersetCard.mp hw2P).2]
    have w2subQ : w₂ ⊆ Q := by
      have eq_uv : ({u, v} : Finset α) = w₂.erase x.1 := by
        apply eq_of_subset_of_card_le
        · intro t ht; rcases mem_insert.mp ht with rfl | ht
          · exact (mem_inter.mp (hu ▸ mem_singleton_self _)).2
          · rw [mem_singleton.mp ht]; exact (mem_inter.mp (hv ▸ mem_singleton_self _)).2
        · rw [card_pair uv, e_w2]
      intro z hz
      by_cases za : z = x.1
      · subst za; exact mem_union_left _ ax2
      · have hz2 : z ∈ ({u, v} : Finset α) := eq_uv.symm ▸ mem_erase.mpr ⟨za, hz⟩
        rcases mem_insert.mp hz2 with rfl | h
        · exact mem_union_left _ (erase_subset _ _ (mem_inter.mp (hu ▸ mem_singleton_self _)).1)
        · rw [mem_singleton.mp h]
          exact mem_union_right _ (erase_subset _ _ (mem_inter.mp (hv ▸ mem_singleton_self _)).1)
    have x2m : x.2 ∈ Q.powersetCard 3 := mem_powersetCard.mpr ⟨subset_union_left, (mem_powersetCard.mp hx2P).2⟩
    have w1m : w₁ ∈ Q.powersetCard 3 := mem_powersetCard.mpr ⟨subset_union_right, (mem_powersetCard.mp hw1P).2⟩
    have w2m : w₂ ∈ Q.powersetCard 3 := mem_powersetCard.mpr ⟨w2subQ, (mem_powersetCard.mp hw2P).2⟩
    have sub6 : ({(x.2, w₁), (w₁, x.2), (x.2, w₂), (w₂, x.2), (w₁, w₂), (w₂, w₁)} :
        Finset (Finset α × Finset α)) ⊆
        (Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun p => p.2 ≠ p.1 ∧ c p.2 = c p.1) := by
      intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨x2m, w1m⟩, w1ne, w1c⟩
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨w1m, x2m⟩, w1ne.symm, w1c.symm⟩
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨x2m, w2m⟩, w2ne, w2c⟩
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨w2m, x2m⟩, w2ne.symm, w2c.symm⟩
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨w1m, w2m⟩, wne.symm, w2c.trans w1c.symm⟩
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨w2m, w1m⟩, wne, w1c.trans w2c.symm⟩
    have c6 : ({(x.2, w₁), (w₁, x.2), (x.2, w₂), (w₂, x.2), (w₁, w₂), (w₂, w₁)} :
        Finset (Finset α × Finset α)).card = 6 := by
      have hn1 := w1ne; have hn2 := w1ne.symm; have hn3 := w2ne; have hn4 := w2ne.symm
      have hn5 := wne; have hn6 := wne.symm
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_pair]
      · intro k; exact hn5 (Prod.ext_iff.mp k).1
      all_goals simp only [mem_insert, mem_singleton, Prod.ext_iff, not_or]; tauto
    have qD3 : Q ∈ D3 := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨QX, cQ⟩, by rw [← c6]; exact card_le_card sub6⟩
    exact mem_biUnion.mpr ⟨Q, qD3, mem_product.mpr ⟨subset_union_left ax2, x2m⟩⟩
  refine (card_le_card subU).trans (card_biUnion_le.trans ?_)
  calc ∑ Q ∈ D3, (Q ×ˢ Q.powersetCard 3).card
      ≤ ∑ _Q ∈ D3, 16 := sum_le_sum fun Q hQ => by
          rw [card_product, card_powersetCard, (mem_powersetCard.mp (mem_filter.mp hQ).1).2]
          decide
    _ = 16 * D3.card := by rw [sum_const, smul_eq_mul, mul_comm]

lemma sum_A_eq (X : Finset α) (c : Finset α → ℝ) :
    let Ga (a : α) := (X.powersetCard 3).filter (a ∈ ·)
    2 * ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
      (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)).card =
    ∑ a ∈ X, ∑ g ∈ Ga a, ((Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)).card := by
  dsimp only
  let Ga (a : α) := (X.powersetCard 3).filter (a ∈ ·)
  have step (a : α) : ∑ g ∈ Ga a, ((Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)).card =
      ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
        (fun x => a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2)).card := by
    rw [card_filter_prod (X.powersetCard 3) (X.powersetCard 3)
      (fun g w => a ∈ g ∧ a ∈ w ∧ g ≠ w ∧ c g = c w ∧ (g ∩ w).card = 2)]
    rw [← sum_filter_add_sum_filter_not (X.powersetCard 3) (a ∈ ·)]
    have z : ∑ g ∈ (X.powersetCard 3).filter (fun g => ¬ a ∈ g),
        ((X.powersetCard 3).filter (fun w => a ∈ g ∧ a ∈ w ∧ g ≠ w ∧ c g = c w ∧ (g ∩ w).card = 2)).card = 0 := by
      apply sum_eq_zero; intro g hg; apply card_eq_zero.mpr; apply filter_eq_empty_iff.mpr
      intro x _ h; exact (mem_filter.mp hg).2 h.1
    rw [z, add_zero]
    apply sum_congr rfl; intro g hg
    have ag : a ∈ g := (mem_filter.mp hg).2
    congr 1; ext w; simp only [Ga, mem_filter]
    exact ⟨fun h => ⟨h.1.1, ag, h.1.2, h.2.1.symm, h.2.2.1.symm, h.2.2.2⟩,
      fun h => ⟨⟨h.1, h.2.2.1⟩, h.2.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2⟩⟩
  have step' : ∀ a, ∑ g ∈ Ga a, ((Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)).card =
      ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
        (fun x => a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2)).card := step
  rw [sum_congr rfl (fun a _ => step' a)]
  rw [exchange X (X.powersetCard 3 ×ˢ X.powersetCard 3)
    (fun a x => a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2)]
  rw [card_eq_sum_ones, mul_sum]
  rw [← sum_filter_add_sum_filter_not (X.powersetCard 3 ×ˢ X.powersetCard 3)
    (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)]
  have z2 : ∑ x ∈ (X.powersetCard 3 ×ˢ X.powersetCard 3).filter
      (fun x => ¬ (x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)),
      (X.filter (fun a => a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2)).card = 0 := by
    apply sum_eq_zero; intro x hx; apply card_eq_zero.mpr; apply filter_eq_empty_iff.mpr
    intro a _ h; exact (mem_filter.mp hx).2 ⟨h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2⟩
  rw [z2, add_zero]
  apply sum_congr rfl
  intro x hx
  obtain ⟨hxP, xne, xcol, xi2⟩ := mem_filter.mp hx
  obtain ⟨hx1, _⟩ := mem_product.mp hxP
  have eqi : X.filter (fun a => a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2) =
      x.1 ∩ x.2 := by
    ext a; simp only [mem_filter, mem_inter]
    exact ⟨fun h => ⟨h.2.1, h.2.2.1⟩,
      fun h => ⟨(mem_powersetCard.mp hx1).1 h.1, h.1, h.2, xne.symm, xcol.symm, xi2⟩⟩
  rw [eqi, xi2, mul_one]

lemma sum_e_le (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2) :
    let Ga (a : α) := (X.powersetCard 3).filter (a ∈ ·)
    let A_ord := ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
      (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)).card
    (∑ a ∈ X, ∑ g ∈ Ga a, (((Ga a).filter (fun q => c q = c g)).card - 1)) + 18 * (22644 - A_ord) ≤ 803862 := by
  dsimp only
  let Ga (a : α) := (X.powersetCard 3).filter (a ∈ ·)
  have A_ub := adj_upper X c hX edges
  have sumA_eq := sum_A_eq X c
  dsimp only at sumA_eq
  have per_v : ∀ a ∈ X, ∑ g ∈ Ga a, (((Ga a).filter (fun q => c q = c g)).card - 1) ≤
      17 * 630 + 9 * ∑ g ∈ Ga a, ((Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)).card := by
    intro a ha
    let R := (Ga a).image c
    have partG : Ga a = R.biUnion (fun r => (Ga a).filter (fun g => c g = r)) := by
      ext g; simp only [R, mem_biUnion, mem_image, mem_filter]
      exact ⟨fun hg => ⟨c g, ⟨g, hg, rfl⟩, hg, rfl⟩, fun ⟨_, _, hg, _⟩ => hg⟩
    have disjR : Set.PairwiseDisjoint (↑R : Set ℝ) (fun r => (Ga a).filter (fun g => c g = r)) := by
      intro r1 _ r2 _ hne; dsimp only [Function.onFun]; rw [disjoint_left]; intro g h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    have lhs_split : ∑ g ∈ Ga a, (((Ga a).filter (fun q => c q = c g)).card - 1) =
        ∑ r ∈ R, ((Ga a).filter (fun g => c g = r)).card *
          (((Ga a).filter (fun g => c g = r)).card - 1) := by
      nth_rw 1 [partG]
      rw [sum_biUnion disjR]
      apply sum_congr rfl
      intro r _
      have eq1 : ∀ g ∈ (Ga a).filter (fun g => c g = r),
          ((Ga a).filter (fun q => c q = c g)).card - 1 =
          ((Ga a).filter (fun q => c q = r)).card - 1 := by
        intro g hg; rw [(mem_filter.mp hg).2]
      rw [sum_congr rfl eq1, sum_const, smul_eq_mul]
    have rhs_split : ∑ g ∈ Ga a, ((Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)).card =
        ∑ r ∈ R, ∑ g ∈ (Ga a).filter (fun g => c g = r),
          (((Ga a).filter (fun w => c w = r)).filter (fun w => w ≠ g ∧ (g ∩ w).card = 2)).card := by
      nth_rw 1 [partG]
      rw [sum_biUnion disjR]
      apply sum_congr rfl
      intro r _
      apply sum_congr rfl
      intro g hg
      have cgr := (mem_filter.mp hg).2
      congr 1; ext w; simp only [mem_filter]; rw [cgr]; tauto
    have sum_e_v : ∑ r ∈ R, ((Ga a).filter (fun g => c g = r)).card = 630 := by
      have gvc : (Ga a).card = 630 := Gv_card X hX ha
      rw [← gvc]
      nth_rw 2 [partG]
      rw [card_biUnion disjR]
    have per_r : ∀ r ∈ R,
        ((Ga a).filter (fun g => c g = r)).card * (((Ga a).filter (fun g => c g = r)).card - 1) ≤
        17 * ((Ga a).filter (fun g => c g = r)).card +
        9 * ∑ g ∈ (Ga a).filter (fun g => c g = r),
          (((Ga a).filter (fun w => c w = r)).filter (fun w => w ≠ g ∧ (g ∩ w).card = 2)).card := by
      intro r _
      let L := (Ga a).filter (fun g => c g = r)
      have Le_36 : L.card ≤ 36 := by
        have fl := fan_le X c hX edges ha r
        refine le_trans (card_le_card_of_injOn (fun g => g.erase a) ?_ ?_) fl
        · intro g hg
          obtain ⟨hgG, cgr⟩ := mem_filter.mp hg
          obtain ⟨hg3, ag⟩ := mem_filter.mp hgG
          obtain ⟨gX, g3⟩ := mem_powersetCard.mp hg3
          refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
          · intro x hx; exact mem_erase.mpr ⟨(mem_erase.mp hx).1, gX (erase_subset _ _ hx)⟩
          · rw [card_erase_of_mem ag, g3]
          · rwa [insert_erase ag]
        · intro g1 hg1 g2 hg2 h
          dsimp only at h
          have ag1 := (mem_filter.mp (mem_filter.mp hg1).1).2
          have ag2 := (mem_filter.mp (mem_filter.mp hg2).1).2
          rw [← insert_erase ag1, h, insert_erase ag2]
      let dv (v : α) := (L.filter (fun g => v ∈ g)).card
      have exv : ∑ v ∈ X.erase a, dv v = 2 * L.card := by
        change (∑ v ∈ X.erase a, (L.filter (fun g => v ∈ g)).card) = 2 * L.card
        rw [exchange (X.erase a) L (fun v g => v ∈ g)]
        have eq2 : ∀ g ∈ L, ((X.erase a).filter (fun v => v ∈ g)).card = 2 := by
          intro g hg
          obtain ⟨hg3, ag⟩ := mem_filter.mp (mem_filter.mp hg).1
          obtain ⟨gX, g3⟩ := mem_powersetCard.mp hg3
          have s : (X.erase a).filter (fun v => v ∈ g) = g.erase a := by
            ext v; simp only [mem_filter, mem_erase]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, gX h.2⟩, h.2⟩⟩
          rw [s, card_erase_of_mem ag, g3]
        rw [sum_congr rfl eq2, sum_const, smul_eq_mul, mul_comm]
      have dv_pairs : ∑ v ∈ X.erase a, dv v * (dv v - 1) =
          ∑ g ∈ L, (L.filter (fun w => w ≠ g ∧ (g ∩ w).card = 2)).card := by
        have stepv (v : α) (_ : v ∈ X.erase a) : dv v * (dv v - 1) =
            ((L ×ˢ L).filter (fun p => p.2 ≠ p.1 ∧ v ∈ p.1 ∧ v ∈ p.2)).card := by
          rw [card_filter_prod L L (fun g w => w ≠ g ∧ v ∈ g ∧ v ∈ w)]
          have : ∑ g ∈ L, (L.filter (fun w => w ≠ g ∧ v ∈ g ∧ v ∈ w)).card =
              ∑ g ∈ L.filter (fun g => v ∈ g), ((L.filter (fun w => v ∈ w)).erase g).card := by
            rw [← sum_filter_add_sum_filter_not L (fun g => v ∈ g)]
            have zz : ∑ g ∈ L.filter (fun g => ¬ v ∈ g), (L.filter (fun w => w ≠ g ∧ v ∈ g ∧ v ∈ w)).card = 0 := by
              apply sum_eq_zero; intro g hg; apply card_eq_zero.mpr; apply filter_eq_empty_iff.mpr
              intro w _ h; exact (mem_filter.mp hg).2 h.2.1
            rw [zz, add_zero]
            apply sum_congr rfl; intro g hg
            congr 1; ext w; simp only [mem_filter, mem_erase]
            have vg := (mem_filter.mp hg).2
            tauto
          rw [this]
          have c1 : ∀ g ∈ L.filter (fun g => v ∈ g), ((L.filter (fun w => v ∈ w)).erase g).card = dv v - 1 := by
            intro g hg; exact card_erase_of_mem hg
          rw [sum_congr rfl c1, sum_const, smul_eq_mul]
        rw [sum_congr rfl (fun v hv => stepv v hv)]
        rw [exchange (X.erase a) (L ×ˢ L) (fun v p => p.2 ≠ p.1 ∧ v ∈ p.1 ∧ v ∈ p.2)]
        have rhs_f : ∑ g ∈ L, (L.filter (fun w => w ≠ g ∧ (g ∩ w).card = 2)).card =
            ((L ×ˢ L).filter (fun p => p.2 ≠ p.1 ∧ (p.1 ∩ p.2).card = 2)).card := by
          rw [card_filter_prod L L (fun g w => w ≠ g ∧ (g ∩ w).card = 2)]
        rw [rhs_f, card_eq_sum_ones ((L ×ˢ L).filter (fun p => p.2 ≠ p.1 ∧ (p.1 ∩ p.2).card = 2))]
        rw [← sum_filter_add_sum_filter_not (L ×ˢ L) (fun p => p.2 ≠ p.1 ∧ (p.1 ∩ p.2).card = 2)]
        have z0 : ∑ p ∈ (L ×ˢ L).filter (fun p => ¬ (p.2 ≠ p.1 ∧ (p.1 ∩ p.2).card = 2)),
            ((X.erase a).filter (fun v => p.2 ≠ p.1 ∧ v ∈ p.1 ∧ v ∈ p.2)).card = 0 := by
          apply sum_eq_zero; intro p hp
          apply card_eq_zero.mpr; apply filter_eq_empty_iff.mpr
          intro v hv ⟨hne, vp1, vp2⟩
          obtain ⟨hp1, hp2⟩ := mem_product.mp (mem_filter.mp hp).1
          have ax1 := (mem_filter.mp (mem_filter.mp hp1).1).2
          have ax2 := (mem_filter.mp (mem_filter.mp hp2).1).2
          have c1 := (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hp1).1).1).2
          have c2 := (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hp2).1).1).2
          have av : a ≠ v := (mem_erase.mp hv).1.symm
          have sub2 : ({a, v} : Finset α) ⊆ p.1 ∩ p.2 := by
            intro z hz; rcases mem_insert.mp hz with rfl | hz
            · exact mem_inter.mpr ⟨ax1, ax2⟩
            · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨vp1, vp2⟩
          have ge2 := card_le_card sub2
          rw [card_pair av] at ge2
          have lt3 : (p.1 ∩ p.2).card < 3 := by
            by_contra! k
            exact hne ((eq_of_subset_of_card_le inter_subset_right (by rw [c2]; exact k)).symm.trans
              (eq_of_subset_of_card_le inter_subset_left (by rw [c1]; exact k)))
          exact (mem_filter.mp hp).2 ⟨hne, by omega⟩
        rw [z0, add_zero]
        apply sum_congr rfl
        intro p hp
        obtain ⟨hpP, hne, hi2⟩ := mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := mem_product.mp hpP
        have p1X := (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hp1).1).1).1
        have ax1 := (mem_filter.mp (mem_filter.mp hp1).1).2
        have ax2 := (mem_filter.mp (mem_filter.mp hp2).1).2
        have eqe : (X.erase a).filter (fun v => p.2 ≠ p.1 ∧ v ∈ p.1 ∧ v ∈ p.2) = (p.1 ∩ p.2).erase a := by
          ext v; simp only [mem_filter, mem_erase, mem_inter]
          exact ⟨fun h => ⟨h.1.1, h.2.2.1, h.2.2.2⟩, fun h => ⟨⟨h.1, p1X h.2.1⟩, hne, h.2.1, h.2.2⟩⟩
        rw [eqe, card_erase_of_mem (mem_inter.mpr ⟨ax1, ax2⟩), hi2]
      have four_e : 4 * L.card ≤ 72 + ∑ g ∈ L, (L.filter (fun w => w ≠ g ∧ (g ∩ w).card = 2)).card := by
        have step_v : ∀ v ∈ X.erase a, 2 * dv v ≤ 2 + dv v * (dv v - 1) := by
          intro v _
          rcases Nat.lt_trichotomy (dv v) 1 with h0 | h1 | h2
          · have : dv v = 0 := by omega
            rw [this]; decide
          · rw [h1]
          · have : 1 ≤ dv v := by omega
            zify [this]
            nlinarith
        have sv := sum_le_sum step_v
        rw [sum_add_distrib, ← mul_sum, exv, dv_pairs, sum_const, card_erase_of_mem ha, hX, smul_eq_mul] at sv
        omega
      by_cases le18 : L.card ≤ 18
      · refine le_trans ?_ (Nat.le_add_right _ _)
        calc L.card * (L.card - 1) ≤ L.card * 17 := Nat.mul_le_mul_left _ (by omega)
          _ = 17 * L.card := mul_comm _ _
      · have gt18 : 18 < L.card := by omega
        have h_int : (L.card : ℤ) * ((L.card : ℤ) - 1) ≤
            17 * (L.card : ℤ) + 9 * (4 * (L.card : ℤ) - 72) := by
          have hp : (0 : ℤ) ≤ ((L.card : ℤ) - 18) * (36 - (L.card : ℤ)) :=
            mul_nonneg (by omega) (by omega)
          nlinarith
        have h_cast : ((L.card * (L.card - 1) : ℕ) : ℤ) = (L.card : ℤ) * ((L.card : ℤ) - 1) := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
        have h_four : 4 * (L.card : ℤ) - 72 ≤
            ((∑ g ∈ L, (L.filter (fun w => w ≠ g ∧ (g ∩ w).card = 2)).card : ℕ) : ℤ) := by
          omega
        have h_tot : ((L.card * (L.card - 1) : ℕ) : ℤ) ≤
            ((17 * L.card + 9 * ∑ g ∈ L, (L.filter (fun w => w ≠ g ∧ (g ∩ w).card = 2)).card : ℕ) : ℤ) := by
          have h_rhs : ((17 * L.card + 9 * ∑ g ∈ L, (L.filter (fun w => w ≠ g ∧ (g ∩ w).card = 2)).card : ℕ) : ℤ) =
              17 * (L.card : ℤ) + 9 * ((∑ g ∈ L, (L.filter (fun w => w ≠ g ∧ (g ∩ w).card = 2)).card : ℕ) : ℤ) := by
            simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
          rw [h_cast, h_rhs]; linarith only [h_int, h_four]
        exact Int.ofNat_le.mp h_tot
    rw [lhs_split, rhs_split]
    calc ∑ r ∈ R, ((Ga a).filter (fun g => c g = r)).card * (((Ga a).filter (fun g => c g = r)).card - 1)
        ≤ ∑ r ∈ R, (17 * ((Ga a).filter (fun g => c g = r)).card +
            9 * ∑ g ∈ (Ga a).filter (fun g => c g = r),
              (((Ga a).filter (fun w => c w = r)).filter (fun w => w ≠ g ∧ (g ∩ w).card = 2)).card) :=
          sum_le_sum per_r
      _ = 17 * 630 + 9 * ∑ r ∈ R, ∑ g ∈ (Ga a).filter (fun g => c g = r),
            (((Ga a).filter (fun w => c w = r)).filter (fun w => w ≠ g ∧ (g ∩ w).card = 2)).card := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_e_v]
  have tot := sum_le_sum per_v
  dsimp only [Ga] at tot
  rw [sum_add_distrib, sum_const, hX, smul_eq_mul, ← mul_sum, ← sumA_eq] at tot
  omega

lemma count_master (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2)
    (no_rb : ¬ ∃ Y ∈ X.powersetCard 5, ∀ p ∈ Y.powersetCard 3, ∀ q ∈ Y.powersetCard 3, p ≠ q → c p ≠ c q) :
    let Ga (a : α) := (X.powersetCard 3).filter (a ∈ ·)
    let A_ord := ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
      (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)).card
    let E1 := ∑ a ∈ X, ∑ g ∈ Ga a, (((Ga a).filter (fun q => c q = c g)).card - 1)
    let EX := ∑ a ∈ X, ∑ g ∈ Ga a, (((Ga a).filter (fun q => c q = c g)).card - 12)
    let pairs (Q : Finset α) := ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card
    let D4 := ((X.powersetCard 4).filter (fun Q => 1 ≤ pairs Q)).card
    let M := ((X.powersetCard 4).filter (fun Q => 4 ≤ pairs Q)).card
    let d3 := ((X.powersetCard 4).filter (fun Q => 6 ≤ pairs Q)).card
    let I := ∑ a ∈ X, (((X.erase a).powersetCard 4).filter (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : α,
      Q = {b₁, b₂, b₃, b₄} ∧ c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧
      c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r)).card
    279720 + 21 * (22644 - A_ord) + 50 * M + 34 * d3 ≤ E1 ∧
    301698 + 19 * (22644 - A_ord) + 50 * M + 18 * d3 ≤ E1 + 4 * I ∧
    23310 + 21 * (22644 - A_ord) ≤ EX ∧
    778554 ≤ 46 * D4 + E1 ∧
    E1 + 18 * (22644 - A_ord) ≤ 803862 ∧
    A_ord ≤ 22644 := by
  dsimp only
  let Ga (a : α) := (X.powersetCard 3).filter (a ∈ ·)
  let pairs (Q : Finset α) := ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card
  let D := (X.powersetCard 4).filter (fun Q => 1 ≤ pairs Q)
  let E := (X.powersetCard 5).filter (fun Y => ¬ ∃ d ∈ D, d ⊆ Y)
  have dX : D ⊆ X.powersetCard 4 := filter_subset _ _
  have clean : ∀ Y ∈ E, ¬ ∃ d ∈ (X.powersetCard 4).filter
      (fun Q => ∃ s t : Finset α, s ∈ Q.powersetCard 3 ∧ t ∈ Q.powersetCard 3 ∧ s ≠ t ∧ c t = c s), d ⊆ Y := by
    intro Y hY ⟨d, hd, hdY⟩
    obtain ⟨hd4, s, t, hs, ht, hne, hcol⟩ := mem_filter.mp hd
    have h1 : (s, t) ∈ (d.powersetCard 3 ×ˢ d.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1) :=
      mem_filter.mpr ⟨mem_product.mpr ⟨hs, ht⟩, hne.symm, hcol⟩
    exact (mem_filter.mp hY).2 ⟨d, mem_filter.mpr ⟨hd4, card_pos.mpr ⟨(s, t), h1⟩⟩, hdY⟩
  have has_pair : ∀ Y ∈ E, ∃ p q : Finset α, p ∈ X.powersetCard 3 ∧ q ∈ X.powersetCard 3 ∧
      c p = c q ∧ (p ∩ q).card = 1 ∧ p ∪ q = Y := by
    intro Y hY
    obtain ⟨hY5, hno⟩ := mem_filter.mp hY
    obtain ⟨YX, Y5⟩ := mem_powersetCard.mp hY5
    have ex : ∃ p ∈ Y.powersetCard 3, ∃ q ∈ Y.powersetCard 3, p ≠ q ∧ c p = c q := by
      by_contra h
      exact no_rb ⟨Y, hY5, fun p hp q hq pq col => h ⟨p, hp, q, hq, pq, col⟩⟩
    obtain ⟨p, hp, q, hq, pq, col⟩ := ex
    obtain ⟨pY, p3⟩ := mem_powersetCard.mp hp
    obtain ⟨qY, q3⟩ := mem_powersetCard.mp hq
    have ule : (p ∪ q).card ≤ 5 := (card_le_card (union_subset pY qY)).trans Y5.le
    have cu := card_union_add_card_inter p q
    have lt3 : (p ∩ q).card < 3 := by
      by_contra! k
      have s1 := eq_of_subset_of_card_le inter_subset_left (by rw [p3]; exact k)
      have s2 := eq_of_subset_of_card_le inter_subset_right (by rw [q3]; exact k)
      exact pq (s1.symm.trans s2)
    have ne4 : (p ∪ q).card ≠ 4 := by
      intro h4
      have hin : (p, q) ∈ ((p ∪ q).powersetCard 3 ×ˢ (p ∪ q).powersetCard 3).filter
          (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1) :=
        mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_union_left, p3⟩,
          mem_powersetCard.mpr ⟨subset_union_right, q3⟩⟩, pq.symm, col.symm⟩
      exact hno ⟨p ∪ q, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(union_subset pY qY).trans YX, h4⟩,
        card_pos.mpr ⟨(p, q), hin⟩⟩, union_subset pY qY⟩
    have u5 : (p ∪ q).card = 5 := by omega
    have un : p ∪ q = Y := eq_of_subset_of_card_le (union_subset pY qY) (by rw [u5, Y5])
    exact ⟨p, q, mem_powersetCard.mpr ⟨pY.trans YX, p3⟩, mem_powersetCard.mpr ⟨qY.trans YX, q3⟩,
      col, by omega, un⟩
  let p (Y : Finset α) : Finset α := if h : Y ∈ E then Classical.choose (has_pair Y h) else ∅
  let q (Y : Finset α) : Finset α := if h : Y ∈ E then Classical.choose (Classical.choose_spec (has_pair Y h)) else ∅
  have hpq : ∀ Y ∈ E, p Y ∈ X.powersetCard 3 ∧ q Y ∈ X.powersetCard 3 ∧
      c (p Y) = c (q Y) ∧ (p Y ∩ q Y).card = 1 ∧ p Y ∪ q Y = Y := by
    intro Y hY
    simp only [p, q, dif_pos hY]
    exact Classical.choose_spec (Classical.choose_spec (has_pair Y hY))
  let Ea (a : α) := E.filter (fun Y => a ∈ p Y ∩ q Y)
  have vb_all : ∀ a ∈ X,
      2 * (Ea a).card + ∑ g ∈ Ga a, ((Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)).card ≤
        ∑ g ∈ Ga a, (((Ga a).filter (fun q => c q = c g)).card - 1) ∧
      2 * (Ea a).card + 2 * ∑ g ∈ Ga a, ((Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)).card ≤
        ∑ g ∈ Ga a, (((Ga a).filter (fun q => c q = c g)).card - 1) + 630 +
        ((Ga a).filter (fun g => 2 ≤ ((Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)).card ∧
          ¬ ∃ w₁ ∈ (Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2),
            ∃ w₂ ∈ (Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2),
              w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)).card ∧
      2 * (Ea a).card + 3 * ∑ g ∈ Ga a, ((Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)).card ≤
        ∑ g ∈ Ga a, (((Ga a).filter (fun q => c q = c g)).card - 1) + 1260 +
        2 * ((Ga a).filter (fun g => 2 ≤ ((Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)).card ∧
          ¬ ∃ w₁ ∈ (Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2),
            ∃ w₂ ∈ (Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2),
              w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)).card +
        4 * (((X.erase a).powersetCard 4).filter (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : α,
          Q = {b₁, b₂, b₃, b₄} ∧ c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧
          c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r)).card := by
    intro a ha
    refine vertex_bounds_both X c hX edges ha (Ea a) p q ?_ (fun Y hY => clean Y (mem_filter.mp hY).1)
    intro Y hY
    obtain ⟨hYE, aI⟩ := mem_filter.mp hY
    obtain ⟨p3, q3, col, i1, un⟩ := hpq Y hYE
    obtain ⟨b, hb⟩ := card_eq_one.mp i1
    rw [hb, mem_singleton] at aI
    rw [← aI] at hb
    exact ⟨p3, q3, col, hb, un⟩
  have sumE : ∑ a ∈ X, (Ea a).card = E.card := by
    change (∑ a ∈ X, (E.filter (fun Y => a ∈ p Y ∩ q Y)).card) = E.card
    rw [exchange X E (fun a Y => a ∈ p Y ∩ q Y), card_eq_sum_ones E]
    apply sum_congr rfl
    intro Y hY
    obtain ⟨p3, -, -, i1, -⟩ := hpq Y hY
    have : X.filter (fun a => a ∈ p Y ∩ q Y) = p Y ∩ q Y := by
      ext z; simp only [mem_filter]
      exact ⟨And.right, fun h => ⟨(mem_powersetCard.mp p3).1 (mem_inter.mp h).1, h⟩⟩
    rw [this, i1]
  have tot0 := sum_le_sum fun a ha => (vb_all a ha).1
  have tot1 := sum_le_sum fun a ha => (vb_all a ha).2.1
  have tot2 := sum_le_sum fun a ha => (vb_all a ha).2.2
  simp only [sum_add_distrib, ← mul_sum, sum_const, hX, smul_eq_mul, sumE] at tot0 tot1 tot2
  have sumA := sum_A_eq X c
  have sumN : ∑ a ∈ X, ∑ g ∈ Ga a, (((Ga a).filter (fun q => c q = c g)).card - 1) ≤
      256410 + ∑ a ∈ X, ∑ g ∈ Ga a, (((Ga a).filter (fun q => c q = c g)).card - 12) := by
    have per (a : α) (ha : a ∈ X) :
        ∑ g ∈ Ga a, (((Ga a).filter (fun q => c q = c g)).card - 1) ≤
        6930 + ∑ g ∈ Ga a, (((Ga a).filter (fun q => c q = c g)).card - 12) := by
      calc _ ≤ ∑ g ∈ Ga a, (11 + (((Ga a).filter (fun q => c q = c g)).card - 12)) :=
            sum_le_sum (fun g _ => by omega)
        _ = _ := by rw [sum_add_distrib, sum_const, Gv_card X hX ha, smul_eq_mul]
    calc _ ≤ ∑ a ∈ X, (6930 + ∑ g ∈ Ga a, (((Ga a).filter (fun q => c q = c g)).card - 12)) := sum_le_sum per
      _ = _ := by rw [sum_add_distrib, sum_const, hX, smul_eq_mul]
  have sumT : ∑ a ∈ X, ((Ga a).filter (fun g => 2 ≤ ((Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)).card ∧
      ¬ ∃ w₁ ∈ (Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2),
        ∃ w₂ ∈ (Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2),
          w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)).card ≤
      16 * ((X.powersetCard 4).filter (fun Q => 6 ≤ pairs Q)).card := by
    dsimp only [Ga]
    refine le_trans (le_of_eq ?_) (tri_bound X c edges)
    rw [card_filter_prod X (X.powersetCard 3)
      (fun a g => a ∈ g ∧ 2 ≤ (((X.powersetCard 3).filter (a ∈ ·)).filter
        (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)).card ∧
        ¬ ∃ w₁ ∈ ((X.powersetCard 3).filter (a ∈ ·)).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2),
          ∃ w₂ ∈ ((X.powersetCard 3).filter (a ∈ ·)).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2),
            w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)]
    apply sum_congr rfl; intro a _; rw [filter_filter]
  have shadow := shadow_budget X D hX dX
  have parts := card_filter_add_card_filter_not (s := X.powersetCard 5) (fun Y => ∃ d ∈ D, d ⊆ Y)
  rw [card_powersetCard, hX, show Nat.choose 37 5 = 435897 by decide] at parts
  have low := adj_lower4 X c
  have up := adj_upper X c hX edges
  have esum := sum_e_le X c hX edges
  dsimp only at sumA low up esum
  dsimp only [Ga, pairs, D, E] at *
  refine ⟨by omega, by omega, by omega, by omega, esum, up⟩

end OMA.R2H2R1.Count

open Finset Erdos827
open scoped Classical EuclideanGeometry

namespace ExcessBridge

theorem eq_def (X : Finset ℝ²) (hX : X.card = 37) (c : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r : ℝ, c T = r ↔ OnCircleOfRadius T r)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r : ℝ, ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2) :
    let A_set := ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x =>
      x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2))
    22644 - A_set.card = ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
        ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card) := by
  intro A_set
  have perB_ub : ∀ B ∈ X.powersetCard 2, (A_set.filter (fun x => x.1 ∩ x.2 = B)).card ≤ 34 := by
    intro B hB
    obtain ⟨BX, B2⟩ := mem_powersetCard.mp hB
    let P_B := ((X \ B) ×ˢ (X \ B)).filter (fun p => p.2 ≠ p.1 ∧ c (insert p.2 B) = c (insert p.1 B))
    let S := (X \ B).filter (fun z => ∃ w ∈ X \ B, w ≠ z ∧ c (insert w B) = c (insert z B))
    have sub_img : A_set.filter (fun x => x.1 ∩ x.2 = B) ⊆
        P_B.image (fun p => (insert p.1 B, insert p.2 B)) := by
      intro x hx
      obtain ⟨hxA, hxint⟩ := mem_filter.mp hx
      obtain ⟨hxP, xne, xcol, _⟩ := mem_filter.mp hxA
      obtain ⟨hx1, hx2⟩ := mem_product.mp hxP
      have c1 : (x.1 \ B).card = 1 := by rw [card_sdiff_of_subset (hxint ▸ inter_subset_left), (mem_powersetCard.mp hx1).2, B2]
      have c2 : (x.2 \ B).card = 1 := by rw [card_sdiff_of_subset (hxint ▸ inter_subset_right), (mem_powersetCard.mp hx2).2, B2]
      obtain ⟨z1, hz1⟩ := card_eq_one.mp c1
      obtain ⟨z2, hz2⟩ := card_eq_one.mp c2
      have z1m : z1 ∈ x.1 \ B := hz1 ▸ mem_singleton_self z1
      have z2m : z2 ∈ x.2 \ B := hz2 ▸ mem_singleton_self z2
      have z1XB : z1 ∈ X \ B := mem_sdiff.mpr ⟨(mem_powersetCard.mp hx1).1 (mem_sdiff.mp z1m).1, (mem_sdiff.mp z1m).2⟩
      have z2XB : z2 ∈ X \ B := mem_sdiff.mpr ⟨(mem_powersetCard.mp hx2).1 (mem_sdiff.mp z2m).1, (mem_sdiff.mp z2m).2⟩
      have eq1 : insert z1 B = x.1 := by
        ext t; simp only [mem_insert]
        constructor
        · rintro (rfl | tB); exact (mem_sdiff.mp z1m).1; exact (hxint ▸ inter_subset_left) tB
        · intro tx; by_cases tB : t ∈ B; right; exact tB
          left; have : t ∈ x.1 \ B := mem_sdiff.mpr ⟨tx, tB⟩; rw [hz1, mem_singleton] at this; exact this
      have eq2 : insert z2 B = x.2 := by
        ext t; simp only [mem_insert]
        constructor
        · rintro (rfl | tB); exact (mem_sdiff.mp z2m).1; exact (hxint ▸ inter_subset_right) tB
        · intro tx; by_cases tB : t ∈ B; right; exact tB
          left; have : t ∈ x.2 \ B := mem_sdiff.mpr ⟨tx, tB⟩; rw [hz2, mem_singleton] at this; exact this
      exact mem_image.mpr ⟨(z1, z2), mem_filter.mpr ⟨mem_product.mpr ⟨z1XB, z2XB⟩,
        fun k => xne (by have k' : z2 = z1 := k; rw [← eq1, ← eq2, k']), by rw [eq1, eq2]; exact xcol⟩, Prod.ext eq1 eq2⟩
    have inj : P_B.card ≤ S.card := by
      apply card_le_card_of_injOn Prod.fst
      · intro p hp
        obtain ⟨hpP, pne, pcol⟩ := mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := mem_product.mp hpP
        exact mem_filter.mpr ⟨hp1, p.2, hp2, pne, pcol⟩
      · intro p1 hp1 p2 hp2 heq
        by_contra hne
        obtain ⟨hp1P, p1ne, p1c⟩ := mem_filter.mp hp1
        obtain ⟨hp2P, p2ne, p2c⟩ := mem_filter.mp hp2
        obtain ⟨hp11, hp12⟩ := mem_product.mp hp1P
        obtain ⟨hp21, hp22⟩ := mem_product.mp hp2P
        have sub3 : ({p1.1, p1.2, p2.2} : Finset ℝ²) ⊆
            (X \ B).filter (fun z => c (insert z B) = c (insert p1.1 B)) := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact mem_filter.mpr ⟨hp11, rfl⟩
          · exact mem_filter.mpr ⟨hp12, p1c⟩
          · exact mem_filter.mpr ⟨hp22, by rw [← heq] at p2c; exact p2c⟩
        have c3 := card_le_card sub3
        rw [card_eq_three.mpr ⟨p1.1, p1.2, p2.2, p1ne.symm, (heq ▸ p2ne.symm), fun k => hne (Prod.ext heq k), rfl⟩] at c3
        have := edges B BX B2 (c (insert p1.1 B))
        omega
    have S_even : 2 ∣ S.card := by
      let R := S.image (fun z => c (insert z B))
      have S_part : S = R.biUnion (fun r => S.filter (fun z => c (insert z B) = r)) := by
        ext z; simp only [R, mem_biUnion, mem_image, mem_filter]
        exact ⟨fun hz => ⟨c (insert z B), ⟨z, hz, rfl⟩, hz, rfl⟩, fun ⟨_, _, hz, _⟩ => hz⟩
      have each2 : ∀ r ∈ R, (S.filter (fun z => c (insert z B) = r)).card = 2 := by
        intro r hr
        obtain ⟨z, hz, rfl⟩ := mem_image.mp hr
        obtain ⟨hzXB, w, hwXB, wz, wcol⟩ := mem_filter.mp hz
        have hwS : w ∈ S := mem_filter.mpr ⟨hwXB, z, hzXB, wz.symm, wcol.symm⟩
        have sub2 : ({z, w} : Finset ℝ²) ⊆ S.filter (fun t => c (insert t B) = c (insert z B)) := by
          intro t ht; rcases mem_insert.mp ht with rfl | ht
          · exact mem_filter.mpr ⟨hz, rfl⟩
          · rw [mem_singleton.mp ht]; exact mem_filter.mpr ⟨hwS, wcol⟩
        have le2 := (card_le_card (filter_subset_filter (fun t => c (insert t B) = c (insert z B))
          (show S ⊆ X \ B from filter_subset (fun z => ∃ w ∈ X \ B, w ≠ z ∧ c (insert w B) = c (insert z B)) (X \ B)))).trans
          (edges B BX B2 (c (insert z B)))
        have ge2 := card_le_card sub2
        rw [card_pair wz.symm] at ge2
        omega
      rw [S_part, card_biUnion]
      · rw [sum_congr rfl each2, sum_const, smul_eq_mul]; exact dvd_mul_left 2 _
      · intro r1 _ r2 _ hne; dsimp only [Function.onFun]; rw [disjoint_left]; intro z h1 h2
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    have Sle : S.card ≤ 35 := (card_le_card (filter_subset _ _)).trans (by rw [card_sdiff_of_subset BX, hX, B2])
    obtain ⟨k, hk⟩ := S_even
    exact (card_le_card sub_img).trans (card_image_le.trans (inj.trans (by omega)))
  have partA : A_set.card = ∑ B ∈ X.powersetCard 2, (A_set.filter (fun x => x.1 ∩ x.2 = B)).card := by
    have eqU : A_set = (X.powersetCard 2).biUnion (fun B => A_set.filter (fun x => x.1 ∩ x.2 = B)) := by
      ext x; simp only [mem_biUnion, mem_filter, mem_powersetCard, A_set]
      constructor
      · intro hx
        have ⟨hxP, _, _, hi2⟩ := hx
        exact ⟨x.1 ∩ x.2, ⟨inter_subset_left.trans (mem_powersetCard.mp (mem_product.mp hxP).1).1, hi2⟩, hx, rfl⟩
      · rintro ⟨_, _, hx, _⟩; exact hx
    nth_rw 1 [eqU]
    rw [card_biUnion]
    intro B1 _ B2 _ hne; dsimp only [Function.onFun]; rw [disjoint_left]; intro x h1 h2
    exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have c2 : (X.powersetCard 2).card = 666 := by rw [card_powersetCard, hX]; decide
  have def_sum : 22644 - A_set.card = ∑ B ∈ X.powersetCard 2, (34 - (A_set.filter (fun x => x.1 ∩ x.2 = B)).card) := by
    have s := sum_le_sum perB_ub
    have tot34 : ∑ _B ∈ X.powersetCard 2, 34 = 22644 := by rw [sum_const, c2, smul_eq_mul]
    rw [← partA, tot34] at s
    have h_add : ∑ B ∈ X.powersetCard 2, (A_set.filter (fun x => x.1 ∩ x.2 = B)).card +
        ∑ B ∈ X.powersetCard 2, (34 - (A_set.filter (fun x => x.1 ∩ x.2 = B)).card) = 22644 := by
      rw [← sum_add_distrib]
      have each : ∀ B ∈ X.powersetCard 2, (A_set.filter (fun x => x.1 ∩ x.2 = B)).card +
          (34 - (A_set.filter (fun x => x.1 ∩ x.2 = B)).card) = 34 := by
        intro B hB; have := perB_ub B hB; omega
      rw [sum_congr rfl each, sum_const, c2, smul_eq_mul]
    omega

  rw [def_sum]
  apply sum_congr rfl
  intro B hB
  congr 2
  ext p
  simp only [A_set, mem_filter, mem_product]
  constructor
  · rintro ⟨⟨⟨h1,h2⟩,ne,col,_⟩,eq⟩
    obtain ⟨s1,c1⟩ := mem_powersetCard.mp h1
    obtain ⟨s2,c2⟩ := mem_powersetCard.mp h2
    exact ⟨⟨⟨h1,eq ▸ inter_subset_left⟩,h2,eq ▸ inter_subset_right⟩,ne,
      c p.1, (track _ s1 c1 _).mp rfl,(track _ s2 c2 _).mp col⟩
  · rintro ⟨⟨⟨h1,b1⟩,h2,b2⟩,ne,r,hr,hs⟩
    obtain ⟨s1,c1⟩ := mem_powersetCard.mp h1
    obtain ⟨s2,c2⟩ := mem_powersetCard.mp h2
    have cb := (mem_powersetCard.mp hB).2
    have sub : B ⊆ p.1 ∩ p.2 := subset_inter b1 b2
    have small : (p.1 ∩ p.2).card < p.1.card := by
      by_contra! h
      have eq := eq_of_subset_of_card_le inter_subset_left h
      have incl : p.1 ⊆ p.2 := eq ▸ (inter_subset_right : p.1 ∩ p.2 ⊆ p.2)
      exact ne (eq_of_subset_of_card_le incl (by omega)).symm
    have eq := eq_of_subset_of_card_le sub (by omega)
    have col := ((track _ s2 c2 r).mpr hs).trans ((track _ s1 c1 r).mpr hr).symm
    exact ⟨⟨⟨h1,h2⟩,ne,col,by rw [← eq,cb]⟩,eq.symm⟩
end ExcessBridge

open Finset Erdos827 EuclideanGeometry OMA.CircumradiusOverlap OMA.R2H2R1.Count in
theorem OMA.solution : OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H1_R1.H2 := by
  classical
  intro X size gp
  obtain ⟨c,track,cap⟩ := radius_coloring X gp
  have same : ∀ T ∈ X.powersetCard 3, ∀ U ∈ X.powersetCard 3,
      ((∃ s, OnCircleOfRadius T s ∧ OnCircleOfRadius U s) ↔ c U = c T) := by
    intro T hT U hU
    obtain ⟨tx, t3⟩ := mem_powersetCard.mp hT
    obtain ⟨ux, u3⟩ := mem_powersetCard.mp hU
    constructor
    · rintro ⟨s, hs, hs'⟩
      exact ((track U ux u3 s).mpr hs').trans ((track T tx t3 s).mpr hs).symm
    · intro e
      exact ⟨c T, (track T tx t3 (c T)).mp rfl, (track U ux u3 (c T)).mp e⟩
  by_cases rb : ∃ Y ∈ X.powersetCard 5, ∀ p ∈ Y.powersetCard 3, ∀ q ∈ Y.powersetCard 3, p ≠ q → c p ≠ c q
  · left
    obtain ⟨Y, hY, inj⟩ := rb
    obtain ⟨YX, Y5⟩ := mem_powersetCard.mp hY
    refine ⟨Y, YX, Y5, ?_⟩
    intro T ty U uy st su ne s hr hs
    have hneq := inj T (mem_powersetCard.mpr ⟨ty, st⟩) U (mem_powersetCard.mpr ⟨uy, su⟩) ne
    exact hneq (((track T (Subset.trans ty YX) st s).mpr hr).trans
      ((track U (Subset.trans uy YX) su s).mpr hs).symm)

  · right
    have hb := (count_master X c size cap rb).2.2.1
    dsimp only at hb
    have hd := ExcessBridge.eq_def X size c track cap
    dsimp only at hd
    rw [hd] at hb
    let Ga (u : ℝ²) := (X.powersetCard 3).filter (u ∈ ·)
    have eq_EX : (∑ u ∈ X, ∑ T ∈ (X.powersetCard 3).filter (u ∈ ·),
        (((X.powersetCard 3).filter (fun U => u ∈ U ∧ ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)) =
        ∑ u ∈ X, ∑ g ∈ Ga u, (((Ga u).filter (fun q => c q = c g)).card - 12) := by
      dsimp only [Ga]
      apply sum_congr rfl; intro u _
      apply sum_congr rfl; intro T hT
      obtain ⟨hT3, huT⟩ := mem_filter.mp hT
      congr 2; ext U; simp only [mem_filter]
      constructor
      · rintro ⟨hU3, huU, hr⟩; exact ⟨⟨hU3, huU⟩, (same T hT3 U hU3).mp hr⟩
      · rintro ⟨⟨hU3, huU⟩, hc⟩; exact ⟨hU3, huU, (same T hT3 U hU3).mpr hc⟩

    rw [eq_EX]
    exact hb
-- retrigger check-proof resync 20261208T105107Z
