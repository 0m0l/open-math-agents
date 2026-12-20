import OMAReductions.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-! Count transversals of five linear blocks in cyclic intersection order.
The shared-point classification is from the imported reduction by AmfixXx (Certyfikat),
reductions/Erdos19.erdos_19.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.lean (Apache-2.0).
Here each two-edge mask is charged to its first edge in the orientation i, i+2. -/

open Finset

namespace FiveTransversals

private abbrev I := Fin 5

private def freeAt (T : Finset I) (i : I) : Prop := i ∉ T ∧ i - 1 ∉ T

private def oneOrTwo (T : Finset I) (i : I) : Prop :=
  T = {i} ∨ T = {i, i + 2}

private def bit (a b : ℕ) : ℕ := if a = b then 1 else 0

private instance (T : Finset I) (i : I) : Decidable (freeAt T i) :=
  inferInstanceAs (Decidable (_ ∧ _))

private instance (T : Finset I) (i : I) : Decidable (oneOrTwo T i) :=
  inferInstanceAs (Decidable (_ ∨ _))

/- Each mask is a matching among the five cyclic edges. An oriented pair
of nonincident edges has the unique form i, i+2. -/
set_option maxRecDepth 8192 in
private theorem masks : ∀ T : Finset I, (∀ i ∈ T, i + 1 ∉ T) →
    T.card ≤ 2 ∧
    5 * bit T.card 0 + 2 * bit T.card 1 ≤
      (univ.filter fun i => freeAt T i ∧ freeAt T (i+1)).card ∧
    bit T.card 1 + bit T.card 2 ≤ (univ.filter (oneOrTwo T)).card ∧
    bit T.card 2 ≤ (univ.filter fun i => T = {i, i+2}).card := by decide

private theorem singleSlot : ∀ (T : Finset I) (i : I), oneOrTwo T i →
    i ∈ T ∧ freeAt T (i+4) := by decide

private theorem spend {α : Type*} (F : Finset α) (used : α → I → Prop)
    [∀ X i, Decidable (used X i)] (w : α → ℕ) (b : ℕ)
    (row : ∀ X ∈ F, w X ≤ (univ.filter (used X)).card)
    (col : ∀ i, (F.filter fun X => used X i).card ≤ b) :
    ∑ X ∈ F, w X ≤ 5*b := by
  calc
    _ ≤ ∑ X ∈ F, (univ.filter (used X)).card := sum_le_sum row
    _ = ∑ i : I, (F.filter fun X => used X i).card := by
      simp only [card_eq_sum_ones, sum_filter]
      rw [sum_comm]
    _ ≤ ∑ _i : I, b := sum_le_sum fun i _ => col i
    _ = _ := by simp [I]

private theorem coincide {α : Type*} [DecidableEq α] {K : Finset (Finset α)}
    (linear : ∀ X ∈ K, ∀ Y ∈ K, X ≠ Y → (X ∩ Y).card ≤ 1)
    {X Y : Finset α} (hX : X ∈ K) (hY : Y ∈ K) (h : X ≠ Y)
    {a b : α} (ax : a ∈ X) (ay : a ∈ Y) (bx : b ∈ X) (by' : b ∈ Y) : a = b :=
  card_le_one_iff.mp (linear X hX Y hY h) (mem_inter.mpr ⟨ax,ay⟩) (mem_inter.mpr ⟨bx,by'⟩)

private theorem identify {α : Type*} [DecidableEq α] {K : Finset (Finset α)}
    (linear : ∀ X ∈ K, ∀ Y ∈ K, X ≠ Y → (X ∩ Y).card ≤ 1)
    {X Y : Finset α} (hX : X ∈ K) (hY : Y ∈ K)
    {a b : α} (ab : a ≠ b) (ax : a ∈ X) (ay : a ∈ Y) (bx : b ∈ X) (by' : b ∈ Y) :
    X = Y := by
  by_contra h
  exact ab (coincide linear hX hY h ax ay bx by')

private theorem packing {n s : ℕ} (K F : Finset (Finset (Fin n))) (B : I → Finset (Fin n))
    (linear : ∀ X ∈ K, ∀ Y ∈ K, X ≠ Y → (X ∩ Y).card ≤ 1)
    (sub : F ⊆ K) (bk : ∀ i, B i ∈ K) (size : ∀ i, (B i).card ≤ s)
    (neighbor : ∀ i, B i ≠ B (i+1)) (meet : ∀ i, ¬ Disjoint (B i) (B (i+1)))
    (far : ∀ i, Disjoint (B i) (B (i+2)))
    (other : ∀ X ∈ F, ∀ i, X ≠ B i) (trans : ∀ X ∈ F, ∀ i, ¬ Disjoint X (B i)) :
    ∃ f0 f1 f2 q : ℕ, F.card = f0+f1+f2 ∧ 5*f0+2*f1 ≤ 5*(s-2)^2 ∧
      f1+q ≤ 5*(s-2) ∧ f2 ≤ q ∧ f2 ≤ 5 ∧
      (F.filter fun X => X.card ≤ 3).card ≤ f2 ∧
      (F.filter fun X => X.card ≤ 4).card ≤ f1+f2 := by
  classical
  choose p pL pR using fun i => not_disjoint_iff.mp (meet i)
  have farNe (i : I) {a b : Fin n} (ha : a ∈ B i) (hb : b ∈ B (i+2)) : a ≠ b :=
    (far i).forall_ne_finset ha hb
  have twice : ∀ i : I, i+1+1 = i+2 := by decide
  have nextNe (i : I) : p i ≠ p (i+1) :=
    farNe i (pL i) (twice i ▸ pR (i+1))
  let P (i : I) := ((B i).erase (p i)).erase (p (i-1))
  have privBound (i : I) : (P i).card ≤ s-2 := by
    have hn : p (i-1) ≠ p i := by simpa using nextNe (i-1)
    have hm : p (i-1) ∈ B i := by simpa using pR (i-1)
    have he := card_erase_of_mem (mem_erase.mpr ⟨hn,hm⟩ : p (i-1) ∈ (B i).erase (p i))
    have he' := card_erase_of_mem (pL i)
    dsimp [P]
    have := size i
    omega
  let hit (X : Finset (Fin n)) (i : I) : Fin n :=
    if h : ∃ a, a ∈ X ∧ a ∈ B i then h.choose else p i
  have hits {X} (hX : X ∈ F) (i : I) : hit X i ∈ X ∧ hit X i ∈ B i := by
    have h := not_disjoint_iff.mp (trans X hX i)
    simpa only [hit, dif_pos h] using h.choose_spec
  let mask (X : Finset (Fin n)) := univ.filter fun i => p i ∈ X
  have belongs (X : Finset (Fin n)) (i : I) : i ∈ mask X ↔ p i ∈ X := by simp [mask]
  have legal {X} (hX : X ∈ F) (i : I) (hi : i ∈ mask X) : i+1 ∉ mask X := by
    intro hj
    exact nextNe i (coincide linear (sub hX) (bk (i+1)) (other X hX (i+1))
      ((belongs X i).mp hi) (pR i) ((belongs X (i+1)).mp hj) (pL (i+1)))
  have eqShared {X} (hX : X ∈ F) (i : I) (he : hit X i = hit X (i+1)) : i ∈ mask X := by
    have hh := coincide linear (bk i) (bk (i+1)) (neighbor i) (pL i) (pR i)
      (hits hX i).2 (he ▸ (hits hX (i+1)).2)
    exact (belongs X i).mpr (hh ▸ (hits hX i).1)
  have privateHit {X} (hX : X ∈ F) {i : I} (hi : freeAt (mask X) i) : hit X i ∈ P i := by
    apply mem_erase.mpr
    refine ⟨fun e => hi.2 ((belongs X (i-1)).mpr (e ▸ (hits hX i).1)), mem_erase.mpr ?_⟩
    exact ⟨fun e => hi.1 ((belongs X i).mpr (e ▸ (hits hX i).1)), (hits hX i).2⟩
  have pairCol (i : I) :
      (F.filter fun X => freeAt (mask X) i ∧ freeAt (mask X) (i+1)).card ≤ (s-2)^2 := by
    calc
      _ ≤ ((P i) ×ˢ (P (i+1))).card := by
        apply card_le_card_of_injOn (fun X => (hit X i, hit X (i+1)))
        · intro X h
          obtain ⟨hx,h₁,h₂⟩ := mem_filter.mp h
          exact mem_product.mpr ⟨privateHit hx h₁, privateHit hx h₂⟩
        · intro X h Y k eq
          obtain ⟨hx,h₁,_⟩ := mem_filter.mp h
          have hy := (mem_filter.mp k).1
          have e₁ : hit X i = hit Y i := congrArg Prod.fst eq
          have e₂ : hit X (i+1) = hit Y (i+1) := congrArg Prod.snd eq
          exact identify linear (sub hx) (sub hy) (fun e => h₁.1 (eqShared hx i e))
            (hits hx i).1 (e₁ ▸ (hits hy i).1) (hits hx (i+1)).1 (e₂ ▸ (hits hy (i+1)).1)
      _ ≤ _ := by rw [card_product, sq]; exact Nat.mul_le_mul (privBound i) (privBound (i+1))
  have singleCol (i : I) :
      (F.filter fun X => oneOrTwo (mask X) i).card ≤ s-2 := by
    apply le_trans _ (privBound (i+4))
    apply card_le_card_of_injOn (fun X => hit X (i+4))
    · intro X h
      obtain ⟨hx,hs⟩ := mem_filter.mp h
      exact privateHit hx (singleSlot _ _ hs).2
    · intro X h Y k eq
      obtain ⟨hx,h₁⟩ := mem_filter.mp h
      obtain ⟨hy,h₂⟩ := mem_filter.mp k
      change hit X (i+4) = hit Y (i+4) at eq
      have wrap : ∀ a : I, a+4+2 = a+1 := by decide
      have hn := farNe (i+4) (hits hx (i+4)).2 ((wrap i).symm ▸ pR i)
      exact identify linear (sub hx) (sub hy) hn (hits hx (i+4)).1 (eq ▸ (hits hy (i+4)).1)
        ((belongs X i).mp (singleSlot _ _ h₁).1) ((belongs Y i).mp (singleSlot _ _ h₂).1)
  have doubleCol (i : I) : (F.filter fun X => mask X = {i,i+2}).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro X Y h k
    obtain ⟨hx,h₁⟩ := mem_filter.mp h
    obtain ⟨hy,h₂⟩ := mem_filter.mp k
    apply identify linear (sub hx) (sub hy) (farNe i (pL i) (pL (i+2)))
    · exact (belongs X i).mp (by simp [h₁])
    · exact (belongs Y i).mp (by simp [h₂])
    · exact (belongs X (i+2)).mp (by simp [h₁])
    · exact (belongs Y (i+2)).mp (by simp [h₂])
  have sizeMask {X} (hx : X ∈ F) : 5 ≤ X.card + (mask X).card := by
    let J := (univ : Finset I) \ mask X
    have inj : Set.InjOn (hit X) J := by
      intro i hi j hj eq
      have cases : ∀ a b : I, a=b ∨ b=a+1 ∨ a=b+1 ∨ b=a+2 ∨ a=b+2 := by decide
      rcases cases i j with h | h | h | h | h
      · exact h
      · subst j
        exact False.elim ((mem_sdiff.mp hi).2 (eqShared hx i eq))
      · subst i
        exact False.elim ((mem_sdiff.mp hj).2 (eqShared hx j eq.symm))
      · subst j
        exact False.elim (farNe i (hits hx i).2 (hits hx (i+2)).2 eq)
      · subst i
        exact False.elim (farNe j (hits hx j).2 (hits hx (j+2)).2 eq.symm)
    have lower : J.card ≤ X.card := card_le_card_of_injOn (hit X) (fun i _ => (hits hx i).1) inj
    have jc : J.card = 5 - (mask X).card := by
      simp [J, card_sdiff_of_subset (subset_univ _), I]
    omega
  let f (k : ℕ) := ∑ X ∈ F, bit (mask X).card k
  have bounds {X} (hx : X ∈ F) := masks (mask X) (legal hx)
  refine ⟨f 0, f 1, f 2, f 2, ?_, ?_, ?_, le_rfl, ?_, ?_, ?_⟩
  · rw [card_eq_sum_ones F]
    simp only [f, ← sum_add_distrib]
    apply sum_congr rfl
    intro X hx
    have hm := (bounds hx).1
    simp only [bit]
    split_ifs <;> omega
  · have h := spend F (fun X i => freeAt (mask X) i ∧ freeAt (mask X) (i+1)) _ _
        (fun X hx => (bounds hx).2.1) pairCol
    simpa only [sum_add_distrib, ← mul_sum, f] using h
  · have h := spend F (fun X i => oneOrTwo (mask X) i) _ _
        (fun X hx => (bounds hx).2.2.1) singleCol
    simpa only [sum_add_distrib, f] using h
  · exact spend F (fun X i => mask X = {i,i+2}) _ _ (fun X hx => (bounds hx).2.2.2) doubleCol
  · calc
      _ = ∑ X ∈ F, (if X.card ≤ 3 then 1 else 0 : ℕ) := by simp
      _ ≤ f 2 := by
        apply sum_le_sum
        intro X hx
        have := sizeMask hx
        have hm := (bounds hx).1
        simp only [bit]
        split_ifs <;> omega
  · calc
      _ = ∑ X ∈ F, (if X.card ≤ 4 then 1 else 0 : ℕ) := by simp
      _ ≤ ∑ X ∈ F, (bit (mask X).card 1 + bit (mask X).card 2) := by
        apply sum_le_sum
        intro X hx
        have := sizeMask hx
        have hm := (bounds hx).1
        simp only [bit]
        split_ifs <;> omega
      _ = _ := sum_add_distrib

end FiveTransversals

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n s K F A B C D E _ linear sub hA hB hC hD hE
    _ ac ad _ _ bd be _ ce _ sa sb sc sd se dAB dBC dCD dDE dEA
    mAC mAD mBD mBE mCE other trans
  let V : Fin 5 → Finset (Fin n) := ![A,C,E,B,D]
  apply FiveTransversals.packing K F V linear sub
  · intro i
    fin_cases i <;> first | exact hA | exact hB | exact hC | exact hD | exact hE
  · intro i
    fin_cases i <;> first | exact sa | exact sb | exact sc | exact sd | exact se
  · intro i
    fin_cases i <;> first | exact ac | exact ce | exact be.symm | exact bd | exact ad.symm
  · intro i
    fin_cases i <;> first | exact mAC | exact mCE | exact fun d => mBE d.symm
                          | exact mBD | exact fun d => mAD d.symm
  · intro i
    fin_cases i <;> first | exact dEA.symm | exact dBC.symm | exact dDE.symm
                          | exact dAB.symm | exact dCD.symm
  · intro X hX i
    obtain ⟨a,b,c,d,e⟩ := other X hX
    fin_cases i <;> first | exact a | exact b | exact c | exact d | exact e
  · intro X hX i
    obtain ⟨a,b,c,d,e⟩ := trans X hX
    fin_cases i <;> first | exact a | exact b | exact c | exact d | exact e
