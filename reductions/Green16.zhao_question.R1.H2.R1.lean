import OMAReductions.R_Green16_zhao_question_R1

/-!
# Zhao's question as a finite optimization over differences

For a nonempty A in [1,N], take ANY subset D of its positive distances.
Impose one condition on D: in {0} ∪ D ∪ (-D), every d + 2e = 3f is constant.
Then, writing m = |A| and q = |D|, the exact optimum g(N) is the maximum of

                      m² / (m² - 2q).

In particular, missing distances, repeated distances and deletions to
destroy progressions can all be charged to a single additive deficit.
We need no consistency between the choices of witnesses for different
distances. Keep one edge per distance and extract a clique by Turán.
On that clique all distances are unique, which handles the exceptional
1+2=3 exchanges. Conversely we lose nothing at an optimal Zhao set.

H1 asks only for large values of the distance objective (clearing
denominators). H2 is a finite graph inequality independent of the
additive problem. The converse to H1 is included below.
-/

-- Credit: @Falcury

namespace OMA.R_Green16_zhao_question_R1_H2_R1

open Finset Green16

lemma rigidity {x y z u v w : ℕ} (ht : IsTrivialZhaoSolution x y z u v w) :
    (x = u ∧ y = v ∧ z = w) ∨ (x = y ∧ y = w ∧ z = u ∧ u = v) := by
  have ha := ht x
  have hb := ht y
  have hc := ht z
  by_cases h : x = y
  · subst y
    by_cases hz : x = z
    · subst z
      simp only [↓reduceIte] at ha
      split_ifs at ha <;> omega
    · simp [Ne.symm hz] at ha
      simp [hz] at hc
      split_ifs at ha <;> split_ifs at hc <;> omega
  · by_cases hx : x = z
    · subst z
      simp [Ne.symm h] at ha
      split_ifs at ha <;> split_ifs at hb <;> omega
    · simp [Ne.symm h, Ne.symm hx] at ha
      have hu : u = x := by split_ifs at ha <;> omega
      subst u
      simp [h] at hb
      have hv : v = y := by split_ifs at hb <;> omega
      subst v
      exact Or.inl ⟨rfl, rfl, by split_ifs at hc <;> omega⟩

lemma progression {A : Finset ℕ} (h : ZhaoSolutionFree A) (d e f : ℤ)
    (hd : ∃ a ∈ A, ∃ b ∈ A, d = (a:ℤ)-b)
    (he : ∃ a ∈ A, ∃ b ∈ A, e = (a:ℤ)-b)
    (hf : ∃ a ∈ A, ∃ b ∈ A, f = (a:ℤ)-b)
    (hp : d + 2*e = 3*f) : d = e := by
  obtain ⟨x,hx,u,hu,rfl⟩ := hd
  obtain ⟨y,hy,v,hv,rfl⟩ := he
  obtain ⟨w,hw,z,hz,rfl⟩ := hf
  rcases rigidity (h x hx y hy z hz u hu v hv w hw (by omega)) with h1|h1 <;> omega

lemma sidon {A : Finset ℕ} (h : ZhaoSolutionFree A)
    {a b c d : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a < b) (he : b - a = d - c) (hcd : c < d) : a = c ∧ b = d := by
  rcases rigidity (h b hb d hd a ha a ha c hc b hb (by omega)) with h1|h1 <;> omega

lemma signed {A D : Finset ℕ} (ha : A.Nonempty)
    (hd : ∀ t ∈ D, ∃ a ∈ A, ∃ b ∈ A, a < b ∧ b - a = t)
    {d : ℤ} (h : d = 0 ∨ d.natAbs ∈ D) : ∃ a ∈ A, ∃ b ∈ A, d = (a:ℤ)-b := by
  rcases h with rfl|h
  · obtain ⟨x,hx⟩ := ha
    exact ⟨x,hx,x,hx,by omega⟩
  obtain ⟨a,ha',b,hb,hab,he⟩ := hd _ h
  by_cases hs : 0 ≤ d
  · exact ⟨b,hb,a,ha',by omega⟩
  · exact ⟨a,ha',b,hb,by omega⟩

lemma lessPairs (A : Finset ℕ) :
    2 * (A.offDiag.filter (fun p => p.1 < p.2)).card + A.card = A.card ^ 2 := by
  have he : (A.offDiag.filter (fun p => p.1 < p.2)).card =
      (A.offDiag.filter (fun p => ¬p.1 < p.2)).card := by
    refine card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · rintro ⟨x,y⟩ h
      simp only [mem_filter, mem_offDiag, Prod.swap_prod_mk] at *
      exact ⟨⟨h.1.2.1,h.1.1,by omega⟩,by omega⟩
    · exact fun _ _ _ _ h => Prod.swap_injective h
    · rintro ⟨x,y⟩ h
      simp only [mem_filter, mem_offDiag] at h
      exact ⟨(y,x),mem_filter.mpr ⟨mem_offDiag.mpr ⟨h.1.2.1,h.1.1,by dsimp; omega⟩,
        by dsimp; omega⟩,rfl⟩
  have hs := card_filter_add_card_filter_not (s := A.offDiag) (fun p => p.1 < p.2)
  rw [← he] at hs
  rw [two_mul,hs]
  rw [offDiag_card, sq]
  have h := Nat.le_mul_self A.card
  omega

lemma bdd (N : ℕ) : BddAbove {k : ℕ | ∃ A : Finset ℕ,
    A ⊆ Icc 1 N ∧ ZhaoSolutionFree A ∧ A.card = k} := by
  refine ⟨(Icc 1 N).card, ?_⟩
  rintro k ⟨A,hA,_,rfl⟩
  exact card_le_card hA

lemma optimal (N : ℕ) : ∃ A : Finset ℕ,
    A ⊆ Icc 1 N ∧ ZhaoSolutionFree A ∧ A.card = g N := by
  apply Nat.sSup_mem _ (bdd N)
  exact ⟨0, ∅, empty_subset _, by simp [ZhaoSolutionFree], rfl⟩

lemma allDistances {A : Finset ℕ} (hA : A.Nonempty) (hf : ZhaoSolutionFree A) :
    ∃ D : Finset ℕ, (∀ t ∈ D, ∃ a ∈ A, ∃ b ∈ A, a < b ∧ b - a = t) ∧
      (∀ d e f : ℤ, (d = 0 ∨ d.natAbs ∈ D) → (e = 0 ∨ e.natAbs ∈ D) →
        (f = 0 ∨ f.natAbs ∈ D) → d + 2*e = 3*f → d = e) ∧
      A.card ^ 2 - 2*D.card = A.card := by
  let P := A.offDiag.filter (fun p => p.1 < p.2)
  let D := P.image (fun p => p.2 - p.1)
  have hd : ∀ t ∈ D, ∃ a ∈ A, ∃ b ∈ A, a < b ∧ b - a = t := by
    intro t ht
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp ht
    simp only [P, mem_filter, mem_offDiag] at hp
    exact ⟨a,hp.1.1,b,hp.1.2.1,hp.2,rfl⟩
  refine ⟨D,hd,fun d e f h₁ h₂ h₃ => progression hf d e f
    (signed hA hd h₁) (signed hA hd h₂) (signed hA hd h₃),?_⟩
  have he : D.card = P.card := by
    apply card_image_iff.mpr
    rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
    simp only [P, mem_coe, mem_filter, mem_offDiag] at hab hcd
    obtain ⟨rfl,rfl⟩ := sidon hf hab.1.1 hab.1.2.1 hcd.1.1 hcd.1.2.1 hab.2 he hcd.2
    rfl
  have hc : 2*P.card + A.card = A.card^2 := lessPairs A
  omega

lemma selectEdges {A D : Finset ℕ}
    (hd : ∀ t ∈ D, ∃ a ∈ A, ∃ b ∈ A, a < b ∧ b - a = t) :
    ∃ E : Finset (ℕ × ℕ), E.card = D.card ∧
      (∀ p ∈ E, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2) ∧
      (∀ p ∈ E, p.2 - p.1 ∈ D) ∧
      (∀ p ∈ E, ∀ q ∈ E, p.2 - p.1 = q.2 - q.1 → p = q) := by
  classical
  have hex : ∀ t : ℕ, ∃ p : ℕ × ℕ, t ∉ D ∨
      p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2 ∧ p.2 - p.1 = t := by
    intro t
    by_cases h : t ∈ D
    · obtain ⟨a,ha,b,hb,hab,he⟩ := hd t h
      exact ⟨(a,b),Or.inr ⟨ha,hb,hab,he⟩⟩
    · exact ⟨(0,0),Or.inl h⟩
  choose r hs using hex
  have hr := fun t (h : t ∈ D) => (hs t).resolve_left (not_not.mpr h)
  have dist : ∀ t ∈ D, (r t).2 - (r t).1 = t := fun t h => (hr t h).2.2.2
  refine ⟨D.image r,card_image_iff.mpr ?_,?_,?_,?_⟩
  · intro t ht u hu he
    exact (dist t ht).symm.trans (by rw [he,dist u hu])
  · intro p hp
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    exact ⟨(hr t ht).1,(hr t ht).2.1,(hr t ht).2.2.1⟩
  · intro p hp
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    rwa [dist t ht]
  · intro p hp q hq he
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hq
    rw [dist t ht,dist u hu] at he
    exact congrArg r he

lemma zhaoOfClique {B D : Finset ℕ} {E : Finset (ℕ × ℕ)}
    (hd : ∀ p ∈ E, p.2 - p.1 ∈ D)
    (hu : ∀ p ∈ E, ∀ q ∈ E, p.2 - p.1 = q.2 - q.1 → p = q)
    (hp : ∀ d e f : ℤ, (d = 0 ∨ d.natAbs ∈ D) → (e = 0 ∨ e.natAbs ∈ D) →
      (f = 0 ∨ f.natAbs ∈ D) → d + 2*e = 3*f → d = e)
    (hc : ∀ a ∈ B, ∀ b ∈ B, a < b → (a,b) ∈ E) :
    ZhaoSolutionFree B := by
  have hl : ∀ a ∈ B, ∀ b ∈ B, (a : ℤ)-b = 0 ∨ ((a:ℤ)-b).natAbs ∈ D := by
    intro a ha b hb
    rcases lt_trichotomy a b with h|h|h
    · right
      rw [show ((a:ℤ)-b).natAbs = b-a by omega]
      exact hd _ (hc a ha b hb h)
    · left; omega
    · right
      rw [show ((a:ℤ)-b).natAbs = a-b by omega]
      exact hd _ (hc b hb a ha h)
  have he : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B,
      (a : ℤ)-b = (c:ℤ)-d → a ≠ b → a = c ∧ b = d := by
    intro a ha b hb c hc' d hd' h hne
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · have hq := hu _ (hc a ha b hb hlt) _ (hc c hc' d hd' (by omega)) (by dsimp; omega)
      exact Prod.mk.inj hq
    · have hq := hu _ (hc b hb a ha hlt) _ (hc d hd' c hc' (by omega)) (by dsimp; omega)
      exact (Prod.mk.inj hq).symm
  intro x hx y hy z hz u hu' v hv w hw h
  have hxy := hp _ _ _ (hl x hx u hu') (hl y hy v hv) (hl w hw z hz) (by omega)
  by_cases hx' : x = u
  · have hy' : y = v := by omega
    have hz' : z = w := by omega
    subst u v w
    exact fun _ => rfl
  · obtain ⟨rfl,rfl⟩ := he x hx u hu' y hy v hv hxy hx'
    obtain ⟨rfl,rfl⟩ := he x hx u hu' w hw z hz (by omega) hx'
    intro a
    split_ifs <;> decide

/-- Choosing every distance at an optimizer attains equality. -/
lemma converse (h : OMA.R_Green16_zhao_question_R1.H2) :
  ∀ j : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ A D : Finset ℕ,
    A.Nonempty ∧ A ⊆ Icc 1 N ∧
    (∀ t ∈ D, ∃ a ∈ A, ∃ b ∈ A, a < b ∧ b - a = t) ∧
    (∀ d e f : ℤ, (d = 0 ∨ d.natAbs ∈ D) → (e = 0 ∨ e.natAbs ∈ D) →
      (f = 0 ∨ f.natAbs ∈ D) → d + 2*e = 3*f → d = e) ∧
    N ^ (j+1) * (A.card ^ 2 - 2*D.card) ^ (3*(j+1)) ≤
      (A.card ^ 2) ^ (3*(j+1)) * N ^ 3 := by
  intro j
  obtain ⟨N₀,h₀⟩ := h j
  refine ⟨N₀,?_⟩
  intro N hN
  obtain ⟨hpos,hpow⟩ := h₀ N hN
  obtain ⟨A,hA,hf,ha⟩ := optimal N
  rw [← ha] at hpos hpow
  have hn := card_pos.mp hpos
  obtain ⟨D,hd,hp,hq⟩ := allDistances hn hf
  refine ⟨A,D,hn,hA,hd,hp,?_⟩
  rw [hq]
  calc
    _ ≤ (A.card ^ (3*(j+1)) * N ^ 3) * A.card ^ (3*(j+1)) :=
      Nat.mul_le_mul_right _ hpow
    _ = _ := by rw [sq, mul_pow]; ring

/-- Distance packing inequality, including positivity of the denominator. -/
lemma packing (extract :
  ∀ (A : Finset ℕ) (E : Finset (ℕ × ℕ)),
    (∀ p ∈ E, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2) →
    ∃ B ⊆ A, (∀ a ∈ B, ∀ b ∈ B, a < b → (a,b) ∈ E) ∧
      A.card ^ 2 ≤ B.card * (A.card ^ 2 - 2*E.card))
    {A D : Finset ℕ} {N : ℕ} (hn : A.Nonempty) (hA : A ⊆ Icc 1 N)
    (hd : ∀ t ∈ D, ∃ a ∈ A, ∃ b ∈ A, a < b ∧ b - a = t)
    (hp : ∀ d e f : ℤ, (d = 0 ∨ d.natAbs ∈ D) → (e = 0 ∨ e.natAbs ∈ D) →
      (f = 0 ∨ f.natAbs ∈ D) → d + 2*e = 3*f → d = e) :
    0 < A.card ^ 2 - 2*D.card ∧ A.card ^ 2 ≤ g N * (A.card ^ 2 - 2*D.card) := by
  obtain ⟨E,he,hsub,hlabel,hu⟩ := selectEdges hd
  obtain ⟨B,hB,hcl,hc⟩ := extract A E hsub
  rw [he] at hc
  have hg : B.card ≤ g N :=
    le_csSup (bdd N) ⟨B,Subset.trans hB hA,zhaoOfClique hlabel hu hp hcl,rfl⟩
  have hm := pow_pos (card_pos.mpr hn) 2
  exact ⟨pos_of_mul_pos_right (hm.trans_le hc) (Nat.zero_le _),hc.trans (Nat.mul_le_mul_right _ hg)⟩

/-- Large distance objective. The labels D may miss edges and have any
multiplicities. There is just one ternary constraint on the label alphabet. -/
def H1 : Prop :=
  ∀ j : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ A D : Finset ℕ,
    A.Nonempty ∧ A ⊆ Icc 1 N ∧
    (∀ t ∈ D, ∃ a ∈ A, ∃ b ∈ A, a < b ∧ b - a = t) ∧
    (∀ d e f : ℤ, (d = 0 ∨ d.natAbs ∈ D) → (e = 0 ∨ e.natAbs ∈ D) →
      (f = 0 ∨ f.natAbs ∈ D) → d + 2*e = 3*f → d = e) ∧
    N ^ (j+1) * (A.card ^ 2 - 2*D.card) ^ (3*(j+1)) ≤
      (A.card ^ 2) ^ (3*(j+1)) * N ^ 3

/-- Finite Turán extraction, counting each edge in increasing order once. -/
def H2 : Prop :=
  ∀ (A : Finset ℕ) (E : Finset (ℕ × ℕ)),
    (∀ p ∈ E, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2) →
    ∃ B ⊆ A, (∀ a ∈ B, ∀ b ∈ B, a < b → (a,b) ∈ E) ∧
      A.card ^ 2 ≤ B.card * (A.card ^ 2 - 2*E.card)

theorem main : H1 → H2 → OMA.R_Green16_zhao_question_R1.H2 := by
  intro h₁ h₂ j
  obtain ⟨N₀,h₀⟩ := h₁ j
  refine ⟨N₀,?_⟩
  intro N hN
  obtain ⟨A,D,hn,ha,hd,hp,hpow⟩ := h₀ N hN
  obtain ⟨hq,hg⟩ := packing h₂ hn ha hd hp
  have hm := pow_pos (card_pos.mpr hn) 2
  refine ⟨pos_of_mul_pos_left (hm.trans_le hg) (Nat.zero_le _),?_⟩
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hq (3*(j+1)))
  calc
    _ ≤ _ := hpow
    _ ≤ (g N * (A.card ^ 2 - 2*D.card)) ^ (3*(j+1)) * N ^ 3 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hg _)
    _ = _ := by rw [mul_pow]; ring

end OMA.R_Green16_zhao_question_R1_H2_R1
