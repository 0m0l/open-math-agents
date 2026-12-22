import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R1_H1_R2
import Mathlib

-- Reduction Erdos40.erdos_40.variants.weaker.R1.H1.R2.H1.R1 of step Erdos40.erdos_40.variants.weaker.R1.H1.R2.H1
-- Credit: @i-qedaudit

/-!
# Marked translates in the finite window for Erdős problem 40

Assume a set has at most four ordered representations of each sum. If it stays
above a fixed square-root bound on all prefixes of a sufficiently large window,
it contains two disjoint translates of the same arbitrarily large Sidon set.
Every increasing pair in the first translate forces a distinct sum with exactly
four representations in the ambient set.

For the gap multiplicity bound, divide a window into geometrically separated
annuli. In each annulus, Cauchy–Schwarz in bins of a common width gives a lower
bound for the number of short pairs. The annuli are disjoint, so one gap must
occur many times. The cap on sum representations then makes its translate
intersection Sidon after a single deletion. Coloring starts by the parity of
their quotient by the gap makes the translates disjoint.

The proved step `H1` extracts this pattern. The remaining `H2` asks for a
sparse prefix in every extension of a fixed pattern, with a cutoff that may
depend on the pattern. There are only finitely many patterns in the extraction
window, so their individual cutoffs give a uniform cutoff. `marked_iff` proves
the converse as well.

@NicholasWierenga proved the finite-prefix identity in the root reduction.
@PetrouilFan gave the set-intersection formulation of the parent step.
The off-diagonal pairing in `pair_identity` adapts the swap argument in
`proofs/Erdos1191.erdos_1191.variants.liminf_le.lean`.
-/

namespace OMA.R_Erdos40_erdos_40_variants_weaker_R1_H1_R2_H1_R1
open Finset

lemma five_impossible {B : Finset ℕ} {s : ℕ}
    (hcap : ((antidiagonal s).filter (fun p : ℕ × ℕ => p.1 ∈ B ∧ p.2 ∈ B)).card ≤ 4)
    (u v : Fin 5 → ℕ) (hu : Function.Injective u)
    (hv : ∀ i, u i + v i = s ∧ u i ∈ B ∧ v i ∈ B) : False := by
  have hh := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin 5)))
    (t := (antidiagonal s).filter (fun p : ℕ × ℕ => p.1 ∈ B ∧ p.2 ∈ B))
    (fun i => (u i, v i)) (fun i _ => Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr
      (hv i).1, (hv i).2⟩)
    (fun i _ j _ h => hu (congrArg Prod.fst h))
  simp only [Finset.card_univ, Fintype.card_fin] at hh
  omega

lemma rectangles_incompatible {B : Finset ℕ} {a b h t : ℕ} (hab : a < b)
    (hh : 0 < h) (ht : 0 < t) (hne : h ≠ t)
    (ha0 : a ∈ B) (ha1 : a+h ∈ B) (ha2 : a+t ∈ B) (ha3 : a+h+t ∈ B)
    (hb0 : b ∈ B) (hb1 : b+h ∈ B) (hb2 : b+t ∈ B) (hb3 : b+h+t ∈ B)
    (hcap : ((antidiagonal (a+b+h+t)).filter (fun p : ℕ × ℕ => p.1 ∈ B ∧ p.2 ∈ B)).card ≤ 4) :
    False := by
  let u : Fin 5 → ℕ := ![a, b, b+h, b+t, b+h+t]
  let v : Fin 5 → ℕ := ![b+h+t, a+h+t, a+t, a+h, a]
  apply five_impossible hcap u v
  · intro i j he
    fin_cases i <;> fin_cases j <;> simp [u] at he ⊢ <;> omega
  · intro i
    fin_cases i <;> simp [u, v, *] <;> omega

lemma progressions_must_touch {B : Finset ℕ} {a b h : ℕ} (hab : a < b) (hh : 0 < h)
    (ha0 : a ∈ B) (ha1 : a+h ∈ B) (ha2 : a+h+h ∈ B)
    (hb0 : b ∈ B) (hb1 : b+h ∈ B) (hb2 : b+h+h ∈ B)
    (hcap : ((antidiagonal (a+b+h+h)).filter (fun p : ℕ × ℕ => p.1 ∈ B ∧ p.2 ∈ B)).card ≤ 4) :
    b = a+h := by
  by_contra hne
  let u : Fin 5 → ℕ := ![a, a+h, b, b+h, b+h+h]
  let v : Fin 5 → ℕ := ![b+h+h, b+h, a+h+h, a+h, a]
  apply five_impossible hcap u v
  · intro i j he
    fin_cases i <;> fin_cases j <;> simp [u] at he ⊢ <;> omega
  · intro i
    fin_cases i <;> simp [u, v, *] <;> omega

lemma cap_for_all {B : Finset ℕ} {U : ℕ} (hB : B ⊆ range (U+1))
    (hcap : ∀ s ∈ range (2*U+1), ((antidiagonal s).filter (fun p : ℕ × ℕ => p.1∈B ∧ p.2∈B)).card ≤ 4)
    (s : ℕ) : ((antidiagonal s).filter (fun p : ℕ × ℕ => p.1∈B ∧ p.2∈B)).card ≤ 4 := by
  by_cases h : s ∈ range (2*U+1)
  · exact hcap _ h
  have he : ((antidiagonal s).filter (fun p : ℕ × ℕ => p.1∈B ∧ p.2∈B)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨x,y⟩ hh
    obtain ⟨hs,hx,hy⟩ := mem_filter.mp hh
    have hxy := HasAntidiagonal.mem_antidiagonal.mp hs
    have h1 := mem_range.mp (hB hx)
    have h2 := mem_range.mp (hB hy)
    simp only [mem_range,not_lt] at *
    omega
  simp [he]

lemma sidon_of_gaps (C : Finset ℕ)
    (hu : ∀ t : ℕ, 0<t → ∀ a ∈ C, a+t∈C → ∀ b ∈ C, b+t∈C → a=b) : IsSidon (C : Set ℕ) := by
  intro a ha b hb c hc e he hs
  rcases lt_trichotomy a b with h | h | h
  · have hh := hu (b-a) (by omega) a ha (by simpa [Nat.add_sub_of_le h.le] using hb)
      e he (by rwa [show e+(b-a)=c by omega])
    exact Or.inr ⟨hh,by omega⟩
  · exact Or.inl ⟨h,by omega⟩
  · have hh := hu (a-b) (by omega) b hb (by simpa [Nat.add_sub_of_le h.le] using ha)
      c hc (by rwa [show c+(a-b)=e by omega])
    exact Or.inr ⟨by omega,hh.symm⟩

/-- In each translate intersection, deleting at most one start makes all positive differences unique. -/
theorem intersection_almost_sidon {B : Finset ℕ} {h : ℕ} (hh : 0 < h)
    (cap : ∀ s : ℕ, ((antidiagonal s).filter (fun p : ℕ × ℕ => p.1∈B ∧ p.2∈B)).card ≤ 4) :
    ∃ C ⊆ B.filter (fun x => x+h∈B),
      (B.filter (fun x => x+h∈B)).card ≤ C.card+1 ∧ IsSidon (C : Set ℕ) := by
  classical
  let D := B.filter (fun x => x+h∈B)
  let E := D.filter (fun x => x+h∈D)
  let z := if ne : E.Nonempty then ne.choose else 0
  refine ⟨D.erase z,erase_subset _ _,?_,sidon_of_gaps _ ?_⟩
  · change D.card ≤ (D.erase z).card+1
    by_cases hz : z ∈ D
    · exact (card_erase_add_one hz).ge
    · simp [erase_eq_of_notMem hz]
  intro t ht a ha ha' b hb hb'
  obtain ⟨haz,haD⟩ := mem_erase.mp ha
  obtain ⟨_,hat⟩ := mem_erase.mp ha'
  obtain ⟨hbz,hbD⟩ := mem_erase.mp hb
  obtain ⟨_,hbt⟩ := mem_erase.mp hb'
  have rect (a b : ℕ) (hab : a < b) (hne : h ≠ t)
      (h0 : a∈D) (h1 : a+t∈D) (h2 : b∈D) (h3 : b+t∈D) : False := by
    obtain ⟨a0,a1⟩ := mem_filter.mp h0
    obtain ⟨a2,a3⟩ := mem_filter.mp h1
    obtain ⟨b0,b1⟩ := mem_filter.mp h2
    obtain ⟨b2,b3⟩ := mem_filter.mp h3
    exact rectangles_incompatible hab hh ht hne a0 a1 a2 (by rwa [add_right_comm]) b0 b1 b2
      (by rwa [add_right_comm]) (cap _)
  by_cases hht : h = t
  · subst t
    have nE : E.Nonempty := ⟨a, mem_filter.mpr ⟨haD,hat⟩⟩
    have hzE : z ∈ E := by dsimp [z]; rw [dif_pos nE]; exact nE.choose_spec
    have haE : a ∈ E := mem_filter.mpr ⟨haD,hat⟩
    have hbE : b ∈ E := mem_filter.mpr ⟨hbD,hbt⟩
    have close {x y : ℕ} (hx : x∈E) (hy : y∈E) (hxy : x<y) : y=x+h := by
      obtain ⟨x0,x1⟩ := mem_filter.mp hx
      obtain ⟨y0,y1⟩ := mem_filter.mp hy
      exact progressions_must_touch hxy hh (mem_filter.mp x0).1 (mem_filter.mp x0).2
        (mem_filter.mp x1).2 (mem_filter.mp y0).1 (mem_filter.mp y0).2 (mem_filter.mp y1).2 (cap _)
    have dis {x y : ℕ} (hx : x∈E) (hy : y∈E) (hxy : x ≠ y) : y=x+h ∨ x=y+h := by
      obtain h | h := lt_or_gt_of_ne hxy
      · exact Or.inl (close hx hy h)
      · exact Or.inr (close hy hx h)
    by_contra hn
    rcases dis haE hbE hn with h1 | h1 <;> rcases dis haE hzE haz with h2 | h2 <;>
      rcases dis hbE hzE hbz with h3 | h3 <;> omega
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlo | hlo
    · exact rect a b hlo hht haD hat hbD hbt
    · exact rect b a hlo hht hbD hbt haD hat

lemma separated_half (C : Finset ℕ) {h : ℕ} (hh : 0<h) :
    ∃ S ⊆ C, C.card ≤ 2*S.card ∧ ∀ x ∈ S, x+h ∉ S := by
  classical
  let P := C.filter (fun x => x/h%2=0)
  let Q := C.filter (fun x => ¬ x/h%2=0)
  have hsum : P.card+Q.card=C.card := card_filter_add_card_filter_not _
  by_cases hle : Q.card ≤ P.card
  · refine ⟨P,filter_subset _ _,by omega,?_⟩
    intro x hx hplus
    have hi := (mem_filter.mp hx).2
    have hp := (mem_filter.mp hplus).2
    change (x+h)/h%2=0 at hp
    rw [Nat.add_div_right x hh] at hp
    omega
  · refine ⟨Q,filter_subset _ _,by omega,?_⟩
    intro x hx hplus
    have hi := (mem_filter.mp hx).2
    have hp := (mem_filter.mp hplus).2
    change ¬(x+h)/h%2=0 at hp
    rw [Nat.add_div_right x hh] at hp
    omega

lemma cross_card {a b h : ℕ} (hab : a<b) (hh : 0<h) (hd : a+h ≠ b) :
    ({(a,b+h),(b+h,a),(a+h,b),(b,a+h)} : Finset (ℕ × ℕ)).card = 4 := by
  have h1 : (a,b+h) ∉ ({(b+h,a),(a+h,b),(b,a+h)} : Finset (ℕ × ℕ)) := by
    simp only [mem_insert,mem_singleton,Prod.mk.injEq]
    omega
  have h2 : (b+h,a) ∉ ({(a+h,b),(b,a+h)} : Finset (ℕ × ℕ)) := by
    simp only [mem_insert,mem_singleton,Prod.mk.injEq]
    omega
  have h3 : (a+h,b) ∉ ({(b,a+h)} : Finset (ℕ × ℕ)) := by
    simp only [mem_singleton,Prod.mk.injEq]
    omega
  rw [card_insert_of_notMem h1,card_insert_of_notMem h2,card_insert_of_notMem h3,card_singleton]

theorem cross_saturated {B : Finset ℕ} {a b h : ℕ} (hab : a < b) (hh : 0<h)
    (hd : a+h ≠ b) (ha : a∈B) (hah : a+h∈B) (hb : b∈B) (hbh : b+h∈B)
    (hc : ((antidiagonal (a+b+h)).filter (fun p : ℕ × ℕ => p.1∈B ∧ p.2∈B)).card ≤ 4) :
    (antidiagonal (a+b+h)).filter (fun p : ℕ × ℕ => p.1∈B ∧ p.2∈B) =
      {(a,b+h),(b+h,a),(a+h,b),(b,a+h)} := by
  let P : Finset (ℕ × ℕ) := {(a,b+h),(b+h,a),(a+h,b),(b,a+h)}
  have hsub : P ⊆ (antidiagonal (a+b+h)).filter (fun p : ℕ × ℕ => p.1∈B ∧ p.2∈B) := by
    intro p hp
    rcases (by simpa only [P,mem_insert,mem_singleton] using hp :
      p=(a,b+h) ∨ p=(b+h,a) ∨ p=(a+h,b) ∨ p=(b,a+h)) with rfl | rfl | rfl | rfl <;>
      apply mem_filter.mpr <;> constructor
    all_goals first | apply HasAntidiagonal.mem_antidiagonal.mpr; dsimp; omega | exact ⟨by assumption,by assumption⟩
  have h4 : 4 ≤ P.card := (cross_card hab hh hd).ge
  exact (Finset.eq_of_subset_of_card_le hsub (hc.trans h4)).symm

lemma card_sum_bound {B S : Finset ℕ} {n : ℕ} (hSB : S ⊆ B)
    (hn : ∀ x ∈ S, x ≤ n)
    (hcap : ∀ s : ℕ, ((antidiagonal s).filter (fun p : ℕ × ℕ => p.1∈B ∧ p.2∈B)).card ≤ 4) :
    S.card^2 ≤ 4*(2*n+1) := by
  have h := Finset.card_le_mul_card_image_of_maps_to (f := fun p : ℕ × ℕ => p.1+p.2)
    (s := S ×ˢ S) (t := range (2*n+1))
    (fun ⟨a,b⟩ h => by
      obtain ⟨ha,hb⟩ := mem_product.mp h
      exact mem_range.mpr (by have := hn a ha; have := hn b hb; dsimp; omega)) 4
    (fun y _ => (Finset.card_le_card (t := (antidiagonal y).filter (fun p : ℕ × ℕ => p.1∈B ∧ p.2∈B))
      (by
        rintro ⟨a,b⟩ h
        obtain ⟨hab,hs⟩ := mem_filter.mp h
        obtain ⟨ha,hb⟩ := mem_product.mp hab
        exact mem_filter.mpr ⟨HasAntidiagonal.mem_antidiagonal.mpr hs,hSB ha,hSB hb⟩)).trans (hcap y))
  simpa [pow_two] using h

lemma indexed_count {α : Type*} [DecidableEq α] (I : Finset ℕ) (F : ℕ → Finset α) (T : Finset α)
    (hin : ∀ i ∈ I, F i ⊆ T)
    (uniq : ∀ i ∈ I, ∀ j ∈ I, ∀ a ∈ F i, a ∈ F j → i=j) :
    ∑ i ∈ I, (F i).card ≤ T.card := by
  rw [← Finset.card_sigma]
  apply Finset.card_le_card_of_injOn (fun p : Σ _ : ℕ, α => p.2)
  · intro p hp
    obtain ⟨i,ha⟩ := Finset.mem_sigma.mp hp
    exact hin _ i ha
  · rintro ⟨i,a⟩ hi ⟨j,b⟩ hj he
    change a=b at he
    subst b
    obtain ⟨hi,ha⟩ := Finset.mem_sigma.mp hi
    obtain ⟨hj,hb⟩ := Finset.mem_sigma.mp hj
    have e := uniq i hi j hj a ha hb
    subst j; rfl

/-- Sorting the two entries gives exactly half of the off-diagonal ordered pairs. -/
lemma pair_identity (S : Finset ℕ) :
    S.card^2 = 2*((S ×ˢ S).filter fun p => p.1 < p.2).card + S.card := by
  let P := (S ×ˢ S).filter fun p => p.1 < p.2
  let Q := (S ×ˢ S).filter fun p => p.2 < p.1
  have hdis : Disjoint P Q := disjoint_filter.2 fun _ _ h1 h2 => by omega
  have hu : P ∪ Q = S.offDiag := by
    ext ⟨a,b⟩
    simp only [P,Q,mem_union,mem_filter,mem_product,mem_offDiag]
    by_cases ha : a∈S <;> by_cases hb : b∈S <;> simp [ha,hb]
  have hcard : P.card = Q.card := Finset.card_bij (fun p _ => (p.2,p.1))
    (fun p hp => by
      simp only [P,Q,mem_filter,mem_product] at hp ⊢
      exact ⟨⟨hp.1.2,hp.1.1⟩,hp.2⟩)
    (fun _ _ _ _ e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e))
    (fun q hq => ⟨(q.2,q.1),by
      simp only [P,Q,mem_filter,mem_product] at hq ⊢
      exact ⟨⟨hq.1.2,hq.1.1⟩,hq.2⟩,rfl⟩)
  have hc := card_union_of_disjoint hdis
  rw [hu,offDiag_card,← hcard] at hc
  change S.card^2 = 2*P.card+S.card
  have := Nat.le_mul_self S.card
  simp only [pow_two]; omega

lemma bin_bound (S : Finset ℕ) {H K : ℕ} (hH : 0 < H)
    (hS : ∀ x ∈ S, 1 ≤ x ∧ x ≤ K*H) :
    S.card^2 ≤ K*(2*((S ×ˢ S).filter (fun p => p.1 < p.2 ∧ p.2 ≤ p.1+H)).card+S.card) := by
  let F (i : ℕ) := S.filter (fun x => (x-1)/H=i)
  let P (i : ℕ) := (F i ×ˢ F i).filter (fun p => p.1<p.2)
  let T := (S ×ˢ S).filter (fun p => p.1<p.2 ∧ p.2 ≤ p.1+H)
  have hmass : S.card = ∑ i ∈ range K, (F i).card :=
    card_eq_sum_card_fiberwise (f := fun x => (x-1)/H) (fun x hx =>
      mem_range.mpr ((Nat.div_lt_iff_lt_mul hH).2 (by obtain ⟨h1,h2⟩ := hS x hx; omega)))
  have hsub (i : ℕ) : P i ⊆ T := by
    rintro ⟨a,b⟩ hp
    obtain ⟨hF,hab⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hF
    obtain ⟨ha,h1⟩ := mem_filter.mp ha
    obtain ⟨hb,h2⟩ := mem_filter.mp hb
    refine mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hab,?_⟩
    have aa := Nat.div_add_mod (a-1) H
    have bb := Nat.div_add_mod (b-1) H
    change (a-1)/H=i at h1
    change (b-1)/H=i at h2
    rw [h1] at aa; rw [h2] at bb
    have := Nat.mod_lt (b-1) hH
    have := (hS a ha).1; have := (hS b hb).1
    dsimp; omega
  have hpack : ∑ i ∈ range K, (P i).card ≤ T.card := indexed_count _ _ _ (fun i _ => hsub i)
    (fun i _ j _ xy hi hj => ((mem_filter.mp (mem_product.mp (mem_filter.mp hi).1).1).2).symm.trans
      (mem_filter.mp (mem_product.mp (mem_filter.mp hj).1).1).2)
  have hsq := sq_sum_le_card_mul_sum_sq (s := range K) (f := fun i => (F i).card)
  simp only [card_range,Nat.cast_id,← hmass] at hsq
  have hpt (i : ℕ) : (F i).card^2 = 2*(P i).card+(F i).card := pair_identity (F i)
  simp_rw [hpt] at hsq
  rw [sum_add_distrib,← mul_sum,← hmass] at hsq
  exact hsq.trans (Nat.mul_le_mul_left K (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hpack) _))

lemma short_pair_upper (B : Finset ℕ) (H m : ℕ)
    (h : ∀ t ∈ Icc 1 H, (B.filter (fun x => x+t∈B)).card ≤ m) :
    ((B ×ˢ B).filter (fun p => p.1<p.2 ∧ p.2 ≤ p.1+H)).card ≤ m*H := by
  let T := (B ×ˢ B).filter (fun p => p.1<p.2 ∧ p.2 ≤ p.1+H)
  have hh := Finset.card_le_mul_card_image_of_maps_to (s := T) (t := Icc 1 H)
    (f := fun p : ℕ × ℕ => p.2-p.1)
    (fun p hp => by obtain ⟨_,h1,h2⟩ := mem_filter.mp hp; exact mem_Icc.mpr ⟨by omega,by omega⟩)
    m (fun t ht => (Finset.card_le_card_of_injOn Prod.fst (t := B.filter (fun x => x+t∈B))
      (by
        rintro ⟨a,b⟩ hh
        obtain ⟨hT,hd⟩ := mem_filter.mp hh
        obtain ⟨hB,h1,_⟩ := mem_filter.mp hT
        obtain ⟨ha,hb⟩ := mem_product.mp hB
        change b-a=t at hd
        exact mem_filter.mpr ⟨ha,by rwa [show a+t=b by dsimp at h1; omega]⟩)
      (by
        rintro ⟨a,b⟩ ha ⟨c,e⟩ hc he
        obtain ⟨hT,hd⟩ := mem_filter.mp ha
        obtain ⟨hU,hf⟩ := mem_filter.mp hc
        have hh := (mem_filter.mp hT).2.1
        have hi := (mem_filter.mp hU).2.1
        apply Prod.ext <;> dsimp at * <;> omega)).trans (h _ ht))
  simpa [T] using hh

lemma annular_cost (S : Finset ℕ) {D A X : ℕ} (hA : 0 < A) (hX : 0 < X)
    (hbig : 4*D^2*A ≤ X) (hmass : A*X ≤ 2*S.card)
    (hS : ∀ x ∈ S, 1 ≤ x ∧ x ≤ (D*A)^2 * X^2) :
    X^2 ≤ 16*D^2 * ((S ×ˢ S).filter (fun p => p.1<p.2 ∧ p.2 ≤ p.1+X^2)).card := by
  let P := ((S ×ˢ S).filter (fun p => p.1<p.2 ∧ p.2 ≤ p.1+X^2)).card
  have hn : 2*(D*A)^2 ≤ S.card := by
    have hmul := Nat.mul_le_mul_left A hbig
    nlinarith only [hmul,hmass]
  have hh := bin_bound S (sq_pos_of_pos hX) hS
  change S.card^2 ≤ (D*A)^2*(2*P+S.card) at hh
  have hK := Nat.mul_le_mul_right S.card hn
  have hs : S.card^2 ≤ 4*(D*A)^2*P := by nlinarith only [hh,hK]
  have hx := Nat.pow_le_pow_left hmass 2
  have hcancel : A^2*X^2 ≤ A^2*(16*D^2*P) := by nlinarith only [hx,hs]
  exact Nat.le_of_mul_le_mul_left hcancel (sq_pos_of_pos hA)

/-- For J=16d⁴m+1 disjoint scales, a set that stays above the prescribed
square-root bound has one short difference with more than m occurrences. -/
theorem popular_window (d L m : ℕ) (hd : 0<d) :
    let D := d^2
    let J := 16*D^2*m+1
    let R := 16*D
    let X := 4*D^2*R^J+L+1
    let H := X^2
    let U := (D*R^J*X)^2
    ∀ B : Finset ℕ,
      (∀ s : ℕ, ((antidiagonal s).filter (fun p : ℕ × ℕ => p.1∈B ∧ p.2∈B)).card ≤ 4) →
      (∀ n ∈ Icc L U, n ≤ (D*(B.filter (fun x => 1≤x ∧ x≤n)).card)^2) →
      ∃ h ∈ Icc 1 H, m < (B.filter (fun x => x+h∈B)).card := by
  intro D J R X H U B cap dense
  have hD : 0<D := sq_pos_of_pos hd
  have hR : 0<R := by dsimp [R]; positivity
  have hX : 0<X := by dsimp [X]; omega
  have hH : 0<H := sq_pos_of_pos hX
  let T (j : ℕ) := (D*R^j*X)^2
  let F (j : ℕ) := B.filter (fun x => 1≤x ∧ x≤T j)
  let S (j : ℕ) := B.filter (fun x => T j<x ∧ x≤T (j+1))
  let pairs (C : Finset ℕ) := (C ×ˢ C).filter (fun p => p.1<p.2 ∧ p.2≤p.1+H)
  have monoT : Monotone T := by
    intro i j hij
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_right X (Nat.mul_le_mul_left D (Nat.pow_le_pow_right hR hij))) 2
  have lo : L ≤ T 0 := by
    have h1 : L ≤ X := by dsimp [X]; omega
    have h2 : X ≤ D*R^0*X := by simpa using Nat.mul_le_mul_right X hD
    exact h1.trans (h2.trans (Nat.le_self_pow (by decide : 2≠0) _))
  have per (j : ℕ) (hj : j ∈ range J) : H ≤ 16*D^2*(pairs (S j)).card := by
    have hjJ : j+1≤J := mem_range.mp hj
    let A := R^(j+1)
    have hA : 0<A := pow_pos hR _
    have hbig : 4*D^2*A ≤ X := by
      have h := Nat.mul_le_mul_left (4*D^2) (Nat.pow_le_pow_right hR hjJ)
      dsimp [A,X]; omega
    have hh := dense (T (j+1)) (mem_Icc.mpr ⟨lo.trans (monoT (Nat.zero_le _)),monoT hjJ⟩)
    change (D*A*X)^2 ≤ (D*(F (j+1)).card)^2 at hh
    have hl : A*X ≤ (F (j+1)).card := by
      have h := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hh
      rw [mul_assoc] at h
      exact Nat.le_of_mul_le_mul_left h hD
    have hu : (F j).card ≤ 4*(D*R^j*X) := by
      have h := card_sum_bound (S := F j) (n := T j) (fun _ hx => (mem_filter.mp hx).1)
        (fun _ hx => (mem_filter.mp hx).2.2) cap
      have hpos : 0 < D*R^j*X := by positivity
      change (F j).card^2 ≤ 4*(2*(D*R^j*X)^2+1) at h
      by_contra! hnot
      have hsq := Nat.pow_le_pow_left (show 4*(D*R^j*X)+1 ≤ (F j).card from hnot) 2
      nlinarith only [h,hsq,hpos,sq_nonneg (D*R^j*X)]
    have hun : F (j+1) ⊆ F j ∪ S j := by
      intro x hx
      obtain ⟨hb,h1,h2⟩ := mem_filter.mp hx
      by_cases hn : x≤T j
      · exact mem_union_left _ (mem_filter.mpr ⟨hb,h1,hn⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hb,by omega,h2⟩)
    have htotal := (Finset.card_le_card hun).trans (Finset.card_union_le _ _)
    have hax : A*X=16*(D*R^j*X) := by dsimp [A]; rw [pow_succ]; dsimp only [R]; ring
    apply annular_cost (S j) hA hX hbig (by omega)
    intro x hx
    obtain ⟨_,h1,h2⟩ := mem_filter.mp hx
    refine ⟨by omega,?_⟩
    change x ≤ (D*A*X)^2 at h2
    rwa [mul_pow] at h2
  have pack : ∑ j ∈ range J, (pairs (S j)).card ≤ (pairs B).card := by
    apply indexed_count
    · intro i _ xy hxy
      obtain ⟨h,hr⟩ := mem_filter.mp hxy
      obtain ⟨ha,hb⟩ := mem_product.mp h
      exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp hb).1⟩,hr⟩
    · intro i _ j _ xy hi hj
      have h1 := (mem_filter.mp (mem_product.mp (mem_filter.mp hi).1).1).2
      have h2 := (mem_filter.mp (mem_product.mp (mem_filter.mp hj).1).1).2
      rcases lt_trichotomy i j with h | h | h
      · have := monoT (show i+1 ≤ j from h); omega
      · exact h
      · have := monoT (show j+1 ≤ i from h); omega
  by_contra! nope
  have upper : (pairs B).card ≤ m*H := short_pair_upper B H m nope
  have lower := Finset.sum_le_sum (s := range J) (f := fun _ => H) per
  simp only [sum_const,card_range,smul_eq_mul,← mul_sum] at lower
  have final : J*H ≤ (16*D^2*m)*H := by
    rw [mul_assoc]
    exact lower.trans (Nat.mul_le_mul_left _ (pack.trans upper))
  have := Nat.le_of_mul_le_mul_right final hH
  dsimp [J] at this; omega

/-- A dense finite window supplies a marked Sidon set and its disjoint translate. -/
def H1 : Prop := ∀ d L m : ℕ, 0<d → ∃ U : ℕ, ∀ B : Finset ℕ, B ⊆ range (U+1) →
    (∀ s : ℕ, ((antidiagonal s).filter (fun p : ℕ × ℕ => p.1∈B ∧ p.2∈B)).card ≤ 4) →
    (∀ n ∈ Finset.Icc L U, n ≤ (d^2*((B : Set ℕ) ∩ Set.Icc 1 n).ncard)^2) →
    ∃ h ∈ Finset.Icc 1 U, ∃ C ∈ (range (U+1)).powerset, m ≤ C.card ∧ IsSidon (C : Set ℕ) ∧
      (∀ x ∈ C, x+h ∉ C) ∧ ∀ x ∈ C, x ∈ B ∧ x+h ∈ B

/-- For each fixed marked pattern, its extensions have a sparse prefix by a horizon
that may depend on the pattern. Cross sums already have their precise four representations. -/
def H2 : Prop := ∀ d L : ℕ, 0<d → ∃ m : ℕ, ∃ F : ℕ → Finset ℕ → ℕ, ∀ h : ℕ, ∀ C : Finset ℕ,
    0<h → m ≤ C.card → IsSidon (C : Set ℕ) → (∀ x ∈ C, x+h ∉ C) →
    ∀ B : Finset ℕ, (∀ x ∈ C, x∈B ∧ x+h∈B) →
      (∀ a ∈ C, ∀ b ∈ C, a<b →
        (antidiagonal (a+b+h)).filter (fun p : ℕ × ℕ => p.1∈B ∧ p.2∈B) =
          {(a,b+h),(b+h,a),(a+h,b),(b,a+h)}) →
      (∀ s : ℕ, (∀ a ∈ C, ∀ b ∈ C, a<b → a+b+h ≠ s) →
        ((antidiagonal s).filter (fun p : ℕ × ℕ => p.1∈B ∧ p.2∈B)).card ≤ 4) →
      ∃ n ∈ Finset.Icc L (F h C), (d^2*((B : Set ℕ) ∩ Set.Icc 1 n).ncard)^2 < n

theorem marked_window : H1 := by
  intro d L m hd
  let D := d^2
  let J := 16*D^2*(2*m+1)+1
  let R := 16*D
  let X := 4*D^2*R^J+L+1
  let H := X^2
  let U := (D*R^J*X)^2
  refine ⟨U,?_⟩
  intro B hB cap dense
  have hD : 0<D := sq_pos_of_pos hd
  have hR : 0<R := by dsimp [R]; positivity
  have hu : H ≤ U :=
    Nat.pow_le_pow_left (by simpa using Nat.mul_le_mul_right X (show 1 ≤ D*R^J from Nat.mul_pos hD (pow_pos hR _))) 2
  obtain ⟨h,hh,hpopular⟩ := popular_window d L (2*m+1) hd B cap (by
    intro n hn
    rw [← OMA.R_Erdos40_erdos_40_variants_weaker_R1.finite_prefix_count]
    exact dense n hn)
  have hp : 0<h := (mem_Icc.mp hh).1
  obtain ⟨A,hA,hsize,hsid⟩ := intersection_almost_sidon hp cap
  obtain ⟨C,hC,hhalf,hsep⟩ := separated_half A hp
  have contained (x : ℕ) (hx : x∈C) : x∈B ∧ x+h∈B := mem_filter.mp (hA (hC hx))
  exact ⟨h,mem_Icc.mpr ⟨hp,(mem_Icc.mp hh).2.trans hu⟩,C,
    mem_powerset.mpr (fun x hx => hB (contained x hx).1),by omega,
    (fun a ha b hb c hc e he hsum => hsid a (hC ha) b (hC hb) c (hC hc) e (hC he) hsum),hsep,contained⟩

lemma rep_mono {A B : Finset ℕ} (hs : A ⊆ B) (s : ℕ) :
    ((antidiagonal s).filter (fun p : ℕ × ℕ => p.1∈A ∧ p.2∈A)).card ≤
    ((antidiagonal s).filter (fun p : ℕ × ℕ => p.1∈B ∧ p.2∈B)).card := by
  apply card_le_card
  intro p hp
  obtain ⟨hm,h1,h2⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hm,hs h1,hs h2⟩

lemma cut_prefix (B : Finset ℕ) {U n : ℕ} (h : n≤U) :
    (((B ∩ range (U+1) : Finset ℕ) : Set ℕ) ∩ Set.Icc 1 n).ncard =
      ((B : Set ℕ) ∩ Set.Icc 1 n).ncard := by
  congr 1
  ext x
  simp only [Set.mem_inter_iff,mem_coe,mem_inter,mem_range,Set.mem_Icc]
  constructor
  · rintro ⟨⟨hb,_⟩,h1,h2⟩
    exact ⟨hb,h1,h2⟩
  · rintro ⟨hb,h1,h2⟩
    exact ⟨⟨hb,by omega⟩,h1,h2⟩

theorem main : H1 → H2 → OMA.R_Erdos40_erdos_40_variants_weaker_R1_H1_R2.H1 := by
  intro h1 h2 d L hd
  classical
  obtain ⟨m,F,hV⟩ := h2 d L hd
  obtain ⟨U0,hU⟩ := h1 d L m hd
  let V (z : ℕ × Finset ℕ) := F z.1 z.2
  let marks := (range (U0+1)) ×ˢ (range (U0+1)).powerset
  let U := max U0 (marks.sup V)
  refine ⟨U,?_⟩
  intro B hB cap
  have hall := cap_for_all (mem_powerset.mp hB) cap
  by_contra! dense
  let B0 := B ∩ range (U0+1)
  obtain ⟨h,hh,C,hC,hmC,hsid,sep,inc⟩ := hU B0 inter_subset_right
    (fun s => (rep_mono (B := B) inter_subset_left s).trans (hall s)) (by
      intro n hn
      rw [cut_prefix B (mem_Icc.mp hn).2]
      have hx := mem_Icc.mp hn
      exact dense n (mem_Icc.mpr ⟨hx.1,hx.2.trans (le_max_left ..)⟩))
  have mark : (h,C) ∈ marks := mem_product.mpr ⟨mem_range.mpr (by have := (mem_Icc.mp hh).2; omega),hC⟩
  have ins (x : ℕ) (hx : x∈C) : x∈B ∧ x+h∈B :=
    ⟨(mem_inter.mp (inc x hx).1).1,(mem_inter.mp (inc x hx).2).1⟩
  obtain ⟨n,hn,hsmall⟩ := hV h C (mem_Icc.mp hh).1 hmC hsid sep B ins (by
    intro a ha b hb hab
    have hne : a+h ≠ b := fun e => sep a ha (e ▸ hb)
    exact cross_saturated hab (mem_Icc.mp hh).1 hne (ins a ha).1 (ins a ha).2
      (ins b hb).1 (ins b hb).2 (hall _))
    (fun s _ => hall s)
  have hbnd : V (h,C) ≤ U := (Finset.le_sup mark).trans (le_max_right ..)
  exact (dense n (mem_Icc.mpr ⟨(mem_Icc.mp hn).1,(mem_Icc.mp hn).2.trans hbnd⟩)).not_gt hsmall

lemma card_four_le {α : Type*} [DecidableEq α] (a b c e : α) :
    ({a,b,c,e} : Finset α).card ≤ 4 := by
  have h1 := Finset.card_insert_le a ({b,c,e} : Finset α)
  have h2 := Finset.card_insert_le b ({c,e} : Finset α)
  have h3 := Finset.card_insert_le c ({e} : Finset α)
  rw [card_singleton] at h3
  omega

/-- The original uniform obstruction implies the pattern-dependent obstruction as well. -/
theorem marked_iff : OMA.R_Erdos40_erdos_40_variants_weaker_R1_H1_R2.H1 ↔ H2 := by
  refine ⟨?_,main marked_window⟩
  intro hw d L hd
  obtain ⟨U,hU⟩ := hw d L hd
  refine ⟨1,fun _ _ => U,?_⟩
  intro h C _ _ _ _ B _ hs hr
  have allcap (s : ℕ) :
      ((antidiagonal s).filter (fun p : ℕ × ℕ => p.1∈B ∧ p.2∈B)).card ≤ 4 := by
    by_cases ok : ∃ a ∈ C, ∃ b ∈ C, a < b ∧ a+b+h=s
    · obtain ⟨a,ha,b,hb,hab,rfl⟩ := ok
      rw [hs a ha b hb hab]
      exact card_four_le _ _ _ _
    · apply hr
      exact fun a ha b hb hab he => ok ⟨a,ha,b,hb,hab,he⟩
  obtain ⟨n,hn,hsmall⟩ := hU (B ∩ range (U+1)) (mem_powerset.mpr inter_subset_right)
    (fun s _ => (rep_mono (B := B) inter_subset_left s).trans (allcap s))
  exact ⟨n,hn,by rwa [cut_prefix B (mem_Icc.mp hn).2] at hsmall⟩

/-- Every increasing marked pair forces a different sum with exactly four ordered representations. -/
theorem count_saturated {B C : Finset ℕ} {h U : ℕ} (hh : 0<h)
    (hB : B ⊆ range (U+1)) (hsid : IsSidon (C : Set ℕ))
    (hsep : ∀ x ∈ C, x+h ∉ C) (ins : ∀ x ∈ C, x∈B ∧ x+h∈B)
    (cap : ∀ s : ℕ, ((antidiagonal s).filter (fun p : ℕ × ℕ => p.1∈B ∧ p.2∈B)).card ≤ 4) :
    C.card^2 ≤ 2*((range (2*U+1)).filter (fun s =>
      ((antidiagonal s).filter (fun p : ℕ × ℕ => p.1∈B ∧ p.2∈B)).card=4)).card + C.card := by
  let T := (range (2*U+1)).filter (fun s =>
    ((antidiagonal s).filter (fun p : ℕ × ℕ => p.1∈B ∧ p.2∈B)).card=4)
  let P := (C ×ˢ C).filter fun p => p.1<p.2
  have hle : P.card ≤ T.card := Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => p.1+p.2+h) (by
    rintro ⟨a,b⟩ hp
    obtain ⟨hboth,hab⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hboth
    have hab' : a<b := hab
    have hn : a+h ≠ b := fun he => hsep a ha (he ▸ hb)
    obtain ⟨a0,a1⟩ := ins a ha
    obtain ⟨b0,b1⟩ := ins b hb
    change a+b+h ∈ T
    refine mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp (hB a0); have := mem_range.mp (hB b1); omega),?_⟩
    rw [cross_saturated hab' hh hn a0 a1 b0 b1 (cap _),cross_card hab' hh hn]) (by
    rintro ⟨a,b⟩ h1 ⟨c,e⟩ h2 he
    obtain ⟨hab,hlt⟩ := mem_filter.mp h1
    obtain ⟨hce,hlt'⟩ := mem_filter.mp h2
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨hc,he'⟩ := mem_product.mp hce
    change a+b+h=c+e+h at he
    change a<b at hlt
    change c<e at hlt'
    rcases hsid a ha c hc b hb e he' (by omega) with hh | hh
    · exact Prod.ext hh.1 hh.2
    · obtain ⟨_,_⟩ := hh; omega)
  rw [pair_identity C]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 hle) _

/-- The translate intersection of a cap-four set can genuinely fail to be Sidon. -/
theorem four_term_sharp :
    (∀ s : ℕ, ((antidiagonal s).filter (fun p : ℕ × ℕ => p.1∈range 4 ∧ p.2∈range 4)).card ≤ 4) ∧
    ¬IsSidon (((range 4).filter (fun x => x+1∈range 4) : Finset ℕ) : Set ℕ) := by
  constructor
  · exact cap_for_all (U := 3) (by decide) (by decide +kernel)
  · intro hsid
    have hh := hsid 1 (by decide) 0 (by decide) 1 (by decide) 2 (by decide) (by decide)
    rcases hh with ⟨h,_⟩ | ⟨h,_⟩ <;> omega

end OMA.R_Erdos40_erdos_40_variants_weaker_R1_H1_R2_H1_R1
