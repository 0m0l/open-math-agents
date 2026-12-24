import OMAReductions.R_Erdos151_erdos_151_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

/- Credit: Astra 6.3 Medium.

A non-brace has a side with one more row than column and all the column
neighbours inside. Choose a smallest such side (in either orientation)
avoiding the marked edge. Complete it by adding a column adjacent to the
three deficient rows. Three-edge-connectivity ensures that no row needs
two new edges. Minimality gives the two brace inequalities, since a
smaller tight cut has a side away from the new column.

Fixing the row matched to the new column permits one fixed completion
of the exterior by Hall's theorem. Extending permutations then shows that
the sign of a matching in the piece depends only on that row. Thus we
can use the classification hypothesis on the piece. Every square must
meet the new column, since otherwise its two alternating matchings extend
with the same exterior and have opposite signs. The two disjoint squares
alternative is impossible. Two explicit disjoint hexagons in the Heawood
graph provide one that misses the new column. The same argument works
without a cut by taking the marked column itself.
-/


open Finset SimpleGraph Equiv
open scoped Classical SimpleGraph

namespace CubicPiece

variable {K : Type} [Fintype K] [DecidableEq K]

noncomputable def line (D : K → K → Prop) (i : K) (B : Finset K) : ℕ :=
  ∑ j ∈ B, if D i j then 1 else 0

noncomputable def mass (D : K → K → Prop) (A B : Finset K) : ℕ := ∑ i ∈ A, line D i B

def regular (D : K → K → Prop) := ∀ i, line D i univ = 3

variable {D : K → K → Prop} {A B : Finset K}

omit [Fintype K] [DecidableEq K] in
lemma transposed (D : K → K → Prop) (A B : Finset K) :
    mass D A B = mass (flip D) B A := by
  unfold mass line
  exact sum_comm

omit [DecidableEq K] in
lemma line_le (reg : regular D) (i : K) (B : Finset K) : line D i B ≤ 3 := by
  rw [← reg i]
  exact sum_le_sum_of_subset (subset_univ B)

omit [DecidableEq K] in
lemma mass_le (reg : regular D) (A B : Finset K) : mass D A B ≤ 3*A.card := by
  calc
    _ ≤ ∑ _i ∈ A, (3:ℕ) := sum_le_sum fun i _ => line_le reg i B
    _ = _ := by simp [mul_comm]

lemma split_line (reg : regular D) (i : K) (B : Finset K) :
    line D i B + line D i Bᶜ = 3 := by
  unfold line
  rw [sum_add_sum_compl]
  exact reg i

lemma split_mass (reg : regular D) (A B : Finset K) :
    mass D A B + mass D A Bᶜ = 3*A.card := by
  unfold mass
  rw [← sum_add_distrib]
  simp [split_line reg,mul_comm]

lemma split_mass' (reg : regular (flip D)) (A B : Finset K) :
    mass D A B + mass D Aᶜ B = 3*B.card := by
  rw [transposed D A B, transposed D Aᶜ B]
  exact split_mass reg B A

omit [Fintype K] [DecidableEq K] in
lemma line_card (D : K → K → Prop) (i : K) (B : Finset K) :
    line D i B = (B.filter (D i)).card := by
  simp [line,sum_boole]

omit [Fintype K] [DecidableEq K] in
lemma line_pos {i j : K} (hj : j ∈ B) (h : D i j) : 1 ≤ line D i B := by
  rw [line_card]
  exact card_pos.mpr ⟨j, mem_filter.mpr ⟨hj,h⟩⟩


omit [Fintype K] [DecidableEq K] in
lemma mass_mono {X Y : Finset K} (h : X ⊆ Y) :
    mass D A X ≤ mass D A Y := by
  rw [transposed D A X,transposed D A Y]
  exact sum_le_sum_of_subset h

lemma matching (reg : regular D) (rev : regular (flip D))
    (bad : mass D Aᶜ B ≤ 2) :
    ∃ f : ↥B → K, Function.Injective f ∧ ∀ j, f j ∈ A ∧ D (f j) j := by
  let t : ↥B → Finset K := fun j => A.filter fun i => D i j
  have hall : ∀ X : Finset ↥B, X.card ≤ (X.biUnion t).card := by
    intro X
    let Y := X.image Subtype.val
    let N := X.biUnion t
    have sub : Y ⊆ B := by
      intro j hj
      obtain ⟨i, _,rfl⟩ := mem_image.mp hj
      exact i.property
    have eq : mass D A Y = mass D N Y := by
      symm
      apply sum_subset
      · exact biUnion_subset_iff_forall_subset.mpr (fun _ _ => filter_subset _ _)
      intro i hi hn
      apply sum_eq_zero
      intro j hj
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
      exact if_neg fun e => hn (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hi,e⟩⟩)
    have h := split_mass' rev A Y
    have ub := (mass_mono (A:=Aᶜ) (D:=D) sub).trans bad
    have sy : Y.card = X.card := card_image_of_injective _ Subtype.val_injective
    have := mass_le reg N Y
    change X.card ≤ N.card
    omega
  obtain ⟨f,hf,hs⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  exact ⟨f,hf,fun j => mem_filter.mp (hs j)⟩


def strong (D : K → K → Prop) :=
  ∀ A B : Finset K, A.Nonempty → A ≠ univ → A.card = B.card → 2 ≤ mass D A Bᶜ

def closed (D : K → K → Prop) (X Y : Finset K) :=
  ∀ i ∈ X, ∀ j, D i j → j ∈ Y

def slack (D : K → K → Prop) :=
  ∀ X Y : Finset K, X.Nonempty → Y ≠ univ → closed D X Y → X.card + 2 ≤ Y.card

def tight (D : K → K → Prop) (A B : Finset K) :=
  B.Nonempty ∧ A ≠ univ ∧ A.card = B.card + 1 ∧ closed (flip D) B A

lemma strong_flip (reg : regular D) (rev : regular (flip D)) (hs : strong D) :
    strong (flip D) := by
  intro A B ha na eq
  have u := split_mass reg B A
  have v := split_mass' rev B A
  have bn : B.Nonempty := card_pos.mp (eq ▸ card_pos.mpr ha)
  have nb : B ≠ univ := fun h => na (eq_univ_of_card _ (by rw [eq,h,card_univ]))
  have := hs B A bn nb eq.symm
  rw [← transposed D]
  omega

lemma closed_zero (c : closed D A B) : mass D A Bᶜ = 0 := by
  apply sum_eq_zero
  intro i hi
  apply sum_eq_zero
  intro j hj
  exact if_neg fun h => mem_compl.mp hj (c i hi j h)

lemma closed_lb (reg : regular D) (rev : regular (flip D)) (hs : strong D)
    (ha : A.Nonempty) (nb : B ≠ univ) (c : closed D A B) : A.card < B.card := by
  have z := closed_zero c
  have u := split_mass reg A B
  have v := split_mass' rev A B
  by_contra! le
  have eq : A.card = B.card := by omega
  have na : A ≠ univ := fun h => nb (eq_univ_of_card _ (by rw [← eq,h,card_univ]))
  have := hs A B ha na eq
  omega

lemma tight_compl (h : tight D A B) : tight (flip D) Bᶜ Aᶜ := by
  obtain ⟨hb,na,eq,c⟩ := h
  refine ⟨(compl_ne_univ_iff_nonempty _).mp (by simpa using na),(compl_ne_univ_iff_nonempty _).mpr hb,?_,?_⟩
  · rw [card_compl,card_compl]
    have := card_le_univ A
    omega
  · intro i hi j d
    exact mem_compl.mpr fun hj => mem_compl.mp hi (c j hj i d)

lemma get_tight (reg : regular D) (rev : regular (flip D)) (hs : strong D)
    (ns : ¬ slack (flip D)) : ∃ A B, tight D A B := by
  unfold slack at ns
  push Not at ns
  obtain ⟨B,A,hb,na,c,lt⟩ := ns
  have := closed_lb rev reg (strong_flip reg rev hs) hb na c
  exact ⟨A,B,hb,na,by omega,c⟩

def endBlock (D : K → K → Prop) (A B : Finset K) :=
  tight D A B ∧
  (∀ X Y, tight D X Y → X ⊆ A → Y ⊆ B → B.card ≤ Y.card) ∧
  (∀ X Y, tight (flip D) Y X → X ⊆ A → Y ⊆ B → B.card ≤ X.card)

def clean (D : K → K → Prop) (a b : K) (n : ℕ) :=
  ∃ A B, tight D A B ∧ (a ∉ A ∨ b ∉ B) ∧ B.card = n

def found (D : K → K → Prop) (a b : K) :=
  ∃ A B, endBlock D A B ∧ (a ∉ A ∨ b ∉ B)

omit [DecidableEq K] in
lemma found_min {a b : K} {n : ℕ} (h : clean D a b n)
    (m : ∀ k, clean D a b k ∨ clean (flip D) b a k → n ≤ k) : found D a b := by
  obtain ⟨A,B,t,no,rfl⟩ := h
  refine ⟨A,B,⟨t,?_,?_⟩,no⟩
  · intro X Y s sub1 sub2
    exact m _ (.inl ⟨X,Y,s,no.imp (mt (@sub1 a)) (mt (@sub2 b)),rfl⟩)
  · intro X Y s sub1 sub2
    exact m _ (.inr ⟨Y,X,s,no.symm.imp (mt (@sub2 b)) (mt (@sub1 a)),rfl⟩)

lemma either_end (reg : regular D) (rev : regular (flip D)) (hs : strong D)
    (a b : K) : (slack D ∧ slack (flip D)) ∨ found D a b ∨ found (flip D) b a := by
  by_cases h : slack D ∧ slack (flip D)
  · exact .inl h
  right
  obtain ⟨A,B,t⟩ : ∃ A B, tight D A B := by
    by_cases ns : slack (flip D)
    · obtain ⟨A,B,s⟩ := get_tight rev reg (strong_flip reg rev hs) (fun h' => h ⟨h',ns⟩)
      exact ⟨_,_,tight_compl s⟩
    exact get_tight reg rev hs ns
  have e : ∃ n, clean D a b n ∨ clean (flip D) b a n := by
    by_cases u : a ∈ A
    · exact ⟨_,.inr ⟨_,_,tight_compl t,.inr (by simpa using u),rfl⟩⟩
    exact ⟨_,.inl ⟨A,B,t,.inl u,rfl⟩⟩
  rcases Nat.find_spec e with h|h
  · exact .inl (found_min h (fun _ => Nat.find_min' e))
  · exact .inr (found_min h (fun _ h => Nat.find_min' e h.symm))

lemma zero_closed (h : mass D A Bᶜ = 0) : closed D A B := by
  intro i hi j d
  by_contra n
  have z : line D i Bᶜ ≤ mass D A Bᶜ :=
    single_le_sum (f:=fun i => line D i Bᶜ) (fun _ _ => Nat.zero_le _) hi
  have := line_pos (mem_compl.mpr n) d
  omega

variable {I : Type} [Fintype I] [DecidableEq I] {R : I → I → Prop}

lemma inherit_slack (reg : regular D) (rev : regular (flip D)) (hs : strong D)
    (en : endBlock D A B) (r : regular R) (s : regular (flip R))
    (t : I) (f g : I → K) (fi : Function.Injective f) (gi : Function.Injective g)
    (fa : ∀ i, f i ∈ A) (gb : ∀ j, j ≠ t → g j ∈ B)
    (sz : Fintype.card I = A.card)
    (ok : ∀ i j, j ≠ t → (R i j ↔ D (f i) (g j))) :
    strong R ∧ slack R ∧ slack (flip R) := by
  have same (X Y : Finset I) (nt : t ∉ Y) :
      mass D (X.image f) (Y.image g) = mass R X Y := by
    unfold mass
    rw [sum_image fi.injOn]
    apply sum_congr rfl
    intro i _
    unfold line
    rw [sum_image gi.injOn]
    apply sum_congr rfl
    intro j hj
    exact if_congr (ok i j (fun e => nt (e ▸ hj))).symm rfl rfl
  have sub1 (X : Finset I) : X.image f ⊆ A := image_subset_iff.mpr fun i _ => fa i
  have sub2 (Y : Finset I) (nt : t ∉ Y) : Y.image g ⊆ B :=
    image_subset_iff.mpr fun j hj => gb j (fun e => nt (e ▸ hj))
  have proper (X : Finset I) : X.image f ≠ univ := fun h =>
    en.1.2.1 (univ_subset_iff.mp (h ▸ sub1 X))
  have proper' (Y : Finset I) (nt : t ∉ Y) : Y.image g ≠ univ := by
    intro h
    have x := card_le_univ A
    have y := card_le_card (sub2 Y nt)
    rw [h,card_univ] at y
    have := en.1.2.2.1
    omega
  have bound (X Y : Finset I) (hx : X.Nonempty) (nt : t ∉ Y) (eq : X.card = Y.card) :
      2 ≤ mass R X Yᶜ := by
    have bd := hs (X.image f) (Y.image g) (hx.image f) (proper X) (by
      show (X.image f).card = (Y.image g).card
      rw [card_image_of_injective _ fi,card_image_of_injective _ gi,eq])
    have u := split_mass reg (X.image f) (Y.image g)
    rw [same X Y nt,card_image_of_injective _ fi] at u
    have v := split_mass r X Y
    omega
  have sr : strong R := by
    intro X Y hx nx eq
    by_cases ht : t ∈ Y
    · have nx' : Xᶜ.Nonempty := (compl_ne_univ_iff_nonempty _).mp (by simpa using nx)
      have bd := bound Xᶜ Yᶜ nx' (by simpa using ht) (by rw [card_compl,card_compl,eq])
      rw [compl_compl] at bd
      have u := split_mass r X Y
      have v := split_mass' s X Y
      omega
    exact bound X Y hx ht eq
  have no (X Y : Finset I) (h : tight R X Y) : False := by
    obtain ⟨hy,nx,eq,c⟩ := h
    have sx : (X.image f).card = X.card := card_image_of_injective _ fi
    have sy : (Y.image g).card = Y.card := card_image_of_injective _ gi
    have card := en.1.2.2.1
    have small : X.card < Fintype.card I :=
      lt_of_le_of_ne (card_le_univ X) (mt (eq_univ_of_card X) nx)
    by_cases ht : t ∈ Y
    · have nt : t ∉ Yᶜ := by simpa using ht
      have u := split_mass reg (Xᶜ.image f) (Yᶜ.image g)
      rw [same _ _ nt,card_image_of_injective _ fi] at u
      have v := split_mass r Xᶜ Yᶜ
      have z := closed_zero (tight_compl (show tight R X Y from ⟨hy,nx,eq,c⟩)).2.2.2
      change mass R Xᶜ (Yᶜ)ᶜ = 0 at z
      have cl : closed D (Xᶜ.image f) (Yᶜ.image g) := zero_closed (by omega)
      have m := en.2.2 _ _ ⟨Finset.Nonempty.image ((compl_ne_univ_iff_nonempty _).mp
        (by simpa using nx)) f,proper' _ nt,by
          rw [card_image_of_injective _ gi,card_image_of_injective _ fi,card_compl,card_compl]
          omega,cl⟩ (sub1 Xᶜ) (sub2 Yᶜ nt)
      rw [card_image_of_injective _ fi,card_compl] at m
      have := card_pos.mpr hy
      omega
    · have u := split_mass' rev (X.image f) (Y.image g)
      rw [same _ _ ht,sy] at u
      have v := split_mass' s X Y
      have z := closed_zero c
      rw [← transposed R] at z
      have cl : closed (flip D) (Y.image g) (X.image f) :=
        zero_closed (by rw [← transposed D]; omega)
      have m := en.2.1 _ _ ⟨hy.image g,proper X,by omega,cl⟩ (sub1 X) (sub2 Y ht)
      omega
  refine ⟨sr,?_,?_⟩
  · by_contra h
    obtain ⟨X,Y,t'⟩ := get_tight s r (strong_flip r s sr) h
    exact no _ _ (tight_compl t')
  · by_contra h
    obtain ⟨X,Y,t'⟩ := get_tight r s sr h
    exact no _ _ t'

def cap (D : K → K → Prop) {B : Finset K} {v : K} (e : ↥(insert v B) ≃ ↥A)
    (i j : ↥(insert v B)) :=
  if j.val = v then line D (e i) Bᶜ = 1 else D (e i) j

lemma boundary (reg : regular D) (rev : regular (flip D))
    (h : tight D A B) : mass D A Bᶜ = 3 := by
  have z := closed_zero h.2.2.2
  rw [← transposed D] at z
  have u := split_mass reg A B
  have v := split_mass' rev A B
  have := h.2.2.1
  omega

lemma single_exit (reg : regular D) (rev : regular (flip D)) (hs : strong D)
    (h : tight D A B) (i : ↥A) : line D i Bᶜ ≤ 1 := by
  have t := boundary reg rev h
  have eq : (A.erase i.val).card = B.card := by
    have := card_erase_add_one i.property
    rw [h.2.2.1] at this
    omega
  have ne : (A.erase i.val).Nonempty := card_pos.mp (eq.symm ▸ card_pos.mpr h.1)
  have na : A.erase i.val ≠ univ := fun e => notMem_erase _ _ (e.symm ▸ mem_univ _)
  have bd := hs _ _ ne na eq
  have a : mass D (A.erase i.val) Bᶜ + line D i Bᶜ = mass D A Bᶜ :=
    sum_erase_add A (fun i => line D i Bᶜ) i.property
  omega

lemma cap_regular (reg : regular D) (rev : regular (flip D)) (hs : strong D)
    (h : tight D A B) {v : K} (nv : v ∉ B) (e : ↥(insert v B) ≃ ↥A) :
    regular (cap D e) ∧ regular (flip (cap D e)) := by
  have port (i : ↥A) : (if line D i Bᶜ = 1 then (1:ℕ) else 0) = line D i Bᶜ := by
    have := single_exit reg rev hs h i
    split <;> omega
  constructor
  · intro i
    let w (j : K) : ℕ := if (if j = v then line D (e i) Bᶜ = 1 else D (e i) j) then 1 else 0
    have eq : line (cap D e) i univ = ∑ j ∈ insert v B, w j := by
      rw [sum_subtype (insert v B) (p:=fun j => j ∈ insert v B) (fun _ => Iff.rfl)]
      exact sum_congr rfl (fun _ _ => if_congr Iff.rfl rfl rfl)
    rw [eq,sum_insert nv]
    have t : w v = line D (e i) Bᶜ := by simpa [w] using port (e i)
    have q : ∑ j ∈ B, w j = line D (e i) B := by
      apply sum_congr rfl
      intro j hj
      have ne : j ≠ v := fun e => nv (e ▸ hj)
      simp [w,ne]
    rw [t,q,add_comm,split_line reg]
  · intro j
    by_cases jt : j.val = v
    · calc
        _ = ∑ i : ↥(insert v B), line D (e i) Bᶜ := by
          apply sum_congr rfl
          intro i _
          simpa [flip,cap,jt] using port (e i)
        _ = mass D A Bᶜ := by
          rw [mass,sum_subtype A (p:=fun i => i ∈ A) (fun _ => Iff.rfl)]
          exact Fintype.sum_equiv e _ _ (fun _ => rfl)
        _ = 3 := boundary reg rev h
    · have jb : j.val ∈ B := (mem_insert.mp j.property).resolve_left jt
      have z : line (flip D) j Aᶜ = 0 := by
        apply sum_eq_zero
        intro i hi
        exact if_neg fun d => mem_compl.mp hi (h.2.2.2 j jb i d)
      have eq : line (flip (cap D e)) j univ = line (flip D) j A := by
        unfold line
        rw [sum_subtype A (p:=fun i => i ∈ A) (fun _ => Iff.rfl)]
        exact Fintype.sum_equiv e _ _ (fun i => if_congr (by simp [flip,cap,jt]) rfl rfl)
      have := split_line rev j A
      omega

def localSign (R : I → I → Prop) (t : I) :=
  ∃ w : I → ℤˣ, ∀ p : Perm I, (∀ j, R (p j) j) → Perm.sign p = w (p t)

def stable (D : K → K → Prop) (a b : K) :=
  ∃ sign common : ℤˣ, ∀ p : Perm K, (∀ j, D (p j) j) →
      Perm.sign p * (if p b = a then sign else 1) = common

lemma stable_local {a b : K} (h : stable D a b) : localSign D b := by
  obtain ⟨s,c,h⟩ := h
  exact ⟨fun i => c * (if i=a then s else 1)⁻¹,fun p hp => by
    simp only [← h p hp,mul_inv_cancel_right]⟩

lemma stable_flip {a b : K} (h : stable D a b) : stable (flip D) b a := by
  obtain ⟨s,c,h⟩ := h
  refine ⟨s,c,fun p hp => ?_⟩
  have ok (j : K) : D (p⁻¹ j) j := by
    have := hp (p⁻¹ j)
    simpa [flip] using this
  have e := h p⁻¹ ok
  simp only [Perm.sign_inv,show (p⁻¹ b = a) = (p a = b) by
    exact propext ⟨fun h => by rw [← h]; simp,fun h => by rw [← h]; simp⟩] at e
  exact e

lemma local_weight {t : I} (h : localSign R t) :
    ∃ (w : I → I → ℤˣ) (e : ℤˣ), ∀ p : Perm I, (∀ j, R (p j) j) →
      Perm.sign p * ∏ j, w (p j) j = e := by
  obtain ⟨w,hw⟩ := h
  refine ⟨fun i j => if j = t then (w i)⁻¹ else 1,1,fun p hp => ?_⟩
  simp [hw p hp]

lemma factor_sign (reg : regular D) (rev : regular (flip D)) {a b : K}
    (sg : stable D a b) {Z : Finset K} (bad : mass D A Zᶜ ≤ 2)
    (u : I ≃ ↥Z) (e : I ≃ ↥A) (t k : I)
    (ok : ∀ p : Perm I, (∀ j, R (p j) j) → p t = k → ∀ j, D (e (p j)) (u j))
    (no : ∀ j, (u j).val = b → j = t ∨ a ∉ A) :
    ∃ σ : ℤˣ, ∀ p : Perm I, (∀ j, R (p j) j) → p t = k → Perm.sign p = σ := by
  obtain ⟨g,gi,gs⟩ := matching (A:=Aᶜ) (B:=Zᶜ) reg rev (by simpa)
  let f : ↥Z → K := fun j => (e (u.symm j)).val
  have fi : Function.Injective f := Subtype.val_injective.comp (e.injective.comp u.symm.injective)
  have inside : ∀ j, f j ∈ A := fun j => (e (u.symm j)).property
  let q : K → K := fun j => if h : j ∈ Z then f ⟨j,h⟩ else g ⟨j,mem_compl.mpr h⟩
  have qi : Function.Injective q := by
    intro x y eq
    unfold q at eq
    split_ifs at eq with hx hy hy
    · exact congrArg Subtype.val (fi eq)
    · exact False.elim ((mem_compl.mp (gs ⟨y,mem_compl.mpr hy⟩).1) (eq ▸ inside ⟨x,hx⟩))
    · exact False.elim ((mem_compl.mp (gs ⟨x,mem_compl.mpr hx⟩).1) (eq.symm ▸ inside ⟨y,hy⟩))
    · exact congrArg Subtype.val (gi eq)
  let Q : Perm K := Equiv.ofBijective q (Finite.injective_iff_bijective.mp qi)
  let hit := if b ∈ Z then (u t).val = b ∧ (e k).val = a else Q b = a
  obtain ⟨s,c,h⟩ := sg
  refine ⟨(Perm.sign Q)⁻¹ * (c * (if hit then s else 1)⁻¹),?_⟩
  intro p hp pt
  let P : Perm K := p.extendDomain u
  have insideQ (j : I) : (Q*P) (u j) = (e (p j)).val := by
    change q (P (u j)) = _
    have pp : P (u j) = (u (p j)).val := by
      exact Perm.extendDomain_apply_image p u j
    rw [pp]
    unfold q
    rw [dif_pos (u (p j)).property]
    simp [f]
  have outsideQ (j : K) (hj : j ∉ Z) : (Q*P) j = Q j := by
    change Q (P j) = _
    rw [show P j = j from Perm.extendDomain_apply_not_subtype p u hj]
  have adj : ∀ j, D ((Q*P) j) j := by
    intro j
    by_cases hj : j ∈ Z
    · suffices ∀ x : ↥Z, D ((Q*P) x) x from this ⟨j,hj⟩
      intro x
      obtain ⟨i,rfl⟩ := u.surjective x
      rw [insideQ]
      exact ok p hp pt i
    · rw [outsideQ j hj]
      change D (q j) j
      unfold q
      rw [dif_neg hj]
      exact (gs ⟨j,mem_compl.mpr hj⟩).2
  have mark : (Q*P) b = a ↔ hit := by
    unfold hit
    split_ifs with hb
    · constructor
      · intro hb'
        obtain ⟨i,hi⟩ := u.surjective ⟨b,hb⟩
        have eq : (u i).val = b := congrArg Subtype.val hi
        rw [← eq,insideQ] at hb'
        rcases no i eq with rfl|na
        · exact ⟨eq,pt ▸ hb'⟩
        exact False.elim (na (hb' ▸ (e (p i)).property))
      · rintro ⟨eq,ea⟩
        rw [← eq,insideQ,pt,ea]
    · rw [outsideQ b hb]
  have key := h (Q*P) adj
  rw [map_mul, show Perm.sign P = Perm.sign p from Perm.sign_extendDomain p u,
      if_congr mark rfl rfl] at key
  rw [← key,mul_inv_cancel_right,inv_mul_cancel_left]

omit [Fintype K] in
lemma move_tip {v y : K} (nv : v ∉ B) (ny : y ∉ B) :
    ∃ u : ↥(insert v B) ≃ ↥(insert y B),
      ∀ j, (u j).val = if j.val = v then y else j.val := by
  let f (j : ↥(insert v B)) : ↥(insert y B) :=
    ⟨if j.val = v then y else j.val,by
      split_ifs with h
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem ((mem_insert.mp j.property).resolve_left h)⟩
  have inj : Function.Injective f := by
    intro i j eq
    have k := congrArg Subtype.val eq
    change (if i.val = v then y else i.val) = (if j.val = v then y else j.val) at k
    apply Subtype.ext
    split_ifs at k with hi hj hj
    · exact hi.trans hj.symm
    · exact False.elim (ny (k.symm ▸ (mem_insert.mp j.property).resolve_left hj))
    · exact False.elim (ny (k ▸ (mem_insert.mp i.property).resolve_left hi))
    · exact k
  have bi := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by
    rw [Fintype.card_coe,Fintype.card_coe,card_insert_of_notMem nv,card_insert_of_notMem ny]⟩
  exact ⟨Equiv.ofBijective f bi,fun _ => rfl⟩

lemma cap_sign (reg : regular D) (rev : regular (flip D)) {a b : K} (sg : stable D a b)
    (h : tight D A B) (no : a ∉ A ∨ b ∉ B) {v : K} (nv : v ∉ B)
    (e : ↥(insert v B) ≃ ↥A) :
    localSign (cap D e) ⟨v,mem_insert_self _ _⟩ := by
  let t : ↥(insert v B) := ⟨v,mem_insert_self _ _⟩
  have per (k : ↥(insert v B)) : ∃ σ : ℤˣ, ∀ p : Perm ↥(insert v B),
      (∀ j, cap D e (p j) j) → p t = k → Perm.sign p = σ := by
    by_cases d : cap D e k t
    · have one : line D (e k) Bᶜ = 1 := by simpa [cap,t] using d
      rw [line_card] at one
      obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (Bᶜ.filter (D (e k))).card by omega)
      obtain ⟨hy,edge⟩ := mem_filter.mp hy
      have ny := mem_compl.mp hy
      obtain ⟨u,hu⟩ := move_tip nv ny
      have bd : mass D A (insert y B)ᶜ ≤ 2 := by
        have z := boundary reg rev h
        rw [compl_insert,transposed D]
        rw [transposed D] at z
        have one' := line_pos (D:=flip D) (e k).property (show flip D y (e k) from edge)
        have eq : mass (flip D) (Bᶜ.erase y) A + line (flip D) y A = mass (flip D) Bᶜ A :=
          sum_erase_add Bᶜ (fun j => line (flip D) j A) hy
        omega
      refine factor_sign reg rev sg bd u e t k ?_ ?_
      · intro p hp pt j
        rw [hu]
        by_cases jt : j.val = v
        · have je : j = t := Subtype.ext jt
          rw [if_pos jt,je,pt]
          exact edge
        · rw [if_neg jt]
          simpa [cap,jt] using hp j
      · intro j jb
        by_cases jt : j.val = v
        · exact .inl (Subtype.ext jt)
        rw [hu,if_neg jt] at jb
        exact .inr (no.resolve_right (fun nb => nb (jb ▸ (mem_insert.mp j.property).resolve_left jt)))
    · exact ⟨1,fun p hp pt => False.elim (d (pt ▸ hp t))⟩
  choose w hw using per
  exact ⟨w,fun p hp => hw _ p hp rfl⟩

lemma no_square (reg : regular D) (rev : regular (flip D)) {t : K}
    (sg : localSign D t) {i k j l : K} (ik : i ≠ k) (jl : j ≠ l)
    (jt : j ≠ t) (lt : l ≠ t) (ij : D i j) (il : D i l) (kj : D k j) (kl : D k l) :
    False := by
  let X : Finset K := {i,k}
  let Y : Finset K := {j,l}
  have bad : mass D X Yᶜ ≤ 2 := by
    have u := split_mass reg X Y
    have x : X.card = 2 := by simp [X,ik]
    have y : mass D X Y = 4 := by
      simp only [mass,line,X,Y,sum_insert (show i ∉ ({k} : Finset K) by simpa using ik),
        sum_insert (show j ∉ ({l} : Finset K) by simpa using jl),sum_singleton,
        if_pos ij,if_pos il,if_pos kj,if_pos kl]
      norm_num
    omega
  obtain ⟨g,gi,gs⟩ := matching (A:=Xᶜ) (B:=Yᶜ) reg rev (by simpa)
  let q (x : K) := if h : x ∈ Y then (if x=j then i else k) else g ⟨x,mem_compl.mpr h⟩
  have qj : q j = i := by simp [q,Y]
  have ql : q l = k := by simp [q,Y,jl.symm]
  have out (x) (h : x ∉ Y) : q x ∉ X := by
    unfold q
    rw [dif_neg h]
    exact mem_compl.mp (gs _).1
  have inside (x) (h : x ∈ Y) : q x ∈ X := by
    unfold q
    rw [dif_pos h]
    split <;> simp [X]
  have qi : Function.Injective q := by
    intro x y e
    by_cases hx : x ∈ Y
    · by_cases hy : y ∈ Y
      · simp only [Y,mem_insert,mem_singleton] at hx hy
        rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
        · rfl
        · exact False.elim (ik (qj.symm.trans (e.trans ql)))
        · exact False.elim (ik (qj.symm.trans (e.symm.trans ql)))
        · rfl
      exact False.elim (out y hy (e ▸ inside x hx))
    by_cases hy : y ∈ Y
    · exact False.elim (out x hx (e.symm ▸ inside y hy))
    unfold q at e
    rw [dif_neg hx,dif_neg hy] at e
    exact congrArg Subtype.val (gi e)
  let Q : Perm K := Equiv.ofBijective q (Finite.injective_iff_bijective.mp qi)
  have adm : ∀ x, D (Q x) x := by
    intro x
    change D (q x) x
    by_cases hx : x ∈ Y
    · simp only [Y,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl
      · rwa [qj]
      · rwa [ql]
    unfold q
    rw [dif_neg hx]
    exact (gs _).2
  have alt : ∀ x, D ((Q * swap j l) x) x := by
    intro x
    rw [Perm.mul_apply]
    by_cases a : x = j
    · rw [a,swap_apply_left,show Q l = k from ql]
      exact kj
    by_cases b : x = l
    · rw [b,swap_apply_right,show Q j = i from qj]
      exact il
    rw [swap_apply_of_ne_of_ne a b]
    exact adm x
  obtain ⟨w,hw⟩ := sg
  have eq := hw _ alt
  rw [map_mul,Perm.sign_swap jl,Perm.mul_apply,swap_apply_of_ne_of_ne jt.symm lt.symm,
    ← hw Q adm] at eq
  have z : (-1 : ℤˣ) = 1 := mul_left_cancel (eq.trans (mul_one _).symm)
  exact (by decide : (-1 : ℤˣ) ≠ 1) z

def small (D : K → K → Prop) (A B : Finset K) :=
  A.Nonempty ∧ A.card = B.card ∧ mass D A Bᶜ ≤ 1


def robust (R : K → K → Prop) (a : K) :=
  ∀ X Y : Finset K, a ∉ X → small R X Y → False

def graph (R : K → K → Prop) : SimpleGraph (K ⊕ K) where
  Adj
    | .inl i, .inr j => R i j
    | .inr j, .inl i => R i j
    | _, _ => False
  symm := by constructor; rintro (i|j) (k|l) h <;> exact h
  loopless := by constructor; rintro (i|j) h <;> exact h

omit [Fintype K] [DecidableEq K] in
lemma mass_card (D : K → K → Prop) (A B : Finset K) :
    mass D A B = ((A ×ˢ B).filter (fun z => D z.1 z.2)).card := by
  rw [← Nat.cast_id (((A ×ˢ B).filter (fun z => D z.1 z.2)).card), ← sum_boole, sum_product]
  rfl

lemma connected_piece (reg : regular D) (rev : regular (flip D))
    (a : K) (h : robust D a) : (graph D).IsEdgeConnected 3 := by
  intro x y S hs
  let G := (graph D).deleteEdges S
  let root : K ⊕ K := .inl a
  let X := univ.filter fun i => ¬ G.Reachable root (.inl i)
  let Y := univ.filter fun j => ¬ G.Reachable root (.inr j)
  have xi (i : K) : i ∈ X ↔ ¬ G.Reachable root (.inl i) := by simp [X]
  have yj (j : K) : j ∈ Y ↔ ¬ G.Reachable root (.inr j) := by simp [Y]
  let out := (X ×ˢ Yᶜ).filter fun z => D z.1 z.2
  let inn := (Xᶜ ×ˢ Y).filter fun z => D z.1 z.2
  let f := fun z : K × K => s(Sum.inl z.1, Sum.inr z.2)
  have inj : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨k,l⟩ e
    simpa [f,Sym2.eq_iff] using e
  have sub : ↑((out ∪ inn).image f) ⊆ S := by
    intro d hd
    obtain ⟨⟨i,j⟩,ha,rfl⟩ := mem_image.mp hd
    by_contra no
    have step (d : D i j) : G.Reachable root (.inl i) ↔ G.Reachable root (.inr j) := by
      have adj : G.Adj (.inl i) (.inr j) := deleteEdges_adj.mpr ⟨d,no⟩
      exact ⟨fun r => r.trans adj.reachable,fun r => r.trans adj.symm.reachable⟩
    simp only [out,inn,mem_union,mem_filter,mem_product,mem_compl,xi,yj,not_not] at ha
    rcases ha with ⟨⟨ni,hj⟩,d⟩|⟨⟨hi,nj⟩,d⟩
    · exact ni ((step d).mpr hj)
    · exact nj ((step d).mp hi)
  have dis : Disjoint out inn := by
    rw [Finset.disjoint_left]
    intro d hd he
    exact mem_compl.mp (mem_product.mp (mem_filter.mp he).1).1
      (mem_product.mp (mem_filter.mp hd).1).1
  have cut : mass D X Yᶜ + mass D Xᶜ Y < 3 := by
    rw [mass_card,mass_card,← card_union_of_disjoint dis,← card_image_of_injective _ inj]
    exact ENat.natCast_lt_natCast.mp (by
      rw [← Set.encard_coe_eq_coe_finsetCard]
      exact (Set.encard_le_encard sub).trans_lt hs)
  have c1 := split_mass reg X Y
  have c2 := split_mass' rev X Y
  have no : a ∉ X := fun ha => (xi a).mp ha .rfl
  have zx : X.card = 0 := by
    by_contra! hn
    exact h X Y no ⟨card_pos.mp (by omega),by omega,by omega⟩
  have zy : Y.card = 0 := by omega
  have all (v : K ⊕ K) : G.Reachable root v := by
    cases v with
    | inl i =>
      by_contra hi
      have := card_pos.mpr (show X.Nonempty from ⟨i,(xi i).mpr hi⟩)
      omega
    | inr j =>
      by_contra hj
      have := card_pos.mpr (show Y.Nonempty from ⟨j,(yj j).mpr hj⟩)
      omega
  exact (all x).symm.trans (all y)

variable {V : Type} [Fintype V]

omit [Fintype V] [DecidableEq K] in
lemma line_mem (D : K → K → Prop) (i j : K) : j ∈ univ.filter (D i) ↔ D i j := by
  simp

omit [DecidableEq K] in
lemma input_regular (G : SimpleGraph V) [DecidableRel G.Adj] (r c : K ↪ V)
    (parts : G.IsBipartiteWith (Set.range r) (Set.range c))
    (cubic : ∀ v, G.degree v = 3) : regular (fun i j => G.Adj (r i) (c j)) := by
  intro i
  rw [line_card,← cubic (r i),← G.card_neighborFinset_eq_degree]
  refine card_bij (fun j _ => c j) ?_ (fun _ _ _ _ h => c.injective h) ?_
  · intro j hj
    exact (G.mem_neighborFinset _ _).mpr ((line_mem (fun i j => G.Adj (r i) (c j)) i j).mp hj)
  · intro v hv
    obtain ⟨j,rfl⟩ := parts.mem_of_mem_adj (v:=r i) ⟨i,rfl⟩ ((G.mem_neighborFinset _ _).mp hv)
    exact ⟨j,(line_mem (fun i j => G.Adj (r i) (c j)) i j).mpr ((G.mem_neighborFinset _ _).mp hv),rfl⟩

omit [Fintype K] [DecidableEq K] in
lemma graph_parts (D : K → K → Prop) :
    (graph D).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) := by
  constructor
  · rw [Set.disjoint_left]
    rintro _ ⟨i,rfl⟩ ⟨j,h⟩
    cases h
  · rintro (i|j) (k|l) h
    · exact False.elim h
    · exact Or.inl ⟨⟨i,rfl⟩,⟨l,rfl⟩⟩
    · exact Or.inr ⟨⟨j,rfl⟩,⟨k,rfl⟩⟩
    · exact False.elim h

omit [DecidableEq K] in
lemma graph_cubic (reg : regular D) (rev : regular (flip D))
    [DecidableRel (graph D).Adj] : ∀ v, (graph D).degree v = 3 := by
  rintro (i|j)
  · rw [← (graph D).card_neighborFinset_eq_degree,← reg i,line_card]
    symm
    refine card_bij (fun k _ => Sum.inr k) ?_ (fun _ _ _ _ => Sum.inr.inj) ?_
    · intro k hk
      exact ((graph D).mem_neighborFinset _ _).mpr (mem_filter.mp hk).2
    · rintro (k|l) h
      · exact False.elim (((graph D).mem_neighborFinset _ _).mp h)
      · exact ⟨l,mem_filter.mpr ⟨mem_univ _,((graph D).mem_neighborFinset _ _).mp h⟩,rfl⟩
  · rw [← (graph D).card_neighborFinset_eq_degree,← rev j,line_card]
    symm
    refine card_bij (fun k _ => Sum.inl k) ?_ (fun _ _ _ _ => Sum.inl.inj) ?_
    · intro k hk
      exact ((graph D).mem_neighborFinset _ _).mpr (mem_filter.mp hk).2
    · rintro (k|l) h
      · exact ⟨k,mem_filter.mpr ⟨mem_univ _,((graph D).mem_neighborFinset _ _).mp h⟩,rfl⟩
      · exact False.elim (((graph D).mem_neighborFinset _ _).mp h)


omit [Fintype V] in
lemma same_side {G : SimpleGraph V} (P : V → Prop)
    (step : ∀ u v, G.Adj u v → (P u ↔ P v)) {x y : V} (w : G.Walk x y) : P x ↔ P y := by
  induction w with
  | nil => exact Iff.rfl
  | cons h _ ih => exact (step _ _ h).trans ih

omit [Fintype V] in
lemma input_strong (G : SimpleGraph V) (r c : K ↪ V)
    (parts : G.IsBipartiteWith (Set.range r) (Set.range c))
    (conn : G.IsEdgeConnected 3) (reg : regular (fun i j => G.Adj (r i) (c j)))
    (rev : regular (fun j i => G.Adj (r i) (c j))) :
    strong (fun i j => G.Adj (r i) (c j)) := by
  let D := fun i j => G.Adj (r i) (c j)
  intro X Y ne nx eq
  change 2 ≤ mass D X Yᶜ
  by_contra! lo
  have u := split_mass (D:=D) reg X Y
  have v := split_mass' (D:=D) rev X Y
  let out := (X ×ˢ Yᶜ).filter fun z => D z.1 z.2
  let inn := (Xᶜ ×ˢ Y).filter fun z => D z.1 z.2
  let f := fun z : K × K => s(r z.1,c z.2)
  let S := (out ∪ inn).image f
  have bd : S.card < 3 := by
    have x : mass D X Yᶜ = out.card := mass_card _ _ _
    have y : mass D Xᶜ Y = inn.card := mass_card _ _ _
    exact card_image_le.trans_lt ((card_union_le out inn).trans_lt (by omega))
  have enc : (↑S : Set (Sym2 V)).encard < 3 := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast bd
  let P (z : V) := (∃ i ∈ X, r i = z) ∨ (∃ j ∈ Y, c j = z)
  have dis (i j) : r i ≠ c j := fun h =>
    Set.disjoint_left.mp parts.disjoint ⟨i,rfl⟩ ⟨j,h.symm⟩
  have row (i) : P (r i) ↔ i ∈ X := by
    constructor
    · rintro (⟨k,h,e⟩|⟨j,_,e⟩)
      · exact r.injective e ▸ h
      · exact False.elim (dis i j e.symm)
    · exact fun h => .inl ⟨i,h,rfl⟩
  have col (j) : P (c j) ↔ j ∈ Y := by
    constructor
    · rintro (⟨i,_,e⟩|⟨l,h,e⟩)
      · exact False.elim (dis i j e)
      · exact c.injective e ▸ h
    · exact fun h => .inr ⟨j,h,rfl⟩
  have step (i j) (h : (G.deleteEdges ↑S).Adj (r i) (c j)) : P (r i) ↔ P (c j) := by
    rw [row,col]
    obtain ⟨d,no⟩ := deleteEdges_adj.mp h
    constructor
    · intro hi
      by_contra hj
      exact no (mem_image.mpr ⟨(i,j),mem_union.mpr (.inl
        (mem_filter.mpr ⟨mem_product.mpr ⟨hi,mem_compl.mpr hj⟩,d⟩)),rfl⟩)
    · intro hj
      by_contra hi
      exact no (mem_image.mpr ⟨(i,j),mem_union.mpr (.inr
        (mem_filter.mpr ⟨mem_product.mpr ⟨mem_compl.mpr hi,hj⟩,d⟩)),rfl⟩)
  have all (x y) (h : (G.deleteEdges ↑S).Adj x y) : P x ↔ P y := by
    rcases parts.mem_of_adj (deleteEdges_adj.mp h).1 with
      ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩|⟨⟨j,rfl⟩,⟨i,rfl⟩⟩
    · exact step i j h
    · exact (step i j h.symm).symm
  obtain ⟨i,hi⟩ := ne
  apply nx
  apply eq_univ_iff_forall.mpr
  intro j
  obtain ⟨w⟩ := conn (r i) (r j) enc
  exact (row j).mp ((same_side P all w).mp ((row i).mpr hi))

lemma square_contains (reg : regular D) (rev : regular (flip D)) {t : K}
    (sg : localSign D t) (f : Copy (cycleGraph 4) (graph D)) :
    Sum.inr t ∈ Set.range f := by
  by_contra hn
  have avoid (i) : f i ≠ Sum.inr t := fun h => hn ⟨i,h⟩
  have key (w x y z : K ⊕ K)
      (wx : (graph D).Adj w x) (yz : (graph D).Adj y z)
      (wz : (graph D).Adj w z) (yx : (graph D).Adj y x)
      (wy : w ≠ y) (xz : x ≠ z) (nw : w ≠ .inr t) (nx : x ≠ .inr t)
      (ny : y ≠ .inr t) (nz : z ≠ .inr t) : False := by
    cases w <;> cases x <;> cases y <;> cases z <;>
      first | exact False.elim wx | exact False.elim yz | exact False.elim wz | skip
    · exact no_square reg rev sg (mt (congrArg Sum.inl) wy) (mt (congrArg Sum.inr) xz)
        (mt (congrArg Sum.inr) nx) (mt (congrArg Sum.inr) nz) wx wz yx yz
    · exact no_square reg rev sg (mt (congrArg Sum.inl) xz) (mt (congrArg Sum.inr) wy)
        (mt (congrArg Sum.inr) nw) (mt (congrArg Sum.inr) ny) wx yx wz yz
  exact key (f 0) (f 1) (f 2) (f 3) (f.toHom.map_adj (by decide))
    (f.toHom.map_adj (by decide)) (f.toHom.map_adj (by decide)) (f.toHom.map_adj (by decide))
    (fun h => (by decide : (0:Fin 4) ≠ 2) (f.injective h)) (fun h => (by decide : (1:Fin 4) ≠ 3) (f.injective h))
    (avoid 0) (avoid 1) (avoid 2) (avoid 3)

def Classification : Prop :=
    ∀ (V K : Type) [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
      (G : SimpleGraph V) [DecidableRel G.Adj] (row col : K ↪ V),
    let s := fun i j => G.Adj (row i) (col j)
    let N := fun (s : K → K → Prop) [DecidableRel s] (X : Finset K) =>
      univ.filter fun j => ∃ i ∈ X, s i j
    Nonempty V → G.IsBipartiteWith (Set.range row) (Set.range col) →
    (∀ v, G.degree v = 3) → G.IsEdgeConnected 3 →
    (∀ i, (univ.filter (s i)).card ≤ 3) →
    (∀ j, (univ.filter fun i => s i j).card ≤ 3) →
    (∀ X, X.Nonempty → N s X ≠ univ → X.card + 2 ≤ (N s X).card) →
    (∀ X, X.Nonempty → N (fun i j => s j i) X ≠ univ → X.card + 2 ≤ (N (fun i j => s j i) X).card) →
    (∃ (w : K → K → ℤˣ) (e : ℤˣ), ∀ f : Equiv.Perm K, (∀ j, s (f j) j) →
      Equiv.Perm.sign f * ∏ j, w (f j) j = e) →
    Nonempty ((SimpleGraph.fromRel (fun i j : Fin 14 =>
      i.val < 7 ∧ 7 ≤ j.val ∧ (j.val - i.val) % 7 ∈ ({0, 1, 3} : Finset ℕ))) ≃g G) ∨
    (∃ x y : Copy (cycleGraph 4) G, Disjoint (Set.range x) (Set.range y))

abbrev heawood := SimpleGraph.fromRel (fun i j : Fin 14 =>
  i.val < 7 ∧ 7 ≤ j.val ∧ (j.val - i.val) % 7 ∈ ({0, 1, 3} : Finset ℕ))

def pathOne : Fin 6 → Fin 14 := ![0,7,4,11,1,8]
def pathTwo : Fin 6 → Fin 14 := ![2,9,6,13,3,10]

omit [Fintype V] in
lemma free_hexagon (G : SimpleGraph V) (e : heawood ≃g G) (z : V) :
    ∃ f : Copy (cycleGraph 6) G, z ∉ Set.range f := by
  have eq₁ : ∀ i j, pathOne i = pathOne j → i = j := by decide
  have eq₂ : ∀ i j, pathTwo i = pathTwo j → i = j := by decide
  have edges₁ : ∀ i j, (cycleGraph 6).Adj i j → heawood.Adj (pathOne i) (pathOne j) := by decide
  have edges₂ : ∀ i j, (cycleGraph 6).Adj i j → heawood.Adj (pathTwo i) (pathTwo j) := by decide
  have apart : ∀ i j, pathOne i ≠ pathTwo j := by decide
  let x : Copy (cycleGraph 6) heawood := ⟨⟨pathOne,fun {i j} => edges₁ i j⟩,fun {_ _} => eq₁ _ _⟩
  let y : Copy (cycleGraph 6) heawood := ⟨⟨pathTwo,fun {i j} => edges₂ i j⟩,fun {_ _} => eq₂ _ _⟩
  by_cases h : z ∈ Set.range (e.toCopy.comp x)
  · refine ⟨e.toCopy.comp y,?_⟩
    obtain ⟨i,rfl⟩ := h
    rintro ⟨j,hj⟩
    exact apart i j (e.injective hj.symm)
  · exact ⟨_,h⟩

def freeCycle (R : I → I → Prop) (t : I) :=
  ∃ x : Copy (cycleGraph 6) (graph R), Sum.inr t ∉ Set.range x

lemma classify_end (classify : Classification) (reg : regular R) (rev : regular (flip R))
    (hs : strong R) (sl : slack R) (sr : slack (flip R)) {t : I}
    (sg : localSign R t) : freeCycle R t := by
  have rb : robust R t := by
    intro X Y nt h
    have nx : X ≠ univ := fun e => nt (e.symm ▸ mem_univ _)
    have := hs X Y h.1 nx h.2.1
    exact absurd h.2.2 (by omega)
  let P := graph R
  let : DecidableRel P.Adj := fun _ _ => Classical.propDecidable _
  have b₁ (i : I) : (univ.filter (R i)).card ≤ 3 := by
    rw [← line_card,reg]
  have b₂ (j : I) : (univ.filter (fun i => R i j)).card ≤ 3 := by
    exact (line_card (flip R) j univ).symm.trans_le (rev j).le
  have out := classify (I ⊕ I) I P Function.Embedding.inl Function.Embedding.inr
    ⟨Sum.inr t⟩ (graph_parts R) (graph_cubic reg rev) (connected_piece reg rev t rb)
    b₁ b₂ (fun X n h => sl X _ n h (fun i hi j d => mem_filter.mpr
      ⟨mem_univ _,i,hi,d⟩)) (fun X n h => sr X _ n h (fun i hi j d => mem_filter.mpr
      ⟨mem_univ _,i,hi,d⟩)) (local_weight sg)
  rcases out with he|⟨x,y,dis⟩
  · exact free_hexagon P (Classical.choice he) (.inr t)
  · exact False.elim (Set.disjoint_left.mp dis (square_contains reg rev sg x)
      (square_contains reg rev sg y))

omit [Fintype V] [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] in
lemma embed_free (G : SimpleGraph V) (r c : K ↪ V)
    (parts : G.IsBipartiteWith (Set.range r) (Set.range c))
    (a b : K) {t : I} (free : freeCycle R t) (f g : I → K)
    (fi : Function.Injective f) (gi : Function.Injective g)
    (ok : ∀ i j, j ≠ t → R i j → G.Adj (r (f i)) (c (g j)))
    (avoid : ∀ i j, j ≠ t → f i ≠ a ∨ g j ≠ b) :
    cycleGraph 6 ⊑ G.deleteEdges {s(r a,c b)} := by
  obtain ⟨x,nx⟩ := free
  let p : I ⊕ I → V := Sum.elim (fun i => r (f i)) (fun j => c (g j))
  have dis (i j) : r i ≠ c j := fun h =>
    Set.disjoint_left.mp parts.disjoint ⟨i,rfl⟩ ⟨j,h.symm⟩
  have pinj : Function.Injective p := by
    rintro (i|j) (k|l) h
    · exact congrArg Sum.inl (fi (r.injective h))
    · exact False.elim (dis _ _ h)
    · exact False.elim (dis _ _ h.symm)
    · exact congrArg Sum.inr (gi (c.injective h))
  let H := G.deleteEdges {s(r a,c b)}
  have edge (i j) (n : Sum.inr j ∈ Set.range x) (d : R i j) :
      H.Adj (r (f i)) (c (g j)) := by
    have jt : j ≠ t := fun e => nx (e ▸ n)
    refine deleteEdges_adj.mpr ⟨ok i j jt d,?_⟩
    intro h
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp h) with ⟨hr,hc⟩|⟨hr,_⟩
    · exact (avoid i j jt).elim (fun h => h (r.injective hr)) (fun h => h (c.injective hc))
    · exact dis _ _ hr
  have step (u v) (hu : u ∈ Set.range x) (hv : v ∈ Set.range x)
      (d : (graph R).Adj u v) : H.Adj (p u) (p v) := by
    cases u with
    | inl i =>
      cases v with
      | inl k => exact False.elim d
      | inr l => exact edge i l hv d
    | inr j =>
      cases v with
      | inl k => exact (edge k j hu d).symm
      | inr l => exact False.elim d
  exact ⟨⟨⟨fun i => p (x i),fun {i j} d => step _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ (x.toHom.map_adj d)⟩,
    pinj.comp x.injective⟩⟩

omit [Fintype V] in
lemma end_case (classify : Classification) (G : SimpleGraph V) (r c : K ↪ V)
    (parts : G.IsBipartiteWith (Set.range r) (Set.range c))
    (a b : K) (reg : regular D) (rev : regular (flip D)) (hs : strong D)
    (sg : stable D a b) (h : found D a b) (adj : ∀ i j, D i j → G.Adj (r i) (c j)) :
    cycleGraph 6 ⊑ G.deleteEdges {s(r a,c b)} := by
  obtain ⟨A,B,en,no⟩ := h
  have size := en.1.2.2.1
  have bn : B ≠ univ := by
    intro eq
    rw [eq,card_univ] at size
    have := card_le_univ A
    omega
  obtain ⟨v,nv⟩ := (compl_ne_univ_iff_nonempty Bᶜ).mp (by simpa using bn)
  have n := mem_compl.mp nv
  have sz : Fintype.card ↥(insert v B) = A.card := by
    rw [Fintype.card_coe,card_insert_of_notMem n,size]
  let e : ↥(insert v B) ≃ ↥A := Fintype.equivOfCardEq (by rw [sz,Fintype.card_coe])
  let t : ↥(insert v B) := ⟨v,mem_insert_self _ _⟩
  let f := fun i => (e i).val
  have fi : Function.Injective f := Subtype.val_injective.comp e.injective
  have gb (j : ↥(insert v B)) (ne : j ≠ t) : j.val ∈ B :=
    (mem_insert.mp j.property).resolve_left (fun h => ne (Subtype.ext h))
  have ok (i j : ↥(insert v B)) (ne : j ≠ t) : cap D e i j ↔ D (f i) j := by
    have nj : j.val ≠ v := fun h => ne (Subtype.ext h)
    simp [cap,nj,f]
  obtain ⟨r1,r2⟩ := cap_regular reg rev hs en.1 n e
  obtain ⟨strong',sl,sr⟩ := inherit_slack reg rev hs en r1 r2 t f Subtype.val fi
    Subtype.val_injective (fun i => (e i).property) gb sz ok
  have free := classify_end classify r1 r2 strong' sl sr (cap_sign reg rev sg en.1 no n e)
  refine embed_free G r c parts a b free f Subtype.val fi Subtype.val_injective
    (fun i j ne d => adj _ _ ((ok i j ne).mp d)) ?_
  intro i j ne
  exact no.imp (fun na eq => na (eq ▸ (e i).property)) (fun nb eq => nb (eq ▸ gb j ne))

end CubicPiece

open CubicPiece

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro classify V K _ _ _ G _ row col a b _ parts cubic conn sg
  let D := fun i j => G.Adj (row i) (col j)
  have reg : regular D := input_regular G row col parts cubic
  have rev : regular (flip D) := by
    have e : flip D = fun i j => G.Adj (col i) (row j) := by
      funext i j; exact propext (G.adj_comm _ _)
    rw [e]; exact input_regular G col row parts.symm cubic
  have hs : strong D := input_strong G row col parts conn reg rev
  have s : stable D a b := sg
  rcases either_end reg rev hs a b with ⟨sl,sr⟩|h|h
  · have free := classify_end classify reg rev hs sl sr (stable_local s)
    exact embed_free G row col parts a b free id id Function.injective_id Function.injective_id
      (fun _ _ _ d => d) (fun _ _ n => .inr n)
  · exact end_case classify G row col parts a b reg rev hs s h (fun _ _ d => d)
  · rw [Sym2.eq_swap (a:=row a) (b:=col b)]
    exact end_case classify G col row parts.symm b a rev reg (strong_flip reg rev hs)
      (stable_flip s) h (fun _ _ d => (show G.Adj _ _ from d).symm)
