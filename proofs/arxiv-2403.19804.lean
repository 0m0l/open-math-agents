import OMAStatements.S_arxiv_2403_19804

namespace OMA.S_arxiv_2403_19804
end OMA.S_arxiv_2403_19804

namespace OMA.S_arxiv_2403_19804
end OMA.S_arxiv_2403_19804

namespace OMA.S_arxiv_2403_19804
end OMA.S_arxiv_2403_19804

namespace OMA.S_arxiv_2403_19804
def tails (ν : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | 1 => {[], [ν]}
  | k+2 => tails ν k ∪ (tails ν (k+1)).image (List.cons (ν + (k+1)/2))
end OMA.S_arxiv_2403_19804

namespace OMA.S_arxiv_2403_19804
def ValidTail (ν : ℕ) (k : ℕ) : List ℕ → Prop
  | [] => True
  | x::xs => ν ≤ x ∧ 2*(x-ν) + 2 ≤ k + k%2 ∧ ValidTail ν (2*(x-ν) + (1-k%2)) xs
end OMA.S_arxiv_2403_19804

namespace OMA.S_arxiv_2403_19804
lemma tails_nil (ν k : ℕ) : [] ∈ tails ν k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [tails]
  | one => simp [tails]
  | more k ih _ => exact Finset.mem_union_left _ ih
end OMA.S_arxiv_2403_19804

namespace OMA.S_arxiv_2403_19804
end OMA.S_arxiv_2403_19804

namespace OMA.S_arxiv_2403_19804
end OMA.S_arxiv_2403_19804

open OMA.S_arxiv_2403_19804 in
theorem tails_head_bound (ν k x : ℕ) (xs : List ℕ) (h : x :: xs ∈ tails ν k) : x < ν + (k+1)/2 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [tails] at h
    | 1 => simp [tails] at h; omega
    | k+2 =>
      simp only [tails, Finset.mem_union, Finset.mem_image, List.cons.injEq] at h
      rcases h with h|⟨_,_,hx,_⟩
      · have := ih k (by omega) h; omega
      · omega

open OMA.S_arxiv_2403_19804 in
theorem tails_card (ν k : ℕ) : (tails ν k).card = Nat.fib (k+2) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [tails]
    | 1 => simp [tails, Nat.fib_add_two]
    | k+2 =>
      have hd : Disjoint (tails ν k) ((tails ν (k+1)).image (List.cons (ν+(k+1)/2))) := by
        rw [Finset.disjoint_left]; intro l hl hh
        obtain ⟨xs,_,rfl⟩ := Finset.mem_image.mp hh
        have := tails_head_bound _ _ _ _ hl; omega
      rw [tails, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ List.cons_injective,
        ih k (by omega), ih (k+1) (by omega), Nat.fib_add_two (n := k+2)]

def omaSteps (η : ℕ) (l : List ℕ) := ∀ i (h : i+1 < l.length), if Even (i+η) then l[i+1] < l[i] else l[i+1] ≤ l[i]

theorem omaSteps_cons (η a b : ℕ) (xs : List ℕ) : omaSteps η (a::b::xs) ↔
    (if Even η then b<a else b≤a) ∧ omaSteps (η+1) (b::xs) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa using h 0 (by simp)
    · intro i hi
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h (i+1) (by simpa using hi)
  · rintro ⟨h,hs⟩ (_|i) hi
    · simpa using h
    · have ht := hs i (by simpa using hi)
      rw [show i+1+η = i+(η+1) by omega]
      exact ht

open OMA.S_arxiv_2403_19804 in
theorem validTail_length {ν k : ℕ} {xs : List ℕ} (hv : ValidTail ν k xs) : xs.length ≤ k := by
  induction xs generalizing k with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨h1,h2,h3⟩ := hv
    have := ih h3
    simp only [List.length_cons]; omega

theorem omaSteps_le (a η : ℕ) (xs : List ℕ) (hs : omaSteps η (a::xs)) : ∀ x ∈ xs, x ≤ a := by
 induction xs generalizing a η with
 | nil => simp
 | cons b bs ih =>
   rw [omaSteps_cons] at hs
   have hb : b ≤ a := by have := hs.1; split at this <;> omega
   simp only [List.forall_mem_cons]
   exact ⟨hb, fun x hx => le_trans (ih b (η+1) hs.2 x hx) hb⟩

open OMA.S_arxiv_2403_19804 in
theorem validSteps (ν a η : ℕ) (xs : List ℕ) (ha : ν ≤ a) :
 ValidTail ν (2*(a-ν)+η%2) xs ↔ (∀ x ∈ xs, ν ≤ x ∧ x ≤ a) ∧ omaSteps η (a::xs) := by
 induction xs generalizing a η with
 | nil => simp [ValidTail, omaSteps]
 | cons b bs ih =>
   rw [ValidTail, omaSteps_cons]
   have hp : (2*(a-ν)+η%2)%2 = η%2 := by omega
   rw [hp, show 1-η%2 = (η+1)%2 by omega]
   by_cases hb : ν ≤ b
   · rw [ih b (η+1) hb]
     simp only [List.forall_mem_cons, Nat.even_iff]
     constructor
     · rintro ⟨_, h, hbs, hs⟩
       refine ⟨⟨⟨hb, by omega⟩, fun x hx => ⟨(hbs x hx).1, by have := (hbs x hx).2; omega⟩⟩, ?_, hs⟩
       split <;> omega
     · rintro ⟨⟨⟨_, hba⟩, hbs⟩, hh, hs⟩
       refine ⟨hb, ?_, fun x hx => ⟨(hbs x hx).1, omaSteps_le _ _ _ hs x hx⟩, hs⟩
       split at hh <;> omega
   · simp [hb]

open OMA.S_arxiv_2403_19804 in
theorem tailMemV (ν k : ℕ) (xs : List ℕ) : xs ∈ tails ν k ↔ ValidTail ν k xs := by
 induction k using Nat.strong_induction_on generalizing xs with
 | h k ih =>
   cases xs with
   | nil => simp [tails_nil, ValidTail]
   | cons x xs =>
     match k with
     | 0 => simp [tails, ValidTail]
     | 1 =>
       simp only [tails, Finset.mem_insert, Finset.mem_singleton, List.cons_ne_nil, false_or, List.cons.injEq, ValidTail]
       constructor
       · rintro ⟨rfl,rfl⟩; simp [ValidTail]
       · rintro ⟨h1,h2,h3⟩
         have he : x = ν := by omega
         subst x
         cases xs with
         | nil => simp
         | cons y ys => simp [ValidTail] at h3
     | k+2 =>
       rw [tails, Finset.mem_union, ih k (by omega)]
       simp only [Finset.mem_image, List.cons.injEq, ValidTail]
       have hp : (k+2)%2 = k%2 := by omega
       rw [hp]
       constructor
       · rintro (⟨h1,h2,h3⟩|⟨ys,hy,hx,rfl⟩)
         · exact ⟨h1, by omega,h3⟩
         · refine ⟨by omega, by omega, ?_⟩
           rw [show 2*(x-ν)+(1-k%2) = k+1 by omega]; exact (ih _ (by omega) _).mp hy
       · rintro ⟨h1,h2,h3⟩
         by_cases hh : 2*(x-ν)+2 ≤ k+k%2
         · exact Or.inl ⟨h1,hh,h3⟩
         · right; refine ⟨xs, ?_, by omega, rfl⟩
           apply (ih (k+1) (by omega) xs).mpr
           rwa [show k+1 = 2*(x-ν)+(1-k%2) by omega]

open OMA.S_arxiv_2403_19804 in
theorem F_tail_image (n ν μ η : ℕ) (hν : 1 ≤ ν) (ha : ν ≤ μ) (hn : μ ≤ n) : F n ν μ η =
 List.cons μ '' (↑(tails ν (2*(μ-ν)+η%2)) : Set (List ℕ)) := by
 ext l
 constructor
 · rintro ⟨_,_,hh,hb,hs⟩
   obtain ⟨xs,rfl⟩ := List.head?_eq_some_iff.mp hh
   refine ⟨xs, (tailMemV ..).mpr ((validSteps ν μ η xs ha).mpr ⟨?_,hs⟩),rfl⟩
   exact fun x hx => hb x (List.mem_cons_of_mem _ hx)
 · rintro ⟨xs,hxs,rfl⟩
   have hv := (tailMemV ν (2*(μ-ν)+η%2) xs).mp hxs
   obtain ⟨hb,hs⟩ := (validSteps ν μ η xs ha).mp hv
   have hl := validTail_length hv
   exact ⟨by simp, by simp only [List.length_cons]; omega, rfl, by simpa using And.intro (And.intro ha (le_refl μ)) hb, hs⟩

open OMA.S_arxiv_2403_19804 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2403_19804.main := by
 intro n ν μ hν ha hn
 constructor <;> rw [F_tail_image _ _ _ _ hν ha hn, Set.ncard_image_of_injective _ List.cons_injective, Set.ncard_coe_finset, tails_card] <;> rfl
