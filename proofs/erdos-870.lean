/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @shc261392 (upstream commit e33eef00e29fd4d1f10455d0f7ebe3c7c4721291).
Proof from @bufoproover (PR #195644, commit 52e72ec05ebc19dcfa2a3d3dd6e7c67cf33567f3).
Source: https://github.com/bufoproover/open-math-agents/blob/52e72ec05ebc19dcfa2a3d3dd6e7c67cf33567f3/proofs/erdos-870.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_erdos_870

open Filter OMA.S_erdos_870
namespace Counter870

def representations (k : ℕ) (A : Set ℕ) (n : ℕ) : Set (List ℕ) :=
  {l | l.length ≤ k ∧ l.Pairwise (· ≤ ·) ∧ (∀ x ∈ l, x ∈ A) ∧ l.sum = n}

def IsAsymptoticBasis (k : ℕ) (A : Set ℕ) : Prop :=
  A ⊆ Set.Ioi 0 ∧ ∀ᶠ n : ℕ in atTop, (representations k A n).Nonempty

def multReps (A : Set ℕ) (k n : ℕ) : Set (Multiset ℕ) :=
  {s | s.card ≤ k ∧ (∀ x ∈ s, x ∈ A) ∧ s.sum = n}

lemma coe_repr {A : Set ℕ} {k n : ℕ} {l : List ℕ} (h : l ∈ representations k A n) :
    (l : Multiset ℕ) ∈ multReps A k n := by
  obtain ⟨hl,_,hm,hs⟩ := h
  exact ⟨by simpa using hl, by simpa using hm, by simpa using hs⟩

lemma sort_repr {A : Set ℕ} {k n : ℕ} {s : Multiset ℕ} (h : s ∈ multReps A k n) :
    s.sort (· ≤ ·) ∈ representations k A n := by
  have he : ((s.sort (· ≤ ·) : List ℕ) : Multiset ℕ) = s := Multiset.sort_eq _ _
  rw [← he] at h
  obtain ⟨hl,hm,hs⟩ := h
  exact ⟨by simpa using hl, Multiset.pairwise_sort _ _, by simpa using hm, hs⟩

lemma basis_from_lists {A : Set ℕ} {k : ℕ} (h : IsAsymptoticBasis k A) : IsBasisOfOrder A k := by
  filter_upwards [h.2] with n hn
  obtain ⟨l,hl⟩ := hn
  exact ⟨(l : Multiset ℕ), coe_repr hl⟩

lemma basis_to_lists {A : Set ℕ} {k : ℕ} (h : IsBasisOfOrder A k)
    (hp : A ⊆ Set.Ioi 0) : IsAsymptoticBasis k A := by
  refine ⟨hp, ?_⟩
  filter_upwards [h] with n hn
  obtain ⟨s,hs⟩ := hn
  exact ⟨s.sort (· ≤ ·), sort_repr hs⟩

lemma count_bridge (A : Set ℕ) (k n : ℕ) : (representations k A n).ncard = r A k n := by
  change (representations k A n).ncard = (multReps A k n).ncard
  symm
  refine Set.ncard_congr (fun s _ => s.sort (· ≤ ·)) (fun _ hs => sort_repr hs) ?_ ?_
  · intro s t hs ht he
    simpa only [Multiset.sort_eq] using congrArg (fun l : List ℕ => (l : Multiset ℕ)) he
  · intro l hl
    refine ⟨(l : Multiset ℕ), coe_repr hl, ?_⟩
    apply List.Perm.eq_of_pairwise' (Multiset.pairwise_sort _ (· ≤ ·)) hl.2.1
    apply Multiset.coe_eq_coe.mp
    rw [Multiset.sort_eq]

structure State where
  cut : ℕ
  spare : ℕ
  elems : Finset ℕ

def State.p (s : State) : ℕ := 8 * (s.cut + 1)
def State.d (s : State) : ℕ := s.p * (2 * (s.cut + 1))
def State.w (s : State) : ℕ := s.p * s.d
def State.low (s : State) : ℕ := 2 * s.w - s.d
def State.f (s : State) (i : ℕ) : ℕ := if i + 1 ∈ s.elems then i + 1 else s.spare
def State.next (s : State) (i : ℕ) : State :=
  ⟨8 * s.w + 8 * s.d + s.f i, s.p,
    s.elems ∪ ((Finset.Ioc s.cut s.low).filter fun x => x % s.p ≠ s.f i) ∪
      ((Finset.range (2 * s.p + 1)).image fun j => 4 * s.w + s.p * j)⟩
def stage : ℕ → State
  | 0 => ⟨16, 1, {1}⟩
  | i + 1 => (stage i).next i

def full : Set ℕ := {a | ∃ i, a ∈ (stage i).elems}
def tailSet (i : ℕ) : Set ℕ := full ∩ Set.Ici i
def lim (i : ℕ) : ℕ := (stage (i+1)).cut + 2*(stage i).p

lemma scales (s : State) (h : 16 ≤ s.cut) :
    s.cut < s.p ∧ 136 ≤ s.p ∧ 16 * s.p ≤ s.d ∧ 32 * s.d ≤ s.w ∧ s.p * s.p = 4 * s.d := by
  have hp : 136 ≤ s.p := by unfold State.p; omega
  have hd : 16 * s.p ≤ s.d := by
    unfold State.d
    calc
      16 * s.p = s.p * 16 := Nat.mul_comm ..
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have hw : 32 * s.d ≤ s.w := Nat.mul_le_mul_right _ (by omega)
  refine ⟨?_, hp, hd, hw, ?_⟩
  · unfold State.p; omega
  · unfold State.d State.p; ring

lemma stepGood (s : State) (i : ℕ) (hc : 16 ≤ s.cut) (hs : i + 1 ≤ s.spare)
    (hsm : s.spare ∈ s.elems) (he : ∀ a ∈ s.elems, 0 < a ∧ a ≤ s.cut) :
    i + 1 ≤ s.f i ∧ s.f i ≤ s.cut ∧ s.f i ∈ s.elems ∧ s.cut < (s.next i).cut ∧
    i + 2 ≤ (s.next i).spare ∧ (s.next i).spare ∈ (s.next i).elems ∧
    (∀ a ∈ (s.next i).elems, 0 < a ∧ a ≤ (s.next i).cut) := by
  obtain ⟨hp, hp', hd, hw, hq⟩ := scales s hc
  have hfmem : s.f i ∈ s.elems := by unfold State.f; split <;> assumption
  have hfi : i + 1 ≤ s.f i := by unfold State.f; split <;> omega
  have hfb := he _ hfmem
  have hi : s.cut < 8 * s.w + 8 * s.d + s.f i := by omega
  have hlow : s.p ≤ s.low := by unfold State.low; omega
  refine ⟨hfi, hfb.2, hfmem, hi, ?_, ?_, ?_⟩
  · change i + 2 ≤ s.p
    have := he _ hsm
    omega
  · change s.p ∈ s.elems ∪ _ ∪ _
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    simp [hp, hlow, show 0 ≠ s.f i by omega]
  · intro a ha
    change 0 < a ∧ a ≤ 8 * s.w + 8 * s.d + s.f i
    simp only [State.next, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc,
      Finset.mem_image, Finset.mem_range] at ha
    rcases ha with (ha | ⟨⟨ha, hb⟩, _⟩) | ⟨j, hj, rfl⟩
    · have := he _ ha; omega
    · unfold State.low at hb; omega
    · have hj' : s.p * j ≤ 8 * s.d := by
        calc
          s.p * j ≤ s.p * (2 * s.p) := Nat.mul_le_mul_left _ (by omega)
          _ = 2 * (s.p * s.p) := by ring
          _ = _ := by omega
      omega

lemma good (i : ℕ) : 16 ≤ (stage i).cut ∧ i + 1 ≤ (stage i).spare ∧
    (stage i).spare ∈ (stage i).elems ∧
    ∀ a ∈ (stage i).elems, 0 < a ∧ a ≤ (stage i).cut := by
  induction i with
  | zero => simp [stage]
  | succ i ih =>
    obtain ⟨h1,h2,h3,h4⟩ := ih
    obtain ⟨_,_,_,h5,h6,h7,h8⟩ := stepGood _ i h1 h2 h3 h4
    exact ⟨h1.trans h5.le,h6,h7,h8⟩

lemma stepFacts (i : ℕ) : i + 1 ≤ (stage i).f i ∧ (stage i).f i ≤ (stage i).cut ∧
    (stage i).f i ∈ (stage i).elems ∧ (stage i).cut < (stage (i+1)).cut := by
  obtain ⟨h1,h2,h3,h4⟩ := good i
  obtain ⟨a,b,c,d,_⟩ := stepGood _ i h1 h2 h3 h4
  exact ⟨a,b,c,d⟩

lemma cutMono : StrictMono fun i => (stage i).cut := strictMono_nat_of_lt_succ fun i => (stepFacts i).2.2.2

lemma elemsMono : Monotone fun i => (stage i).elems := by
  apply monotone_nat_of_le_succ
  intro i x hx
  exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)

lemma low_mem (i x : ℕ) (h₁ : (stage i).cut < x) (h₂ : x ≤ (stage i).low)
    (h₃ : x % (stage i).p ≠ (stage i).f i) : x ∈ full := by
  refine ⟨i+1, Finset.mem_union_left _ (Finset.mem_union_right _ ?_)⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h₁,h₂⟩,h₃⟩

lemma high_mem (i j : ℕ) (h : j ≤ 2 * (stage i).p) : 4 * (stage i).w + (stage i).p * j ∈ full := by
  refine ⟨i+1, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),rfl⟩)⟩

lemma new_gt (s : State) (i x : ℕ) (hc : 16 ≤ s.cut) (hx : x ∈ (s.next i).elems) (hle : x ≤ s.cut) :
    x ∈ s.elems := by
  obtain ⟨hp,hp',hd,hw,hq⟩ := scales s hc
  simp only [State.next, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc,
      Finset.mem_image, Finset.mem_range] at hx
  rcases hx with (hx | ⟨⟨h,_⟩,_⟩) | ⟨j,h,rfl⟩
  · exact hx
  · omega
  · omega

lemma full_cut (i x : ℕ) (hx : x ∈ full) (hle : x ≤ (stage i).cut) : x ∈ (stage i).elems := by
  obtain ⟨j,hj⟩ := hx
  induction j with
  | zero => exact elemsMono (Nat.zero_le _) hj
  | succ j ih =>
    by_cases h : j+1 ≤ i
    · exact elemsMono h hj
    · have h' : i ≤ j := by omega
      apply ih
      exact new_gt _ _ _ (good j).1 hj (hle.trans (cutMono.monotone h'))

lemma scale_stage (i : ℕ) : (stage i).cut < (stage i).p ∧ 136 ≤ (stage i).p ∧
    16 * (stage i).p ≤ (stage i).d ∧ 32 * (stage i).d ≤ (stage i).w ∧
    (stage i).p * (stage i).p = 4 * (stage i).d := scales _ (good i).1

lemma div_d (s : State) : s.p ∣ s.d := ⟨_,rfl⟩
lemma div_w (s : State) : s.p ∣ s.w := ⟨_,rfl⟩
lemma high_bounds (s : State) {j : ℕ} (hj : j ≤ 2 * s.p) :
    4 * s.w ≤ 4 * s.w + s.p*j ∧ 4 * s.w + s.p*j ≤ 4 * s.w + 8 * s.d := by
  constructor
  · omega
  · apply Nat.add_le_add_left
    calc
      s.p * j ≤ s.p * (2 * s.p) := Nat.mul_le_mul_left _ hj
      _ = 8 * s.d := by unfold State.d State.p; ring

lemma high_mod (s : State) (j : ℕ) : (4 * s.w + s.p*j) % s.p = 0 := by
  exact Nat.mod_eq_zero_of_dvd (dvd_add (dvd_mul_of_dvd_right (div_w _) _) (dvd_mul_right _ _))

lemma mem_sum {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with rfl|hx
    · simp
    · exact (ih hx).trans (Nat.le_add_left ..)

set_option maxHeartbeats 1500000 in
lemma crit (i : ℕ) : ∀ l ∈ representations 3 full (stage (i+1)).cut, (stage i).f i ∈ l := by
  let s := stage i
  obtain ⟨hp,hp',hd,hw,hq⟩ := scale_stage i
  change s.cut < s.p at hp
  change 136 ≤ s.p at hp'
  change 16 * s.p ≤ s.d at hd
  change 32 * s.d ≤ s.w at hw
  have hf : s.f i ≤ s.cut := (stepFacts i).2.1
  have hfi : i+1 ≤ s.f i := (stepFacts i).1
  have hc : (stage (i+1)).cut = 8 * s.w + 8 * s.d + s.f i := rfl
  let test := fun x : ℕ => (x ≤ 2*s.w-s.d ∧ (x % s.p ≠ s.f i ∨ x = s.f i)) ∨
      (4*s.w ≤ x ∧ x ≤ 4*s.w+8*s.d ∧ x % s.p = 0)
  have cls : ∀ x ∈ full, x ≤ (stage (i+1)).cut → test x := by
    intro x hx hxle
    have hx' : x ∈ (s.next i).elems := full_cut _ _ hx hxle
    simp only [State.next, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc,
      Finset.mem_image, Finset.mem_range] at hx'
    rcases hx' with (hx' | ⟨⟨_,h⟩,hn⟩) | ⟨j,hj,rfl⟩
    · have h1 : x ≤ s.cut := ((good i).2.2.2 _ hx').2
      exact Or.inl ⟨by omega, by rw [Nat.mod_eq_of_lt (by omega : x < s.p)]; tauto⟩
    · exact Or.inl ⟨h, Or.inl hn⟩
    · exact Or.inr ⟨(high_bounds s (by omega : j ≤ 2*s.p)).1,
          (high_bounds s (by omega : j ≤ 2*s.p)).2,high_mod _ _⟩
  have core : ∀ a b c : ℕ, test a → test b → test c →
      a+b+c = (stage (i+1)).cut → a = s.f i ∨ b = s.f i ∨ c = s.f i := by
    intro a b c ha hb hcc hsum
    have hmod : (a+b+c) % s.p = s.f i := by
      rw [hsum,hc, Nat.add_mod, Nat.mod_eq_zero_of_dvd
        (dvd_add (dvd_mul_of_dvd_right (div_w _) _) (dvd_mul_of_dvd_right (div_d _) _)),
        zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : s.f i < s.p)]
    rw [Nat.add_mod (a+b), Nat.add_mod a b] at hmod
    dsimp only [test] at ha hb hcc
    rcases ha with ⟨ha,ha'⟩|⟨ha,ha',ha''⟩ <;>
      rcases hb with ⟨hb,hb'⟩|⟨hb,hb',hb''⟩ <;>
      rcases hcc with ⟨hcc,hc'⟩|⟨hcc,hc',hc''⟩
    all_goals try (rw [hc] at hsum; omega)
    · simp [hb'',hc''] at hmod
      tauto
    · simp [ha'',hc''] at hmod
      tauto
    · simp [ha'',hb''] at hmod
      tauto
  have zcls : test 0 := Or.inl ⟨Nat.zero_le _,Or.inl (by simp; omega)⟩
  rintro l ⟨hlen,_,hm,hsum⟩
  have hm' : ∀ x ∈ l, test x := fun x hx => cls x (hm x hx) (hsum ▸ mem_sum hx)
  change s.f i ∈ l
  match l with
  | [] => simp at hsum; omega
  | [a] =>
    have h := core a 0 0 (hm' a (by simp)) zcls zcls (by simpa using hsum)
    have : a = s.f i := by omega
    simp [this]
  | [a,b] =>
    have h := core a b 0 (hm' a (by simp)) (hm' b (by simp)) zcls (by simpa using hsum)
    have : a = s.f i ∨ b = s.f i := by omega
    rcases this with hh|hh <;> simp [hh]
  | [a,b,c] =>
    have h := core a b c (hm' a (by simp)) (hm' b (by simp)) (hm' c (by simp)) (by simpa [Nat.add_assoc] using hsum)
    rcases h with hh|hh|hh <;> simp [hh]
  | a::b::c::e::xs => simp at hlen; omega

lemma repr_mono {A B : Set ℕ} (h : A ⊆ B) (n : ℕ) :
    representations 3 A n ⊆ representations 3 B n := by
  rintro l ⟨hl,ho,hm,hs⟩
  exact ⟨hl,ho,fun x hx => h (hm x hx),hs⟩

lemma repr_fin (A : Set ℕ) (n : ℕ) : (representations 3 A n).Finite := by
  classical
  apply ((List.finite_length_le (Fin (n+1)) 3).image (List.map Fin.val)).subset
  rintro l ⟨hl,_,_,hs⟩
  have h : ∀ x ∈ l, x < n+1 := by
    intro x hx
    have := mem_sum hx
    omega
  refine ⟨l.pmap (fun x hx => (⟨x,hx⟩ : Fin (n+1))) h, ?_, ?_⟩
  · simpa using hl
  · simp [List.map_pmap]

lemma many {A : Set ℕ} {n m : ℕ} (l : ℕ → List ℕ) (P Q : ℕ → Prop)
    (hp : ∀ j k, j < m → k < m → P j → P k → j = k)
    (hq : ∀ j k, j < m → k < m → Q j → Q k → j = k)
    (hl : Function.Injective l)
    (h : ∀ j, j < m → ¬ P j → ¬ Q j → l j ∈ representations 3 A n) :
    m - 2 ≤ (representations 3 A n).ncard := by
  classical
  let r := Finset.range m
  let p := r.filter P
  let q := r.filter Q
  have hp' : p.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro j hj k hk
    simp [p,r] at hj hk
    exact hp j k hj.1 hk.1 hj.2 hk.2
  have hq' : q.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro j hj k hk
    simp [q,r] at hj hk
    exact hq j k hj.1 hk.1 hj.2 hk.2
  have hu := Finset.card_union_le p q
  have hsub : p ∪ q ⊆ r := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  have hr : r.card = m := Finset.card_range _
  have him := Finset.card_image_of_injective (s := r \ (p ∪ q)) hl
  have hcount : ((r \ (p ∪ q)).image l).card ≤ (representations 3 A n).ncard := by
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard _ (repr_fin A n)
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    simp [r,p,q,not_or] at hj
    exact h j hj.1 (hj.2.1 hj.1) (hj.2.2 hj.1)
  omega

lemma short_mod {p x y : ℕ} (hx : x < y + p) (hy : y < x + p)
    (he : x % p = y % p) : x = y := by
  have h : x ≡ y [MOD p] := he
  exact le_antisymm (h.le_of_lt_add hx) (h.symm.le_of_lt_add hy)

lemma bad_first {s m p f : ℕ} (hmp : m ≤ p) :
    ∀ j k, j < m → k < m → (s+j)%p = f → (s+k)%p = f → j = k := by
  intro j k hj hk h₁ h₂
  have := short_mod (by omega : s+j < (s+k)+p) (by omega : s+k < (s+j)+p) (h₁.trans h₂.symm)
  omega

lemma bad_second {s b m p f : ℕ} (hmp : m ≤ p) (hs : s+m ≤ b+1) :
    ∀ j k, j < m → k < m → (b-(s+j))%p = f → (b-(s+k))%p = f → j = k := by
  intro j k hj hk h₁ h₂
  have := short_mod (by omega : b-(s+j) < (b-(s+k))+p) (by omega : b-(s+k) < (b-(s+j))+p) (h₁.trans h₂.symm)
  omega

lemma middle {A : Set ℕ} {t p d w f r n : ℕ} (tail : List ℕ)
    (hcut : t < p) (hd : 16*p ≤ d) (hw : 32*d ≤ w)
    (hlo : w ≤ r) (hhi : r ≤ 4*w-4*d)
    (h : ∀ x, t < x → x ≤ 2*w-d → x%p ≠ f → x ∈ A)
    (ht : tail.length ≤ 1) (horder : ∀ x ∈ tail, r/2+p+1 ≤ x ∧ x ∈ A)
    (hn : r + tail.sum = n) : p - 2 ≤ (representations 3 A n).ncard := by
  let a := r/2-p
  apply many (m := p) (fun j => (a+j)::(r-(a+j))::tail)
    (fun j => (a+j)%p=f) (fun j => (r-(a+j))%p=f)
    (bad_first le_rfl) (bad_second le_rfl (by dsimp [a]; omega))
  · intro j k hjk
    have := congrArg List.head? hjk
    simpa using this
  · intro j hj hmoda hmodb
    have ha : t < a+j := by dsimp [a]; omega
    have hab : a+j ≤ r-(a+j) := by dsimp [a]; omega
    have hb : r-(a+j) ≤ r/2+p+1 := by dsimp [a]; omega
    have hb' : r/2+p+1 ≤ 2*w-d := by omega
    have ht' : tail.Pairwise (· ≤ ·) := by
      cases tail with
      | nil => simp
      | cons x xs =>
        cases xs with
        | nil => simp
        | cons y ys => simp at ht
    refine ⟨by simp; omega, ?_, ?_, ?_⟩
    · simp only [List.pairwise_cons, List.mem_cons]
      exact ⟨fun x hx => hx.elim (fun hh => hh ▸ hab)
        (fun hx => hab.trans (hb.trans (horder _ hx).1)),
        fun x hx => hb.trans (horder _ hx).1, ht'⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl|rfl|hx
      · exact h _ ha (hab.trans (hb.trans hb')) hmoda
      · exact h _ (ha.trans_le hab) (hb.trans hb') hmodb
      · exact (horder _ hx).2
    · simp only [List.sum_cons]; omega

lemma end_block {A : Set ℕ} {t p d w f n : ℕ}
    (hcut : t < p) (hp : 136 ≤ p) (hd : 16*p ≤ d) (hw : 32*d ≤ w)
    (hpd : p*p = 4*d) (hpw : p ∣ w) (hf : f < p) (hfA : f ∈ A)
    (hlo : 8*w+4*d ≤ n) (hhi : n ≤ 8*w+8*d+f+2*p)
    (h : ∀ x, t < x → x ≤ 2*w-d → x%p ≠ f → x ∈ A)
    (hhigh : ∀ j, j ≤ 2*p → 4*w+p*j ∈ A) :
    p/4 - 2 ≤ (representations 3 A n).ncard := by
  let a := if n%p = f then f else p + n%p
  have hrem := Nat.mod_lt n (by omega : 0 < p)
  have hamod : a%p = n%p := by
    dsimp only [a]
    split
    next hh => rw [hh, Nat.mod_eq_of_lt hf]
    next => simp
  have hal : a < 2*p := by dsimp only [a]; split <;> omega
  have haA : a ∈ A := by
    dsimp only [a]
    split
    · exact hfA
    next hh => exact h _ (by omega) (by omega) (by simpa using hh)
  let u := (n-a-8*w)/p
  have hdvd : p ∣ n-a-8*w := by
    have hm : n ≡ a [MOD p] := hamod.symm
    have hzero : 8*w ≡ 0 [MOD p] := (dvd_mul_of_dvd_right hpw 8).modEq_zero_nat
    have hm' : n-a ≡ 0 [MOD p] := by
      simpa using hm.sub (by omega : a ≤ n) (le_refl a) (Nat.ModEq.refl a)
    have hz := hm'.sub (by omega : 8*w ≤ n-a) (Nat.zero_le _) hzero
    exact Nat.modEq_zero_iff_dvd.mp (by simpa using hz)
  have hu : p*u = n-a-8*w := Nat.mul_div_cancel' hdvd
  have hu1 : p-2 ≤ u := by
    by_contra! hh
    have hle := Nat.mul_le_mul_left p (show u+2 ≤ p-1 by omega)
    have hlt := Nat.mul_lt_mul_of_pos_left (show p-1 < p by omega) (show 0 < p by omega)
    rw [Nat.mul_add] at hle
    omega
  have hu2 : u ≤ 2*p+3 := by
    by_contra! hh
    have hle := Nat.mul_le_mul_left p (show 2*p+4 ≤ u by omega)
    rw [Nat.mul_add] at hle
    have heq : p*(2*p)=8*d := by rw [← show 2*(p*p)=8*d by omega]; ring
    omega
  let v := fun j : ℕ => p/4+j
  apply many (m := p/4) (fun j => [a,4*w+p*v j,4*w+p*(u-v j)]) (fun _ => False) (fun _ => False)
    (by simp) (by simp)
  · intro j k hh
    simp only [List.cons.injEq, true_and, Nat.add_left_cancel_iff] at hh
    have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) hh.1
    dsimp [v] at this
    omega
  · intro j hj _ _
    have hv : 2*v j ≤ u := by dsimp [v]; omega
    have huv : u-v j ≤ 2*p := by dsimp [v]; omega
    have hord := Nat.mul_le_mul_left p (show v j ≤ u-v j by omega)
    have hsum : p * v j + p * (u-v j) = p*u := by rw [← Nat.mul_add]; congr 1; omega
    refine ⟨by simp, ?_, ?_, ?_⟩
    · have h₁ : a ≤ 4*w+p*v j := by omega
      have h₂ : a ≤ 4*w+p*(u-v j) := by omega
      have h₃ : 4*w+p*v j ≤ 4*w+p*(u-v j) := by omega
      simp [List.pairwise_cons,h₁,h₂,h₃]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, or_imp, forall_and, forall_eq]
      exact ⟨haA,hhigh _ (by omega),hhigh _ huv⟩
    · simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega

lemma logarithm (c : ℝ) (hc : 0 < c) :
    ∃ M : ℕ, ∀ p ≥ M, 16 ≤ p → ∀ n : ℕ, 0 < n → n ≤ p^16 → c * Real.log (n : ℝ) ≤ (p / 8 : ℕ) := by
  have he : ∀ᶠ x : ℝ in atTop, ‖Real.log x‖ ≤ (1/(256*c)) * ‖id x‖ :=
    Real.isLittleO_log_id_atTop.def (by positivity)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually he)
  refine ⟨M,?_⟩
  intro p hp hp' n hn hnp
  have hx := hM p hp
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg p : 0 ≤ (p : ℝ))] at hx
  have hlog : Real.log (n : ℝ) ≤ 16 * Real.log (p : ℝ) := by
    have : Real.log (n : ℝ) ≤ Real.log ((p : ℝ)^16) := Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hnp)
    simpa [Real.log_pow] using this
  have hd : (p : ℝ) / 16 ≤ ((p / 8 : ℕ) : ℝ) := by
    have hm : p ≤ 16 * (p / 8) := by omega
    have hr : (p : ℝ) ≤ 16 * ((p / 8 : ℕ) : ℝ) := by exact_mod_cast hm
    linarith
  calc
    _ ≤ c * (16 * Real.log (p : ℝ)) := mul_le_mul_of_nonneg_left hlog hc.le
    _ ≤ c * (16 * ((1 / (256*c)) * (p : ℝ))) := by gcongr; exact (le_abs_self _).trans hx
    _ = (p : ℝ) / 16 := by field_simp; ring
    _ ≤ _ := hd

lemma pm (i : ℕ) : (stage i).p ≤ (stage (i+1)).p := by
  unfold State.p
  have := (stepFacts i).2.2.2
  omega

lemma lower_block (i n : ℕ) (hn : lim i < n) (hu : n ≤ (stage (i+1)).low) :
    (stage i).p - 2 ≤ (representations 3 (tailSet i) n).ncard := by
  let q := (stage i).p
  let p := (stage (i+1)).p
  let f := (stage i).f i
  let g := (stage (i+1)).f (i+1)
  have hn' : (stage (i+1)).cut + 2*q < n := hn
  have hq : (stage i).cut < q := (scale_stage i).1
  have hqi : i + 1 ≤ q := (stepFacts i).1.trans ((stepFacts i).2.1.trans hq.le)
  have hqq : q ≤ p := pm i
  have hqlo : 2*q ≤ (stage i).low := by
    obtain ⟨_,_,hd,hw,_⟩ := scale_stage i
    unfold State.low; omega
  have hqcut : (stage i).low ≤ (stage (i+1)).cut := by
    change 2*(stage i).w-(stage i).d ≤ 8*(stage i).w+8*(stage i).d+(stage i).f i
    omega
  apply many (m := q) (fun j => [q+j,n-(q+j)]) (fun j => (q+j)%q=f) (fun j => (n-(q+j))%p=g)
    (bad_first le_rfl) (bad_second hqq (by omega))
  · intro j k hh
    have := congrArg List.head? hh
    simpa using this
  · intro j hj h₁ h₂
    have ha : q+j ∈ tailSet i := ⟨low_mem _ _ (by omega) (by omega) h₁, by change i ≤ q+j; omega⟩
    have hb : n-(q+j) ∈ tailSet i := ⟨low_mem _ _ (by omega) (by omega) h₂, by change i ≤ n-(q+j); omega⟩
    have hab : q+j ≤ n-(q+j) := by omega
    exact ⟨by simp, by simp [List.pairwise_cons,hab], by simpa using And.intro ha hb, by simp; omega⟩

set_option maxHeartbeats 1500000 in
lemma cover (i n : ℕ) (hn : lim i < n) (hu : n ≤ lim (i+1)) :
    (stage i).p/8 ≤ (representations 3 (tailSet i) n).ncard := by
  let j := i+1
  let s := stage j
  let A := tailSet i
  change (stage i).p/8 ≤ (representations 3 A n).ncard
  have hp0 := (scale_stage i).2.1
  have hpM : (stage i).p ≤ s.p := pm i
  obtain ⟨hp,hpl,hd,hw,hpd⟩ := scales s (good j).1
  obtain ⟨hf0,hft,hfm,_⟩ := stepFacts j
  change s.f j ≤ s.cut at hft
  have hfj : i+2 ≤ s.f j := hf0
  have hfi : i ≤ s.cut := by omega
  have hfpos : 0 < s.f j := by omega
  have hfA : s.f j ∈ A := ⟨⟨j,hfm⟩, by change i ≤ s.f j; omega⟩
  have hL : ∀ x, s.cut < x → x ≤ 2*s.w-s.d → x%s.p ≠ s.f j → x ∈ A := by
    intro x hx hy hz
    exact ⟨low_mem _ _ hx hy hz, by change i ≤ x; omega⟩
  have hH : ∀ u, u ≤ 2*s.p → 4*s.w+s.p*u ∈ A := by
    intro u h
    exact ⟨high_mem _ _ h, by change i ≤ 4*s.w+s.p*u; omega⟩
  have hU : n ≤ 8*s.w+8*s.d+s.f j+2*s.p := hu
  have result : (stage i).p - 2 ≤ (representations 3 A n).ncard ∨
      s.p - 2 ≤ (representations 3 A n).ncard ∨
      s.p/4 - 2 ≤ (representations 3 A n).ncard := by
    by_cases h0 : n ≤ 2*s.w-s.d
    · exact Or.inl (lower_block i n hn h0)
    right
    by_cases h1 : n ≤ 3*s.w
    · left
      exact middle (r := n) [] hp hd hw (by omega) (by omega) hL (by simp) (by simp) (by simp)
    by_cases h2 : n ≤ 5*s.w
    · left
      let e := 2*s.w-2*s.d
      have he : e ∈ A := by
        have hm : e%s.p = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_sub
          (dvd_mul_of_dvd_right (div_w _) 2) (dvd_mul_of_dvd_right (div_d _) 2))
        apply hL _ (by dsimp [e]; omega) (by dsimp [e]; omega)
        rw [hm]; omega
      apply middle (r := n-e) [e] hp hd hw (by dsimp [e]; omega) (by dsimp [e]; omega) hL (by simp)
      · intro x hx
        simp only [List.mem_singleton] at hx
        subst x
        exact ⟨by dsimp [e]; omega,he⟩
      · simp; dsimp [e]; omega
    by_cases h3 : n ≤ 6*s.w
    · left
      have he : 4*s.w ∈ A := by simpa using hH 0 (by omega)
      apply middle (r := n-4*s.w) [4*s.w] hp hd hw (by omega) (by omega) hL (by simp)
      · simpa using And.intro (show (n-4*s.w)/2+s.p+1 ≤ 4*s.w by omega) he
      · simp; omega
    by_cases h4 : n ≤ 8*s.w+4*s.d
    · left
      let e := 4*s.w+8*s.d
      have he : e ∈ A := by
        have hm : s.p*(2*s.p) = 8*s.d := by rw [← show 2*(s.p*s.p)=8*s.d by omega]; ring
        simpa [e,hm] using hH (2*s.p) le_rfl
      apply middle (r := n-e) [e] hp hd hw (by dsimp [e]; omega) (by dsimp [e]; omega) hL (by simp)
      · simpa using And.intro (show (n-e)/2+s.p+1 ≤ e by dsimp [e]; omega) he
      · simp; dsimp [e]; omega
    right
    exact end_block hp hpl hd hw hpd (div_w _) (hft.trans_lt hp) hfA (by omega) hU hL hH
  rcases result with hh|hh|hh <;> omega

lemma cut_lower (i : ℕ) : i + 1 ≤ (stage i).cut := (stepFacts i).1.trans (stepFacts i).2.1

lemma find_window (M n : ℕ) (h : lim M < n) : ∃ i ≥ M, lim i < n ∧ n ≤ lim (i+1) := by
  have hm : Monotone lim := by
    apply monotone_nat_of_le_succ
    intro i
    have := pm i
    have := (stepFacts (i+1)).2.2.2
    unfold lim; omega
  have hex : ∃ j, n ≤ lim j := ⟨n,by have := cut_lower (n+1); unfold lim; omega⟩
  have hs := Nat.find_spec hex
  have hh : M < Nat.find hex := by
    by_contra! hh
    exact (not_le_of_gt h) (hs.trans (hm hh))
  generalize he : Nat.find hex = j at hs hh
  cases j with
  | zero => omega
  | succ i =>
    refine ⟨i,by omega,?_,hs⟩
    exact lt_of_not_ge (Nat.find_min hex (by omega))

lemma pow_step (s : State) (i : ℕ) (hc : 16 ≤ s.cut) (hf : s.f i ≤ s.cut) :
    (s.next i).cut+2*s.p ≤ s.p^4 ∧ (s.next i).p ≤ s.p^4 := by
  obtain ⟨hp,hp0,hd,hw,hpd⟩ := scales s hc
  have hd' : s.d ≤ s.p*s.p := by omega
  have hw' : s.w ≤ s.p^3 := by
    calc
      s.w ≤ s.p*(s.p*s.p) := Nat.mul_le_mul_left _ hd'
      _ = _ := by ring
  have hbig : 128*s.p^3 ≤ s.p^4 := by
    calc
      128*s.p^3 ≤ s.p*s.p^3 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have ht : (s.next i).cut+2*s.p ≤ 12*s.w := by change 8*s.w+8*s.d+s.f i+2*s.p ≤ _; omega
  constructor
  · omega
  · change 8*((s.next i).cut+1) ≤ s.p^4
    omega

lemma pow_window (i n : ℕ) (hn : n ≤ lim (i+1)) : n ≤ (stage i).p^16 := by
  have h1 := (pow_step _ i (good i).1 (stepFacts i).2.1).2
  have h2 := (pow_step _ (i+1) (good (i+1)).1 (stepFacts (i+1)).2.1).1
  calc
    n ≤ lim (i+1) := hn
    _ ≤ (stage (i+1)).p^4 := h2
    _ ≤ ((stage i).p^4)^4 := Nat.pow_le_pow_left h1 _
    _ = _ := by rw [← pow_mul]

lemma full_pos : full ⊆ Set.Ioi 0 := by
  rintro a ⟨i,hi⟩
  exact ((good i).2.2.2 _ hi).1

lemma basis_of_tail {B : Set ℕ} (hb : B ⊆ full) (M : ℕ) (hM : tailSet M ⊆ B) : IsAsymptoticBasis 3 B := by
  refine ⟨hb.trans full_pos,eventually_atTop.mpr ⟨lim M+1,?_⟩⟩
  intro n hn
  obtain ⟨i,hi,hl,hu⟩ := find_window M n (by omega)
  have hm : tailSet i ⊆ B := fun a ha => hM ⟨ha.1,hi.trans ha.2⟩
  have hpos : 0 < (representations 3 (tailSet i) n).ncard := by
    have := cover i n hl hu
    have := (scale_stage i).2.1
    omega
  exact ((Set.ncard_pos (repr_fin _ _)).mp hpos).mono (repr_mono hm n)

lemma full_log (c : ℝ) (hc : 0 < c) : ∀ᶠ n : ℕ in atTop,
    c * Real.log (n : ℝ) ≤ ((representations 3 full n).ncard : ℝ) := by
  obtain ⟨M,hM⟩ := logarithm c hc
  refine eventually_atTop.mpr ⟨lim M+1,?_⟩
  intro n hn
  obtain ⟨i,hi,hl,hu⟩ := find_window M n (by omega)
  have hp : M ≤ (stage i).p := hi.trans ((Nat.le_succ i).trans ((cut_lower i).trans (scale_stage i).1.le))
  have hp' := (scale_stage i).2.1
  have h := hM _ hp (by omega) n (by omega) (pow_window i n hu)
  have hC := (cover i n hl hu).trans (Set.ncard_le_ncard (repr_mono (fun _ h => h.1) n) (repr_fin full n))
  exact h.trans (by exact_mod_cast hC)

lemma tail_of_basis {B : Set ℕ} (hB : IsAsymptoticBasis 3 B) (hs : B ⊆ full) :
    ∃ M, tailSet M ⊆ B := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp hB.2
  refine ⟨M+1,?_⟩
  intro x hx
  have hx' : M+1 ≤ x := hx.2
  let i := x-1
  have hxi : i+1 = x := by dsimp [i]; omega
  have hxcut : x ≤ (stage i).cut := hxi ▸ cut_lower i
  have hxf : (stage i).f i = x := by
    unfold State.f
    rw [if_pos, hxi]
    exact hxi.symm ▸ full_cut i x hx.1 hxcut
  obtain ⟨l,hl⟩ := hM (stage (i+1)).cut (by have := cut_lower (i+1); omega)
  have hf := crit i l (repr_mono hs _ hl)
  rw [hxf] at hf
  exact hl.2.2.1 x hf

end Counter870

open Counter870 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_erdos_870.main) := by
  intro h
  obtain ⟨c,hc,h⟩ := h 3 (by omega)
  have hA : IsAsymptoticBasis 3 full := basis_of_tail (fun _ h => h) 0 (fun _ h => h.1)
  obtain ⟨B,hB,hmin⟩ := h full (basis_from_lists hA) (by simpa only [count_bridge] using full_log c hc)
  obtain ⟨M,hM⟩ := tail_of_basis (basis_to_lists hmin.1 (hB.trans full_pos)) hB
  let a := (stage M).spare
  have ha : a ∈ B := hM ⟨⟨M,(good M).2.2.1⟩, (Nat.le_succ M).trans (good M).2.1⟩
  have hsub : B \ {a} ⊆ B := Set.sdiff_subset
  have htail : tailSet (max M (a+1)) ⊆ B \ {a} := by
    intro x hx
    have hx' : max M (a+1) ≤ x := hx.2
    exact ⟨hM ⟨hx.1,by change M ≤ x; omega⟩,by change x ≠ a; omega⟩
  exact hmin.2 a ha (basis_from_lists (basis_of_tail (hsub.trans hB) _ htail))
