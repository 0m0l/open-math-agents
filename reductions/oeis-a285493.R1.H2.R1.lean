import OMAReductions.R_oeis_a285493_R1

-- Reduction oeis-a285493.R1.H2.R1 of step oeis-a285493.R1.H2
-- Credit: @billylubanski

namespace OMA.R_oeis_a285493_R1_H2_R1

open OMA.S_oeis_a285493

/-! For the least unused v, C t n says that a pair-sum collision already
   forbids v at n using only the first t terms. Track the first unmarked
   row after the prefix. Consider two successive advances at b and s.
   The first advance skips c and stops at g. At s the hole g is filled.
   We ask only for an upper bound on the length of the newly covered
   interval starting at g, compared to the wait s-b. Points past s
   play no part in the test. The new collision either needs a difference
   at lag g-s in the old prefix, or a single doubling equality. -/

/-- Strict repair. The new term uses an earlier arm r at lag r-j = g-s.
    Eventually this type of advance must be shorter than the wait. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, Spec a → ∀ v : ℕ, 0 < v →
  let C := fun t n : ℕ => ∃ j r u : ℕ, 0 < j ∧ j < r ∧ r ≤ u ∧ u ≤ t ∧
    n + j = r + u ∧ v + a j = a r + a u
  ∃ B : ℕ, ∀ b s g : ℕ, B ≤ b → b < s → s < g →
    (∀ u : ℕ, 0 < u → u < v → ∃ i, 0 < i ∧ i < b ∧ a i = u) →
    (∀ i, 0 < i → i ≤ s → a i ≠ v) →
    (∃ c, b < c ∧ c < g ∧ ¬ C (b-1) c) →
    (∀ n, b < n → n < g → C b n) → ¬ C (s-1) g →
    (∃ j r, 0 < j ∧ j < r ∧ r < s ∧ g + j = r + s ∧ v + a j = a r + a s) →
    ∃ n, g < n ∧ n < g + (s-b) ∧ ¬ C s n

/-- Doubled repair. The parent is forced to be 2*s-g and the shifted
    height there must be twice that at s. Bound these advances separately. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, Spec a → ∀ v : ℕ, 0 < v →
  let C := fun t n : ℕ => ∃ j r u : ℕ, 0 < j ∧ j < r ∧ r ≤ u ∧ u ≤ t ∧
    n + j = r + u ∧ v + a j = a r + a u
  ∃ B : ℕ, ∀ b s g : ℕ, B ≤ b → b < s → s < g →
    (∀ u : ℕ, 0 < u → u < v → ∃ i, 0 < i ∧ i < b ∧ a i = u) →
    (∀ i, 0 < i → i ≤ s → a i ≠ v) →
    (∃ c, b < c ∧ c < g ∧ ¬ C (b-1) c) →
    (∀ n, b < n → n < g → C b n) → ¬ C (s-1) g →
    (∃ j, 0 < j ∧ j < s ∧ g + j = s + s ∧ v + a j = a s + a s) →
    ∃ n, g < n ∧ n < g + (s-b) ∧ ¬ C s n

/-- In a run of covered rows, a first hole g at b must eventually be filled.
    The new first hole h is strictly later. -/
theorem advance (C : ℕ → ℕ → Prop)
    (mono : ∀ t u n, t ≤ u → C t n → C u n)
    (T : ℕ) (cover : ∀ n, T < n → C (n-1) n)
    (hole : ∀ t, ∃ g, t < g ∧ ¬ C t g ∧ ∀ n, t < n → n < g → C t n)
    (b g : ℕ) (hb : T ≤ b) (hg : b < g) (free : ¬ C b g)
    (before : ∀ n, b < n → n < g → C b n) :
    ∃ s h, b < s ∧ s < g ∧ ¬ C (s-1) g ∧ C s g ∧ g < h ∧
      ¬ C s h ∧ ∀ n, s < n → n < h → C s n := by
  classical
  have ex : ∃ t, C t g := ⟨g-1, cover g (by omega)⟩
  let s := Nat.find ex
  have hs : C s g := Nat.find_spec ex
  have hbs : b < s := lt_of_not_ge (fun le => free (mono s b g le hs))
  have hsg : s ≤ g-1 := Nat.find_min' ex (cover g (by omega))
  have prev : ¬ C (s-1) g := Nat.find_min ex (show s-1 < s by omega)
  obtain ⟨h,sh,hh,hbefore⟩ := hole s
  have gh : g < h := by
    by_contra! bad
    rcases bad.eq_or_lt with e | l
    · exact hh (e.symm ▸ hs)
    · exact hh (mono b s h (by omega) (before h (by omega) l))
  exact ⟨s,h,hbs,by omega,prev,hs,gh,hh,hbefore⟩

-- Prior work: William7743 on the last-position collision and escape of values.
-- Source: https://github.com/William7743/open-math-agents/blob/f3388c540e4092ca73ed8d694449b12cd869969e/research/A285493/DiagonalObstructions.lean
/-- If replacing the last value by v fails, an old unordered pair
    collides with a pair containing that last position. -/
theorem old_pair {a : ℕ → ℕ} {n v : ℕ} (hn : 1 < n) (ha : Spec a)
    (bad : ¬ Good n (Function.update a n v)) :
    ∃ j r u : ℕ, 0 < j ∧ j < r ∧ r ≤ u ∧ u ≤ n-1 ∧
      n + j = r + u ∧ v + a j = a r + a u := by
  let f := Function.update a n v
  have eq : ∀ i, i < n → f i = a i := fun _ hi => Function.update_of_ne hi.ne _ _
  have atn : f n = v := Function.update_self ..
  have last : ∀ j r u : ℕ, 0 < j → r ≤ n → u ≤ n →
      n+j = r+u → f n + f j = f r + f u →
      ¬ ((n = r ∧ j = u) ∨ (n = u ∧ j = r)) →
      ∃ k x y : ℕ, 0 < k ∧ k < x ∧ x ≤ y ∧ y ≤ n-1 ∧
        n+k = x+y ∧ v+a k = a x+a y := by
    intro j r u hj hr hu hidx hval distinct
    have h1 : r < n := by omega
    have h2 : u < n := by omega
    rw [atn, eq j (by omega), eq r h1, eq u h2] at hval
    rcases le_total r u with h | h
    · exact ⟨j,r,u,hj,by omega,h,by omega,hidx,hval⟩
    · exact ⟨j,u,r,hj,by omega,h,by omega,by omega,by omega⟩
  change ¬ Good n f at bad
  unfold Good at bad
  push Not at bad
  obtain ⟨p,q,r,u,hp,hpn,hq,hqn,hr,hrn,hu,hun,idx,val,ne⟩ := bad
  by_cases ep : p = n
  · subst p
    exact last q r u hq hrn hun idx val (by omega)
  by_cases eqn : q = n
  · subst q
    exact last p r u hp hrn hun (by omega) (by omega) (by omega)
  by_cases er : r = n
  · subst r
    exact last u p q hu hpn hqn idx.symm val.symm (by omega)
  by_cases eu : u = n
  · subst u
    exact last r p q hr hpn hqn (by omega) (by omega) (by omega)
  rw [eq p (by omega), eq q (by omega), eq r (by omega), eq u (by omega)] at val
  have h := (ha (n-1) (by omega)).2.2.1 p q r u hp (by omega) hq (by omega)
    hr (by omega) hu (by omega) idx val
  omega

theorem main : H1 → H2 → OMA.R_oeis_a285493_R1.H2 := by
  classical
  intro strict doubled a ha w hw
  change 0 < w at hw
  by_contra missing
  have omitted : ∃ v : ℕ, 0 < v ∧ ∀ i, 0 < i → a i ≠ v :=
    ⟨w,hw,fun i hi e => missing ⟨i,hi,e⟩⟩
  let v := Nat.find omitted
  have hv : 0 < v := (Nat.find_spec omitted).1
  have miss : ∀ i, 0 < i → a i ≠ v := (Nat.find_spec omitted).2
  have earlier : ∀ m : ℕ, m < v →
      ∃ K : ℕ, ∀ u : ℕ, 0 < u → u ≤ m → ∃ i, 0 < i ∧ i ≤ K ∧ a i = u := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨0,fun u hu h => by omega⟩
    | succ m ih =>
      intro hm
      obtain ⟨K,hK⟩ := ih (by omega)
      have occurs : ∃ i, 0 < i ∧ a i = m+1 := by
        by_contra e
        exact Nat.find_min omitted hm ⟨by omega,fun i hi he => e ⟨i,hi,he⟩⟩
      obtain ⟨i,hi,he⟩ := occurs
      refine ⟨K+i,?_⟩
      intro u hu le
      by_cases last : u = m+1
      · exact ⟨i,hi,by omega,he.trans last.symm⟩
      obtain ⟨j,hj,hjK,eq⟩ := hK u hu (by omega)
      exact ⟨j,hj,by omega,eq⟩
  obtain ⟨K,hK⟩ := earlier (v-1) (by omega)
  let C := fun t n : ℕ => ∃ j r u : ℕ, 0 < j ∧ j < r ∧ r ≤ u ∧ u ≤ t ∧
    n + j = r + u ∧ v + a j = a r + a u
  obtain ⟨X,hX⟩ := strict a ha v hv
  obtain ⟨Y,hY⟩ := doubled a ha v hv
  have mono : ∀ t u n, t ≤ u → C t n → C u n := by
    rintro t u n h ⟨i,j,k,h1,h2,h3,h4,h5,h6⟩
    exact ⟨i,j,k,h1,h2,h3,h4.trans h,h5,h6⟩
  have hole : ∀ t, ∃ g, t < g ∧ ¬ C t g ∧ ∀ n, t < n → n < g → C t n := by
    intro t
    have ex : ∃ g, t < g ∧ ¬ C t g := by
      refine ⟨2*t+1,by omega,?_⟩
      rintro ⟨i,j,k,h1,h2,h3,h4,h5,_⟩
      omega
    obtain ⟨h1,h2⟩ := Nat.find_spec ex
    exact ⟨_,h1,h2,fun n ht hn => by
      by_contra h
      exact Nat.find_min ex hn ⟨ht,h⟩⟩
  let T := X+Y+K+1
  have cover : ∀ n, T < n → C (n-1) n := by
    intro n hn
    have big : v < a n := by
      have pos := (ha n (by omega)).1
      have ne := miss n (by omega)
      by_contra! le
      obtain ⟨i,hi,hik,he⟩ := hK (a n) pos (by omega)
      exact (ha n (by omega)).2.1 i hi (by unfold T at hn; omega) he
    apply old_pair (by unfold T at hn; omega) ha
    exact fun good => big.not_ge ((ha n (by omega)).2.2.2 v hv
      (fun i hi _ => miss i hi) good)
  -- Minimize the distance to the next hole immediately after an advance.
  let P := fun d : ℕ => ∃ b g, T ≤ b ∧ b < g ∧ g = b+d ∧
    (∃ c, b < c ∧ c < g ∧ ¬ C (b-1) c) ∧
    ¬ C b g ∧ ∀ n, b < n → n < g → C b n
  have ex : ∃ d, P d := by
    obtain ⟨c,hc,fc,bc⟩ := hole T
    obtain ⟨b,g,hb,hbc,prev,_,hcg,fg,bg⟩ := advance C mono T cover hole T c le_rfl hc fc bc
    exact ⟨g-b,b,g,by omega,by omega,by omega,⟨c,hbc,hcg,prev⟩,fg,bg⟩
  obtain ⟨b,g,hb,hbg,dist,hc,fg,bg⟩ := Nat.find_spec ex
  obtain ⟨s,h,hbs,hsg,prev,now,gh,fh,bh⟩ := advance C mono T cover hole b g hb hbg fg bg
  have next : P (h-s) := ⟨s,h,by omega,by omega,by omega,⟨g,hsg,gh,prev⟩,fh,bh⟩
  have least := Nat.find_min' ex next
  have span : g + (s-b) ≤ h := by omega
  have leastHole : ∀ u : ℕ, 0 < u → u < v → ∃ i, 0 < i ∧ i < b ∧ a i = u := by
    intro u hu lt
    obtain ⟨i,hi,hik,eq⟩ := hK u hu (by omega)
    exact ⟨i,hi,by unfold T at hb; omega,eq⟩
  have short : ∃ n, g < n ∧ n < g+(s-b) ∧ ¬ C s n := by
    obtain ⟨j,r,u,hj,hr,ru,us,hi,he⟩ := now
    have last : u = s := by
      by_contra ne
      exact prev ⟨j,r,u,hj,hr,ru,by omega,hi,he⟩
    subst u
    rcases ru.eq_or_lt with e | lt
    · subst r
      exact hY b s g (by unfold T at hb; omega) hbs hsg leastHole (fun i hi _ => miss i hi)
        hc bg prev ⟨j,hj,hr,hi,he⟩
    · exact hX b s g (by unfold T at hb; omega) hbs hsg leastHole (fun i hi _ => miss i hi)
        hc bg prev ⟨j,r,hj,hr,lt,hi,he⟩
  obtain ⟨n,hgn,hn,free⟩ := short
  exact free (bh n (by omega) (by omega))

end OMA.R_oeis_a285493_R1_H2_R1
