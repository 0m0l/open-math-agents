import OMAStatements.S_mo_514678

/-!
# Two consecutive radii from an array of triples and a shorter path

Credit: @Qwert-ly
Source: https://mathoverflow.net/questions/514678

Work first on the magnitudes from 1 to 2m. For successive values of q
starting at m and decreasing by 3d, take rows

    2q, q-2d, q-d.

All the turns within these rows and across their boundaries have explicit
square certificates. The first label is 2m. Deleting it gives a path for
2m-1 as well, before choosing the signs and reflecting around zero.

The unconditional lemma row_packing gives a simple path using at least
a quarter of the magnitudes, or half when 3 divides m. For instance,
at 2m = 46 the four rows are 46,21,22 / 40,18,19 / 34,15,16 / 28,12,13.

For 3 dividing m, H1 asks for a path on the complement of two explicit
sets of residues, with two incoming values. These are the last two
labels of the final row. The completed path starts with 2m,m-2.
At the other sizes H2 allows different row spacings. It can also reserve
a scaled copy of a completed path at the far end. Only the first two
values of that copy are needed to test the join. The total length and
coverage force distinctness, including across the joins.

The arithmetic existence of the shorter orders remains open.
The finite range is proved here without either hypothesis.

For earlier uses of scaling in this problem see @istamenkovic in PR
281175 and @NickPlaysCrypto in PR 325182. Here a common array of rows
removes a positive fraction of the search or works together with a
scaled path, and one completion handles two consecutive radii.
-/


namespace OMA.R_mo_514678_R3

/-- For a multiple of six, two simple residue tests specify the labels
    left to order. The preceding row ends at m-3r+1 and m-3r+2.
    The rows already account for one eighth to one half of the labels. -/
def H1 : Prop := ∀ m : ℕ, 129 < m → 3 ∣ m →
  ∃ r : ℕ, m ≤ 12*r ∧ 3*r ≤ m ∧
    let t := (m:ℤ)-3*r
    let l := 2*m-3*r
    ∃ c : ℕ → ℤ, c 0 = t+1 ∧ c 1 = t+2 ∧
      (∀ x : ℤ, 1 ≤ x → x ≤ 2*(m:ℤ) →
        (x ≤ 2*t ∨ ¬ 6 ∣ x) → (x ≤ t ∨ (m:ℤ) < x ∨ 3 ∣ x) →
        ∃ i < l, c (i+2) = x) ∧
      ∀ i < l, IsSquare (c (i+1)^2 - 4*c i*c (i+2)) ∨
               IsSquare (c (i+1)^2 + 4*c i*c (i+2))

/-- At other even sizes put r rows at the start and optionally a scaled
    path at the end. Order the middle labels with two fixed boundary values on
    each side. Their number is at most three quarters of the half-path.
    For an empty final part take a = k = 0. The two terminal tests
    then reduce to squares with no restriction on the last labels. -/
def H2 : Prop := ∀ m : ℕ, 129 < m → ¬ 3 ∣ m →
  ∃ a r d k : ℕ,
    (a ∈ [0,11,12,16,18,23,32,36,64] ∨ (129 < a ∧ 3 ∣ a)) ∧
    let l := 2*m-(3*r+2*a)
    0 < r ∧ 0 < d ∧ (k = 0 ↔ a = 0) ∧ 3*r+2*a ≤ 2*m ∧ 2*l ≤ 3*m ∧
    ∃ c : ℕ → ℤ, c 0 = (m:ℤ)-3*r*d+d ∧ c 1 = (m:ℤ)-3*r*d+2*d ∧
      c (l+2) = k*(2*(a:ℤ)) ∧ c (l+3) = k*((a:ℤ)-2) ∧
      (∀ x : ℤ, 1 ≤ x → x ≤ 2*(m:ℤ) →
        (∀ i : ℕ, i < r → let q := (m:ℤ)-3*i*d;
          x ≠ 2*q ∧ x ≠ q-2*d ∧ x ≠ q-d) →
        (∀ y : ℤ, 1 ≤ y → y ≤ 2*(a:ℤ) → x ≠ k*y) → ∃ i < l, c (i+2) = x) ∧
      ∀ i < l+2, IsSquare (c (i+1)^2 - 4*c i*c (i+2)) ∨
                 IsSquare (c (i+1)^2 + 4*c i*c (i+2))


/- The two-step sign choice is Ilya Bogdanov's observation on MO 514678.
   Myungheon Lee and collaborators proposed the reflection around zero. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-514678.R1.H2.lean (via LTS Wiki)
-- Credit: @YevhenDiachenko0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-514678.R1.lean (via LTS Wiki)
-- Credit: @NOELOO6

theorem sign_path {n : ℕ} (b : ℕ → ℤ)
    (h : ∀ i, i+2 < n →
      IsSquare (b (i+1)^2 - 4*b i*b (i+2)) ∨ IsSquare (b (i+1)^2 + 4*b i*b (i+2))) :
    ∃ s : ℕ → ℤ, (∀ i, s i = b i ∨ s i = -b i) ∧
      ∀ i, i+2 < n → IsSquare (s (i+1)^2 - 4*s i*s (i+2)) := by
  classical
  induction n with
  | zero => exact ⟨b, fun _ => Or.inl rfl, fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨s,hs,ok⟩ := ih fun i hi => h i (by omega)
    have add : ∃ z : ℤ, (z = b n ∨ z = -b n) ∧
        ∀ i, i+2 = n → IsSquare (s (i+1)^2 - 4*s i*z) := by
      by_cases hn : 2 ≤ n
      · let j := n-2
        have hj : j+2 = n := by omega
        have h' := h j (by omega)
        rw [hj] at h'
        have mid : s (j+1)^2 = b (j+1)^2 := by
          rcases hs (j+1) with e|e <;> simp [e]
        rcases hs j with e|e <;> rcases h' with u|u
        · exact ⟨b n, Or.inl rfl, fun i hi => by rw [show i=j by omega,mid,e]; exact u⟩
        · exact ⟨-b n, Or.inr rfl, fun i hi => by
            rw [show i=j by omega,mid,e,mul_neg,sub_neg_eq_add]; exact u⟩
        · exact ⟨-b n, Or.inr rfl, fun i hi => by
            rw [show i=j by omega,mid,e]; simpa only [mul_neg,neg_mul,neg_neg] using u⟩
        · exact ⟨b n, Or.inl rfl, fun i hi => by
            rw [show i=j by omega,mid,e,mul_neg,neg_mul,sub_neg_eq_add]; exact u⟩
      · exact ⟨b n, Or.inl rfl, fun i hi => by omega⟩
    obtain ⟨z,hz,turn⟩ := add
    refine ⟨fun i => if i=n then z else s i, ?_, ?_⟩
    · intro i
      by_cases e : i=n
      · subst i
        simpa using hz
      · simpa [e] using hs i
    · intro i hi
      simp only [if_neg (show i+1 ≠ n by omega), if_neg (show i ≠ n by omega)]
      split_ifs with e
      · exact turn i e
      · exact ok i (by omega)

private theorem reflect_path {n : ℕ} (b : ℕ → ℤ)
    (hb : ∀ x : ℤ, 1 ≤ x → x ≤ n → ∃ i < n, b i = x)
    (ht : ∀ i, i+2 < n →
      IsSquare (b (i+1)^2 - 4*b i*b (i+2)) ∨ IsSquare (b (i+1)^2 + 4*b i*b (i+2))) :
    ∃ a : ℕ → ℤ, Set.BijOn a (Set.Icc 0 (2*n)) (Set.Icc (-(n:ℤ)) n) ∧
      ∀ i : ℕ, 0 < i → i < 2*n → IsSquare (a i^2 - 4*a (i-1)*a (i+1)) := by
  obtain ⟨s,hs,sq⟩ := sign_path b ht
  let a (i : ℕ) : ℤ := if i < n then s i else if i=n then 0 else -s (2*n-i)
  have left (i : ℕ) (h : i < n) : a i = s i := if_pos h
  have mid : a n = 0 := by simp [a]
  have right (i : ℕ) (h : n < i) : a i = -s (2*n-i) := by simp [a, show ¬i < n by omega,ne_of_gt h]
  have surj : Set.SurjOn a (Set.Icc 0 (2*n)) (Set.Icc (-(n:ℤ)) n) := by
    rintro z ⟨lo,hi⟩
    by_cases h : z = 0
    · exact ⟨n, ⟨by omega,by omega⟩, mid.trans h.symm⟩
    obtain ⟨i,hi',e⟩ := hb |z| (by have := abs_pos.mpr h; omega) (abs_le.mpr ⟨lo,hi⟩)
    have dich : s i = z ∨ -s i = z := by
      rcases le_total 0 z with hz|hz
      · rw [abs_of_nonneg hz] at e
        rcases hs i with e1|e1 <;> omega
      · rw [abs_of_nonpos hz] at e
        rcases hs i with e1|e1 <;> omega
    rcases dich with l | r
    · exact ⟨i, ⟨by omega,by omega⟩,(left i hi').trans l⟩
    · refine ⟨2*n-i,⟨by omega,by omega⟩,?_⟩
      rw [right _ (by omega),show 2*n-(2*n-i)=i by omega,r]
  have eq : a '' Set.Icc 0 (2*n) = Set.Icc (-(n:ℤ)) n := by
    symm
    apply Set.eq_of_subset_of_ncard_le surj _ ((Set.finite_Icc 0 (2*n)).image a)
    apply (Set.ncard_image_le (Set.finite_Icc 0 (2*n))).trans
    rw [Set.ncard_Icc_nat, ← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]
    omega
  have inj : Set.InjOn a (Set.Icc 0 (2*n)) := by
    refine Set.injOn_of_ncard_image_eq ?_ (Set.finite_Icc _ _)
    rw [eq, Set.ncard_Icc_nat, ← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]
    omega
  refine ⟨a, ⟨Set.mapsTo_iff_image_subset.mpr eq.subset, inj, surj⟩, ?_⟩
  intro i hi htop
  by_cases lo : i+1 < n
  · rw [left i (by omega),left (i-1) (by omega),left (i+1) lo]
    simpa only [show i-1+1=i by omega,show i-1+2=i+1 by omega] using sq (i-1) (by omega)
  by_cases pre : i+1=n
  · rw [pre,mid]; simpa using (IsSquare.sq (a i))
  by_cases ce : i=n
  · subst i
    rw [mid,left (n-1) (by omega),right (n+1) (by omega),show 2*n-(n+1)=n-1 by omega]
    exact ⟨2*s (n-1),by ring⟩
  by_cases post : i=n+1
  · rw [show i-1=n by omega,mid]; simpa using (IsSquare.sq (a i))
  rw [right i (by omega),right (i-1) (by omega),right (i+1) (by omega)]
  let j := 2*n-(i+1)
  have e1 : j+1=2*n-i := by dsimp [j]; omega
  have e2 : j+2=2*n-(i-1) := by dsimp [j]; omega
  have w := sq j (by dsimp [j]; omega)
  rw [e1,e2] at w
  convert w using 1
  dsimp [j]
  ring


/- A row with parameter q is 2q, q-2d, q-d. Consecutive rows use q-3d.
   Two entries just before a row are q+d, q+2d. All three new tests
   are identities, with witnesses 3q+2d, 4d, 3q-2d. -/
private theorem rows (r l : ℕ) (m d : ℤ) (c : ℕ → ℤ)
    (c0 : c 0 = m - 3*r*d + d) (c1 : c 1 = m - 3*r*d + 2*d)
    (ht : ∀ i < l, IsSquare (c (i+1)^2 - 4*c i*c (i+2)) ∨
                    IsSquare (c (i+1)^2 + 4*c i*c (i+2))) :
    ∃ f : ℕ → ℤ, f 0 = m+d ∧ f 1 = m+2*d ∧
      (∀ j : ℕ, j < r → let q := m-3*j*d;
        f (3*j+2) = 2*q ∧ f (3*j+3) = q-2*d ∧ f (3*j+4) = q-d) ∧
      (∀ x : ℤ, ((∀ j : ℕ, j < r → let q := m-3*j*d;
                  x ≠ 2*q ∧ x ≠ q-2*d ∧ x ≠ q-d) → ∃ i < l, c (i+2) = x) →
        ∃ i < 3*r+l, f (i+2) = x) ∧
      ∀ i < 3*r+l, IsSquare (f (i+1)^2 - 4*f i*f (i+2)) ∨
                     IsSquare (f (i+1)^2 + 4*f i*f (i+2)) := by
  induction r generalizing m with
  | zero =>
    refine ⟨c, by simpa using c0, by simpa using c1, fun j hj => by omega, ?_, ?_⟩
    · intro x h
      simpa using h (fun j hj => by omega)
    · simpa using ht
  | succ r ih =>
    obtain ⟨g,g0,g1,gs,gc,gt⟩ := ih (m-3*d)
      (by rw [c0]; push_cast; ring) (by rw [c1]; push_cast; ring)
    have e0 : g 0 = m-2*d := by rw [g0]; ring
    have e1 : g 1 = m-d := by rw [g1]; ring
    let f (i : ℕ) : ℤ := Nat.casesOn i (m+d) fun j =>
      Nat.casesOn j (m+2*d) fun k => Nat.casesOn k (2*m) g
    refine ⟨f,rfl,rfl,?_,?_,?_⟩
    · rintro (_|j) hj
      · simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero]
        exact ⟨rfl,e0,e1⟩
      · have eq : m-3*((j+1:ℕ):ℤ)*d = m-3*d-3*j*d := by push_cast; ring
        dsimp only
        rw [eq]
        rw [show 3*(j+1)+2 = 3*j+2+3 by omega,
            show 3*(j+1)+3 = 3*j+3+3 by omega, show 3*(j+1)+4 = 3*j+4+3 by omega]
        exact gs j (by omega)
    · intro x hx
      by_cases a : x = 2*m
      · exact ⟨0,by omega,a.symm⟩
      by_cases b : x = m-2*d
      · exact ⟨1,by omega,e0.trans b.symm⟩
      by_cases e : x = m-d
      · exact ⟨2,by omega,e1.trans e.symm⟩
      have old : ∃ i < 3*r+l, g (i+2) = x := by
        apply gc
        intro miss
        apply hx
        rintro (_|j) hj
        · simpa using And.intro a (And.intro b e)
        · have eq : m-3*((j+1:ℕ):ℤ)*d = m-3*d-3*j*d := by push_cast; ring
          dsimp only
          rw [eq]
          exact miss j (by omega)
      obtain ⟨i,hi,hit⟩ := old
      exact ⟨i+3,by omega,hit⟩
    · rintro (_|(_|(_|i))) hi
      · right
        change IsSquare ((m+2*d)^2+4*(m+d)*(2*m))
        exact ⟨3*m+2*d,by ring⟩
      · left
        change IsSquare ((2*m)^2-4*(m+2*d)*g 0)
        rw [e0]
        exact ⟨4*d,by ring⟩
      · right
        change IsSquare ((g 0)^2+4*(2*m)*g 1)
        rw [e0,e1]
        exact ⟨3*m-2*d,by ring⟩
      · exact gt i (by omega)

/-- Attach a smaller path at two prescribed entries. Only the order
    of its first two values is used. Scaling preserves every turn. -/
private theorem append_copy (l a : ℕ) (k : ℤ) (c b : ℕ → ℤ)
    (ports : c (l+2) = k*b 0 ∧ c (l+3) = k*b 1)
    (ct : ∀ i < l+2, IsSquare (c (i+1)^2 - 4*c i*c (i+2)) ∨
                       IsSquare (c (i+1)^2 + 4*c i*c (i+2)))
    (bt : ∀ i, i+2 < a → IsSquare (b (i+1)^2 - 4*b i*b (i+2)) ∨
                          IsSquare (b (i+1)^2 + 4*b i*b (i+2))) :
    ∃ f : ℕ → ℤ, f 0 = c 0 ∧ f 1 = c 1 ∧
      (∀ i < l, f (i+2) = c (i+2)) ∧
      (∀ i < a, f (l+i+2) = k*b i) ∧
      ∀ i < l+a, IsSquare (f (i+1)^2 - 4*f i*f (i+2)) ∨
                   IsSquare (f (i+1)^2 + 4*f i*f (i+2)) := by
  let f (i : ℕ) := if i < l+2 then c i else k*b (i-(l+2))
  have tail (i : ℕ) (h : l+2 ≤ i) : f i = k*b (i-(l+2)) := if_neg (by omega)
  have early (i : ℕ) (h : i < l+4) : f i = c i := by
    by_cases hi : i < l+2
    · exact if_pos hi
    rw [tail i (by omega)]
    rcases (show i = l+2 ∨ i = l+3 by omega) with rfl | rfl
    · rw [Nat.sub_self,ports.1]
    · rw [show l+3-(l+2)=1 by omega,ports.2]
  refine ⟨f,early 0 (by omega),early 1 (by omega),fun i h => early _ (by omega),?_,?_⟩
  · intro i hi
    rw [tail _ (by omega),show l+i+2-(l+2) = i by omega]
  · intro i hi
    by_cases h : i < l+2
    · rw [early i (by omega),early (i+1) (by omega),early (i+2) (by omega)]
      exact ct i h
    let j := i-(l+2)
    rw [tail i (by omega),tail (i+1) (by omega),tail (i+2) (by omega),
        show i+1-(l+2)=j+1 by omega,show i+2-(l+2)=j+2 by omega]
    change IsSquare ((k*b (j+1))^2 - 4*(k*b j)*(k*b (j+2))) ∨
           IsSquare ((k*b (j+1))^2 + 4*(k*b j)*(k*b (j+2)))
    rcases bt j (by omega) with ⟨z,hz⟩ | ⟨z,hz⟩
    · left
      refine ⟨k*z,?_⟩
      linear_combination k^2 * hz
    · right
      refine ⟨k*z,?_⟩
      linear_combination k^2 * hz


/-- An unconditional fragment for every even size at least six. One can
    always take r = ⌈m/6⌉, placing at least a quarter of the labels.
    If 3 divides m one can take r = m/3, placing exactly half. -/
theorem row_packing (m r : ℕ) (hr : 0 < r) (hu : 3*r ≤ m)
    (hsep : 6*r ≤ m+5 ∨ 3 ∣ m) :
    ∃ p : ℕ → ℤ, p 0 = 2*(m:ℤ) ∧ p 1 = (m:ℤ)-2 ∧
      Set.MapsTo p (Set.Iio (3*r)) (Set.Icc 1 (2*(m:ℤ))) ∧
      Set.InjOn p (Set.Iio (3*r)) ∧
      ∀ i, i+2 < 3*r → IsSquare (p (i+1)^2 - 4*p i*p (i+2)) ∨
                         IsSquare (p (i+1)^2 + 4*p i*p (i+2)) := by
  obtain ⟨f,_,_,vals,_,turns⟩ := rows r 0 m 1 (fun i => (m:ℤ)-3*r+i+1)
    (by push_cast; ring) (by push_cast; ring) (by intro i hi; omega)
  simp only [mul_one] at vals
  let p := fun i => f (i+2)
  have loc (i : ℕ) (hi : i < 3*r) :
      ∃ j : ℕ, j < r ∧
        ((i = 3*j ∧ p i = 2*((m:ℤ)-3*j)) ∨
         (i = 3*j+1 ∧ p i = (m:ℤ)-3*j-2) ∨ (i = 3*j+2 ∧ p i = (m:ℤ)-3*j-1)) := by
    obtain ⟨a,b,c⟩ := vals (i/3) (by omega)
    let j := i/3
    refine ⟨j, by dsimp [j]; omega, ?_⟩
    rcases (show i = 3*j ∨ i = 3*j+1 ∨ i = 3*j+2 by dsimp [j]; omega) with e|e|e
    · exact Or.inl ⟨e,(congrArg p e).trans a⟩
    · exact Or.inr (Or.inl ⟨e,(congrArg p e).trans b⟩)
    · exact Or.inr (Or.inr ⟨e,(congrArg p e).trans c⟩)
  have head := vals 0 hr
  simp only [Nat.cast_zero, mul_zero, sub_zero] at head
  refine ⟨p,head.1,head.2.1,?_,?_,fun i hi => turns (i+2) hi⟩
  · intro i hi
    obtain ⟨j,hj,hj'⟩ := loc i hi
    exact ⟨by omega,by omega⟩
  · intro i hi j hj eq
    obtain ⟨a,ha,ea⟩ := loc i hi
    obtain ⟨b,hb,eb⟩ := loc j hj
    omega


/- Check a proposed half-path in one traversal. Each block holds a label
   and a witness for the turn ending there. Bit zero is set initially.
   Seeing all the other bits suffices because the length is fixed. -/
private theorem unpack (n w : ℕ)
    (cert : (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool)
      (fun _ _ _ seen => seen == 2^(n+1)-1)
      (fun _ f code a b seen =>
        let c := code % 512
        let t := (code / 512) % 1024
        (decide (0 < c) && (a == 0 || b*b == t*t+4*a*c || t*t == b*b+4*a*c)) &&
          f (code / 524288) b c (seen ||| 2^c))
      n w 0 0 1) = true) :
    ∃ b : ℕ → ℤ, (2 ≤ n → b 0 = ((w%512 : ℕ):ℤ) ∧ b 1 = ((w/524288%512 : ℕ):ℤ)) ∧
      (∀ x : ℤ, 1 ≤ x → x ≤ n → ∃ i < n, b i = x) ∧
      ∀ i, i+2 < n → IsSquare (b (i+1)^2 - 4*b i*b (i+2)) ∨
                     IsSquare (b (i+1)^2 + 4*b i*b (i+2)) := by
  let check : ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool)
      (fun _ _ _ seen => seen == 2^(n+1)-1)
      (fun _ f code a b seen =>
        let c := code % 512
        let t := (code / 512) % 1024
        (decide (0 < c) && (a == 0 || b*b == t*t+4*a*c || t*t == b*b+4*a*c)) &&
          f (code / 524288) b c (seen ||| 2^c))
  have sound (k code a b seen : ℕ) (h : check k code a b seen = true) :
      ∃ f : ℕ → ℕ, f 0 = a ∧ f 1 = b ∧
        (0 < k → f 2 = code%512) ∧ (1 < k → f 3 = code/524288%512) ∧
        (∀ i < k, 0 < f (i+2)) ∧
        (∀ i < k, f i ≠ 0 →
          IsSquare ((f (i+1):ℤ)^2 - 4*f i*f (i+2)) ∨
          IsSquare ((f (i+1):ℤ)^2 + 4*f i*f (i+2))) ∧
        (∀ x : ℕ, x ≤ n → seen.testBit x = true ∨ ∃ i < k, f (i+2) = x) := by
    induction k generalizing code a b seen with
    | zero =>
      change (seen == 2^(n+1)-1) = true at h
      refine ⟨fun i => if i=0 then a else b, rfl, rfl, fun h => by omega, fun h => by omega, ?_, ?_, ?_⟩
      · intros; omega
      · intros; omega
      · intro x hx
        left
        rw [beq_iff_eq.mp h,Nat.testBit_two_pow_sub_one]
        exact decide_eq_true (by omega)
    | succ k ih =>
      let c := code % 512
      let t := code / 512 % 1024
      change ((decide (0 < c) && (a == 0 || b*b == t*t+4*a*c || t*t == b*b+4*a*c)) &&
        check k (code/524288) b c (seen ||| 2^c)) = true at h
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨⟨hc,turn⟩,rest⟩ := h
      obtain ⟨g,g0,g1,g2,_,pos,valid,cover⟩ := ih _ _ _ _ rest
      refine ⟨fun i => Nat.casesOn i a g, rfl, g0, fun _ => g1, fun h => g2 (by omega), ?_, ?_, ?_⟩
      · rintro (_|i) hi
        · change 0 < g 1
          exact g1.symm ▸ hc
        · exact pos i (by omega)
      · rintro (_|i) hi ha
        · change IsSquare ((g 0:ℤ)^2 - 4*a*g 1) ∨ IsSquare ((g 0:ℤ)^2 + 4*a*g 1)
          rw [g0,g1]
          rcases turn with (e|e)|e
          · exact (ha e).elim
          · left
            refine ⟨(t:ℤ),?_⟩
            have he : (b:ℤ)*b = (t:ℤ)*t + 4*a*c := by exact_mod_cast e
            linear_combination he
          · right
            refine ⟨(t:ℤ),?_⟩
            have he : (t:ℤ)*t = (b:ℤ)*b + 4*a*c := by exact_mod_cast e
            linear_combination -he
        · exact valid i (by omega) ha
      · intro x hx
        rcases cover x hx with old|⟨i, hi, hit⟩
        · rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at old
          rcases old with seen|he
          · exact Or.inl seen
          · exact Or.inr ⟨0, Nat.succ_pos _, show g 1 = x by omega⟩
        · exact Or.inr ⟨i+1, Nat.succ_lt_succ hi, hit⟩
  obtain ⟨f,_,_,g2,g3,pos,turns,cover⟩ := sound n w 0 0 1 cert
  refine ⟨fun i => f (i+2), ?_, ?_, ?_⟩
  · intro hn
    exact ⟨congrArg Nat.cast (g2 (by omega)),congrArg Nat.cast (g3 (by omega))⟩
  · intro x hx xn
    rcases cover x.toNat (by omega) with bad|⟨i, hi, hit⟩
    · change ((2:ℕ)^0).testBit x.toNat = true at bad
      rw [Nat.testBit_two_pow,decide_eq_true_eq] at bad
      omega
    · exact ⟨i, hi, by change (f (i+2):ℤ) = x; omega⟩
  · intro i hi
    exact turns (i+2) hi (pos i (by omega)).ne'


private theorem packed (n w : ℕ)
    (cert : (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool)
      (fun _ _ _ seen => seen == 2^(n+1)-1)
      (fun _ f code a b seen =>
        let c := code % 512
        let t := (code / 512) % 1024
        (decide (0 < c) && (a == 0 || b*b == t*t+4*a*c || t*t == b*b+4*a*c)) &&
          f (code / 524288) b c (seen ||| 2^c))
      n w 0 0 1) = true) :
    ∃ a : ℕ → ℤ, Set.BijOn a (Set.Icc 0 (2*n)) (Set.Icc (-(n:ℤ)) n) ∧
      ∀ i : ℕ, 0 < i → i < 2*n → IsSquare (a i^2 - 4*a (i-1)*a (i+1)) := by
  obtain ⟨b,_,cover,turns⟩ := unpack n w cert
  exact reflect_path b cover turns

private theorem attach_rows (m r d l : ℕ) (hr : 0 < r) (hlen : 3*r+l = 2*m)
    (c : ℕ → ℤ) (h0 : c 0 = (m:ℤ)-3*r*d+d) (h1 : c 1 = (m:ℤ)-3*r*d+2*d)
    (hc : ∀ x : ℤ, 1 ≤ x → x ≤ 2*(m:ℤ) →
      (∀ j : ℕ, j < r → let q := (m:ℤ)-3*j*d;
        x ≠ 2*q ∧ x ≠ q-2*d ∧ x ≠ q-d) → ∃ i < l, c (i+2) = x)
    (ht : ∀ i < l, IsSquare (c (i+1)^2 - 4*c i*c (i+2)) ∨
                    IsSquare (c (i+1)^2 + 4*c i*c (i+2))) :
    ∃ b : ℕ → ℤ, b 0 = 2*(m:ℤ) ∧ b 1 = (m:ℤ)-2*d ∧
      (∀ x : ℤ, 1 ≤ x → x ≤ 2*(m:ℤ) → ∃ i < 2*m, b i = x) ∧
      ∀ i, i+2 < 2*m → IsSquare (b (i+1)^2 - 4*b i*b (i+2)) ∨
                         IsSquare (b (i+1)^2 + 4*b i*b (i+2)) := by
  obtain ⟨f,_,_,head,cover,turns⟩ := rows r l m d c h0 h1 ht
  have h := head 0 hr
  simp only [Nat.cast_zero,mul_zero,zero_mul,sub_zero] at h
  rw [hlen] at cover turns
  exact ⟨fun i => f (i+2),h.1,h.2.1,
    fun x hx hx' => cover x (hc x hx hx'),fun i hi => turns (i+2) hi⟩


/-- At m divisible by three, the high column runs through the last r
    multiples of six. The low columns run through the labels above
    m-3r and at most m which are not multiples of three. -/
theorem outside_rows (m r : ℕ) (hm : 3 ∣ m) (x : ℤ) (hx : x ≤ 2*(m:ℤ)) :
    (∀ i : ℕ, i < r → let q := (m:ℤ)-3*i;
      x ≠ 2*q ∧ x ≠ q-2 ∧ x ≠ q-1) ↔
    (x ≤ 2*((m:ℤ)-3*r) ∨ ¬ 6 ∣ x) ∧
    (x ≤ (m:ℤ)-3*r ∨ (m:ℤ) < x ∨ 3 ∣ x) := by
  constructor
  · intro h
    constructor
    · by_contra! bad
      let i := ((2*(m:ℤ)-x)/6).toNat
      have hi : i < r := by dsimp [i]; omega
      have h' := (h i hi).1
      dsimp [i] at h'
      omega
    · by_contra! bad
      let i := (((m:ℤ)-x)/3).toNat
      have hi : i < r := by dsimp [i]; omega
      have h' := (h i hi).2
      dsimp [i] at h'
      omega
  · intro h i hi
    dsimp only
    omega


/- The 24 and 36 examples check the residue tests and use attach_rows
   directly. In the second, the first six labels are 36,16,17,30,13,14. -/

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem anchor_24 :
    let a : ℕ := 12
    ∃ b : ℕ → ℤ, b 0 = 2*(a:ℤ) ∧ b 1 = (a:ℤ)-2 ∧
      (∀ x : ℤ, 1 ≤ x → x ≤ 2*(a:ℤ) → ∃ i < 2*a, b i = x) ∧
      ∀ i, i+2 < 2*a → IsSquare (b (i+1)^2 - 4*b i*b (i+2)) ∨
                         IsSquare (b (i+1)^2 + 4*b i*b (i+2)) := by
  let c : ℕ → ℤ := fun i => ([10, 11, 6, 17, 23, 22, 1, 5, 14, 19, 3, 16, 12, 4, 21, 20, 9, 18, 7, 8, 15, 2, 13] : List ℤ).getD i 0
  let w : ℕ → ℤ := fun i => ([19, 28, 29, 45, 24, 21, 9, 24, 23, 35, 20, 20, 32, 11, 34, 39, 24, 25, 22, 17, 28] : List ℤ).getD i 0
  have cover : ∀ j : Fin 24, let x := (j.val:ℤ)+1;
      (x ≤ 18 ∨ ¬ 6 ∣ x) → (x ≤ 9 ∨ 12 < x ∨ 3 ∣ x) →
      ∃ i : Fin 21, c (i.val+2) = x := by
    unfold c
    decide +kernel
  have turn : ∀ j : Fin 21, let i := j.val;
      c (i+1)^2 - 4*c i*c (i+2) = w i*w i ∨
      c (i+1)^2 + 4*c i*c (i+2) = w i*w i := by
    unfold c w
    decide +kernel
  apply attach_rows 12 1 1 21 (by decide) (by decide) c (by decide +kernel) (by decide +kernel)
  · intro x hx hu miss
    simp only [Nat.cast_one, mul_one] at miss
    obtain ⟨h₁,h₂⟩ := (outside_rows 12 1 (by decide) x hu).mp miss
    let j : Fin 24 := ⟨(x-1).toNat,by omega⟩
    have eq : (j.val:ℤ)+1 = x := by dsimp [j]; omega
    have h := cover j
    dsimp only at h
    rw [eq] at h
    obtain ⟨i,hi⟩ := h (by omega) (by omega)
    exact ⟨i.val,i.isLt,hi⟩
  · intro i hi
    rcases turn ⟨i,hi⟩ with e|e
    · exact Or.inl ⟨w i,e⟩
    · exact Or.inr ⟨w i,e⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem anchor_32 :
    let a : ℕ := 16
    ∃ b : ℕ → ℤ, b 0 = 2*(a:ℤ) ∧ b 1 = (a:ℤ)-2 ∧
      (∀ x : ℤ, 1 ≤ x → x ≤ 2*(a:ℤ) → ∃ i < 2*a, b i = x) ∧
      ∀ i, i+2 < 2*a → IsSquare (b (i+1)^2 - 4*b i*b (i+2)) ∨
                         IsSquare (b (i+1)^2 + 4*b i*b (i+2)) := by
  obtain ⟨b,head,bc,bt⟩ := unpack 32 0x14341a87c20048661600c1e0f06c1f06012070c02600828250e8441500c100f8341c0283e120a02e0f818060886a1c0501616060000206e140c832020780e08002020340609004000700020 (by decide +kernel)
  obtain ⟨b0,b1⟩ := head (by decide)
  refine ⟨b,?_,?_,?_,bt⟩
  · rw [b0]; decide +kernel
  · rw [b1]; decide +kernel
  · exact fun x hx hu => bc x hx (by change x ≤ 2*((16 : ℕ):ℤ) at hu; omega)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem anchor_36 :
    let a : ℕ := 18
    ∃ b : ℕ → ℤ, b 0 = 2*(a:ℤ) ∧ b 1 = (a:ℤ)-2 ∧
      (∀ x : ℤ, 1 ≤ x → x ≤ 2*(a:ℤ) → ∃ i < 2*a, b i = x) ∧
      ∀ i, i+2 < 2*a → IsSquare (b (i+1)^2 - 4*b i*b (i+2)) ∨
                         IsSquare (b (i+1)^2 + 4*b i*b (i+2)) := by
  let c : ℕ → ℤ := fun i => ([13, 14, 1, 3, 28, 31, 6, 25, 4, 29, 7, 22, 15, 27, 12, 20, 32, 11, 21, 2, 19, 33, 10, 23, 5, 18, 9, 35, 34, 8, 26, 24] : List ℤ).getD i 0
  let w : ℕ → ℤ := fun i => ([12, 13, 11, 34, 17, 56, 23, 54, 27, 51, 8, 51, 3, 48, 44, 12, 53, 23, 40, 25, 43, 56, 27, 41, 12, 51, 1, 6, 60, 38] : List ℤ).getD i 0
  have cover : ∀ j : Fin 36, let x := (j.val:ℤ)+1;
      (x ≤ 24 ∨ ¬ 6 ∣ x) → (x ≤ 12 ∨ 18 < x ∨ 3 ∣ x) →
      ∃ i : Fin 30, c (i.val+2) = x := by
    unfold c
    decide +kernel
  have turn : ∀ j : Fin 30, let i := j.val;
      c (i+1)^2 - 4*c i*c (i+2) = w i*w i ∨
      c (i+1)^2 + 4*c i*c (i+2) = w i*w i := by
    unfold c w
    decide +kernel
  apply attach_rows 18 2 1 30 (by decide) (by decide) c (by decide +kernel) (by decide +kernel)
  · intro x hx hu miss
    simp only [Nat.cast_one, mul_one] at miss
    obtain ⟨h₁,h₂⟩ := (outside_rows 18 2 (by decide) x hu).mp miss
    let j : Fin 36 := ⟨(x-1).toNat,by omega⟩
    have eq : (j.val:ℤ)+1 = x := by dsimp [j]; omega
    have h := cover j
    dsimp only at h
    rw [eq] at h
    obtain ⟨i,hi⟩ := h (by omega) (by omega)
    exact ⟨i.val,i.isLt,hi⟩
  · intro i hi
    rcases turn ⟨i,hi⟩ with e|e
    · exact Or.inl ⟨w i,e⟩
    · exact Or.inr ⟨w i,e⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem anchor_64 :
    let a : ℕ := 32
    ∃ b : ℕ → ℤ, b 0 = 2*(a:ℤ) ∧ b 1 = (a:ℤ)-2 ∧
      (∀ x : ℤ, 1 ≤ x → x ≤ 2*(a:ℤ) → ∃ i < 2*a, b i = x) ∧
      ∀ i, i+2 < 2*a → IsSquare (b (i+1)^2 - 4*b i*b (i+2)) ∨
                         IsSquare (b (i+1)^2 + 4*b i*b (i+2)) := by
  obtain ⟨b,head,bc,bt⟩ := unpack 64 0x1c06e1e808611c8b83b11c34190845413014081b45c298fc4215872140e82e2e088460c0c83a0e8202f8a8500c816321844e1701c531e0b235108220a890651686c0b1d4701d8146e1e86e0c1bc6215034541f09c2807c2c2188c28018c02016860168d80c0d82606034021603c2b070981d07424258bc0a098821c08c122709427020b82907414380cc50160a6340ec2a2f07c000f00040 (by decide +kernel)
  obtain ⟨b0,b1⟩ := head (by decide)
  refine ⟨b,?_,?_,?_,bt⟩
  · rw [b0]; decide +kernel
  · rw [b1]; decide +kernel
  · exact fun x hx hu => bc x hx (by change x ≤ 2*((32 : ℕ):ℤ) at hu; omega)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem anchor_72 :
    let a : ℕ := 36
    ∃ b : ℕ → ℤ, b 0 = 2*(a:ℤ) ∧ b 1 = (a:ℤ)-2 ∧
      (∀ x : ℤ, 1 ≤ x → x ≤ 2*(a:ℤ) → ∃ i < 2*a, b i = x) ∧
      ∀ i, i+2 < 2*a → IsSquare (b (i+1)^2 - 4*b i*b (i+2)) ∨
                         IsSquare (b (i+1)^2 + 4*b i*b (i+2)) := by
  obtain ⟨b,head,bc,bt⟩ := unpack 72 0x501a0c8180a0389e1807022358f802168a8260d8103a8b84f0c9044709418250ec071603a0f000022683869189083f02048021003b0e03a031203e058282b1486427060042404068140f038168603a8d84e0d8923c1082e2685079158d03318c8c2a07404100da341542a1e0dc73190700522484208f46e1c876041006a218a830058861a1a04a358784c218863a0d4121704c8922056211c0820c84874178521619c8a3508c001100048 (by decide +kernel)
  obtain ⟨b0,b1⟩ := head (by decide)
  refine ⟨b,?_,?_,?_,bt⟩
  · rw [b0]; decide +kernel
  · rw [b1]; decide +kernel
  · exact fun x hx hu => bc x hx (by change x ≤ 2*((36 : ℕ):ℤ) at hu; omega)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem anchor_128 :
    let a : ℕ := 64
    ∃ b : ℕ → ℤ, b 0 = 2*(a:ℤ) ∧ b 1 = (a:ℤ)-2 ∧
      (∀ x : ℤ, 1 ≤ x → x ≤ 2*(a:ℤ) → ∃ i < 2*a, b i = x) ∧
      ∀ i, i+2 < 2*a → IsSquare (b (i+1)^2 - 4*b i*b (i+2)) ∨
                         IsSquare (b (i+1)^2 + 4*b i*b (i+2)) := by
  obtain ⟨b,head,bc,bt⟩ := unpack 128 0x2d4fc6e9fc681095a5e07c1e2313cb92c0ca092b0c21a858b62582a20200d620958190a8640b1300c630e0d137134792b084110a0a9350883f0fc74158142c0898e4e2047a6c1cc7307128651946c4b8bc28129ca723389a321983634026020ec0e4a09c0b231606d064543790c300b9002c1540811974a02c84a123048e2c0ccd13d11e23340ae04170ad320461b2e09224898b03794a2e01482781f4841e1986c0c4303c97c70228f21a094567c1ecd0281a0700d0c0481302c041304402ca8360ec1f051403116048429f0881a86a1e320a6298889e3a9283223860159886b1b858032a0682a100cf3a01219350b66f94894349b27616c266d18c810a1e2771083e379e042288860c1d01a06968b1338201d1dc943c8b49a1498248234e247154470e02c390fc2021004001f00080 (by decide +kernel)
  obtain ⟨b0,b1⟩ := head (by decide)
  refine ⟨b,?_,?_,?_,bt⟩
  · rw [b0]; decide +kernel
  · rw [b1]; decide +kernel
  · exact fun x hx hu => bc x hx (by change x ≤ 2*((64 : ℕ):ℤ) at hu; omega)

/- The 22 and 46 examples start with two and four rows respectively,
   with no scaled suffix. They can themselves serve as suffixes. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem anchor_22 :
    let a : ℕ := 11
    ∃ b : ℕ → ℤ, b 0 = 2*(a:ℤ) ∧ b 1 = (a:ℤ)-2 ∧
      (∀ x : ℤ, 1 ≤ x → x ≤ 2*(a:ℤ) → ∃ i < 2*a, b i = x) ∧
      ∀ i, i+2 < 2*a → IsSquare (b (i+1)^2 - 4*b i*b (i+2)) ∨
                         IsSquare (b (i+1)^2 + 4*b i*b (i+2)) := by
  obtain ⟨b,head,bc,bt⟩ := unpack 22 0x1905820030841c0081414098221202802068100b0a84011044040e03c1c040400c06c2809834160380806068200f828000480016 (by decide +kernel)
  obtain ⟨b0,b1⟩ := head (by decide)
  refine ⟨b,?_,?_,?_,bt⟩
  · rw [b0]; decide +kernel
  · rw [b1]; decide +kernel
  · exact fun x hx hu => bc x hx (by change x ≤ 2*((11 : ℕ):ℤ) at hu; omega)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem anchor_46 :
    let a : ℕ := 23
    ∃ b : ℕ → ℤ, b 0 = 2*(a:ℤ) ∧ b 1 = (a:ℤ)-2 ∧
      (∀ x : ℤ, 1 ≤ x → x ≤ 2*(a:ℤ) → ∃ i < 2*a, b i = x) ∧
      ∀ i, i+2 < 2*a → IsSquare (b (i+1)^2 - 4*b i*b (i+2)) ∨
                         IsSquare (b (i+1)^2 + 4*b i*b (i+2)) := by
  obtain ⟨b,head,bc,bt⟩ := unpack 46 0x58118a6261105a22080110a0982103414160ac4715040010a43c1c07c130307a19078161f8900f048881b06c1c208a40a0882e180240e0e0142301016271084a01820200e8621a004061805c3016026040a01a020302c0e062100101e1a8883a09808120f85021858000a8002e (by decide +kernel)
  obtain ⟨b0,b1⟩ := head (by decide)
  refine ⟨b,?_,?_,?_,bt⟩
  · rw [b0]; decide +kernel
  · rw [b1]; decide +kernel
  · exact fun x hx hu => bc x hx (by change x ≤ 2*((23 : ℕ):ℤ) at hu; omega)

private theorem big_anchor (h : H1) (m : ℕ) (hm : 129 < m) (hd : 3 ∣ m) :
    ∃ b : ℕ → ℤ, b 0 = 2*(m:ℤ) ∧ b 1 = (m:ℤ)-2 ∧
      (∀ x : ℤ, 1 ≤ x → x ≤ 2*(m:ℤ) → ∃ i < 2*m, b i = x) ∧
      ∀ i, i+2 < 2*m → IsSquare (b (i+1)^2 - 4*b i*b (i+2)) ∨
                         IsSquare (b (i+1)^2 + 4*b i*b (i+2)) := by
  obtain ⟨r,hl,hu,c,c0,c1,hc,ht⟩ := h m hm hd
  have hh := attach_rows m r 1 (2*m-3*r) (by omega) (by omega) c
  simp only [Nat.cast_one,mul_one] at hh
  refine hh c0 c1 ?_ ht
  intro x hx hx' miss
  obtain ⟨h₁,h₂⟩ := (outside_rows m r hd x hx').mp miss
  exact hc x hx hx' h₁ h₂

private theorem all_anchors (h : H1) (a : ℕ)
    (ha : a ∈ [0,11,12,16,18,23,32,36,64] ∨ (129 < a ∧ 3 ∣ a)) :
    ∃ b : ℕ → ℤ, b 0 = 2*(a:ℤ) ∧ b 1 = (a:ℤ)-2 ∧
      (∀ x : ℤ, 1 ≤ x → x ≤ 2*(a:ℤ) → ∃ i < 2*a, b i = x) ∧
      ∀ i, i+2 < 2*a → IsSquare (b (i+1)^2 - 4*b i*b (i+2)) ∨
                         IsSquare (b (i+1)^2 + 4*b i*b (i+2)) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨hu,hd⟩
  · exact ⟨fun i => if i = 0 then 0 else -2, by decide, by decide,
      fun _ _ _ => by omega, fun _ _ => by omega⟩
  · exact anchor_22
  · exact anchor_24
  · exact anchor_32
  · exact anchor_36
  · exact anchor_46
  · exact anchor_64
  · exact anchor_72
  · exact anchor_128
  · exact big_anchor h a hu hd

private theorem intermediate (ha : H1) (hb : H2)
    (m : ℕ) (hm : 129 < m) (hnd : ¬ 3 ∣ m) :
    ∃ b : ℕ → ℤ, b 0 = 2*(m:ℤ) ∧
      (∀ x : ℤ, 1 ≤ x → x ≤ 2*(m:ℤ) → ∃ i < 2*m, b i = x) ∧
      ∀ i, i+2 < 2*m → IsSquare (b (i+1)^2 - 4*b i*b (i+2)) ∨
                         IsSquare (b (i+1)^2 + 4*b i*b (i+2)) := by
  obtain ⟨a,r,d,k,ha₀,hr,_,_,fit,_,c,c0,c1,cl,cr,hc,ct⟩ := hb m hm hnd
  let l := 2*m-(3*r+2*a)
  obtain ⟨b,b0,b1,bc,bt⟩ := all_anchors ha a ha₀
  obtain ⟨f,f0,f1,early,late,valid⟩ :=
    append_copy l (2*a) k c b ⟨by rw [b0]; exact cl, by rw [b1]; exact cr⟩ ct bt
  have size : 3*r+(l+2*a) = 2*m := by dsimp [l]; omega
  have fill : ∀ x : ℤ, 1 ≤ x → x ≤ 2*(m:ℤ) →
      (∀ i : ℕ, i < r → let q := (m:ℤ)-3*i*d;
        x ≠ 2*q ∧ x ≠ q-2*d ∧ x ≠ q-d) → ∃ i < l+2*a, f (i+2) = x := by
    intro x hx xu miss
    by_cases h : ∃ y : ℤ, 1 ≤ y ∧ y ≤ 2*(a:ℤ) ∧ x = k*y
    · obtain ⟨y,hy,yu,eq⟩ := h
      obtain ⟨i,hi,hit⟩ := bc y hy yu
      refine ⟨l+i, Nat.add_lt_add_left hi l, ?_⟩
      rw [late i hi,hit,eq]
    · obtain ⟨i,hi,hit⟩ := hc x hx xu miss (fun y hy yu e => h ⟨y,hy,yu,e⟩)
      exact ⟨i, Nat.lt_of_lt_of_le hi (Nat.le_add_right l _), (early i hi).trans hit⟩
  obtain ⟨z,hz,_,zc,zt⟩ := attach_rows m r d (l+2*a) hr size f (f0.trans c0) (f1.trans c1) fill valid
  exact ⟨z,hz,zc,zt⟩

/-- Starting with the largest label makes the same witness work
    for the preceding odd radius. Deleting it creates no new turns. -/
theorem consecutive (ha : H1) (hb : H2) (m n : ℕ) (hm : 129 < m)
    (hn : n = 2*m ∨ n+1 = 2*m) :
    ∃ a : ℕ → ℤ, Set.BijOn a (Set.Icc 0 (2*n)) (Set.Icc (-(n:ℤ)) n) ∧
      ∀ i : ℕ, 0 < i → i < 2*n → IsSquare (a i^2 - 4*a (i-1)*a (i+1)) := by
  have pair : ∃ b : ℕ → ℤ, b 0 = 2*(m:ℤ) ∧
      (∀ x : ℤ, 1 ≤ x → x ≤ 2*(m:ℤ) → ∃ i < 2*m, b i = x) ∧
      ∀ i, i+2 < 2*m → IsSquare (b (i+1)^2 - 4*b i*b (i+2)) ∨
                         IsSquare (b (i+1)^2 + 4*b i*b (i+2)) := by
    by_cases e : 3 ∣ m
    · obtain ⟨b,h0,_,hc,ht⟩ := big_anchor ha m hm e
      exact ⟨b,h0,hc,ht⟩
    · exact intermediate ha hb m hm e
  obtain ⟨b,h0,hc,ht⟩ := pair
  rcases hn with rfl|hn
  · exact reflect_path b (by push_cast; exact hc) ht
  · refine reflect_path (fun i => b (i+1)) ?_ ?_
    · intro x hx xu
      obtain ⟨i,hi,eq⟩ := hc x hx (by omega)
      cases i with
      | zero => omega
      | succ j => exact ⟨j,by omega,eq⟩
    · exact fun i hi => ht (i+1) (by omega)


/- Early seeds use R2 examples. The certificates through 253 were
   prepared in the earlier search by @Qwert-ly. Subsequent radii use
   searches with two disjoint paths and recombination of their edges.
   Only the supplied words and square roots enter the verification. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-514678.R2.lean (via LTS Wiki)
-- Credit: @Incrediblez7
-- uses note #489689
-- uses note #567076

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
private theorem cases_0 (n : ℕ) (lo : 0 ≤ n) (hi : n ≤ 11) :
    ∃ a : ℕ → ℤ, Set.BijOn a (Set.Icc 0 (2*n)) (Set.Icc (-(n:ℤ)) n) ∧
      ∀ i : ℕ, 0 < i → i < 2*n → IsSquare (a i^2 - 4*a (i-1)*a (i+1)) := by
  interval_cases n
  · exact packed 0 0x0 (by decide +kernel)
  · exact packed 1 0x1 (by decide +kernel)
  · exact packed 2 0x80002 (by decide +kernel)
  · exact packed 3 0x804000180002 (by decide +kernel)
  · exact packed 4 0x4040380c000080004 (by decide +kernel)
  · exact packed 5 0xc0501c0800804000180002 (by decide +kernel)
  · exact packed 6 0xb0300c0501c0800804000180002 (by decide +kernel)
  · exact packed 7 0x81809028040102c080280c000380002 (by decide +kernel)
  · exact packed 8 0x38100081809028040102c080280c000380002 (by decide +kernel)
  · exact packed 9 0x1c080040c04814020081604014060801c000100009 (by decide +kernel)
  · exact packed 10 0x12038180a028100480803018000902c0c01804000280004 (by decide +kernel)
  · exact packed 11 0xa02c070101c0900c08058140800816060440e0100c000500008 (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
private theorem cases_12 (n : ℕ) (lo : 12 ≤ n) (hi : n ≤ 23) :
    ∃ a : ℕ → ℤ, Set.BijOn a (Set.Icc 0 (2*n)) (Set.Icc (-(n:ℤ)) n) ∧
      ∀ i : ℕ, 0 < i → i < 2*n → IsSquare (a i^2 - 4*a (i-1)*a (i+1)) := by
  interval_cases n
  · exact packed 12 0x40160081809028100100008078300904814030300409020000500007 (by decide +kernel)
  · exact packed 13 0x40801c140380c08008100404c18068141403816060601a03808000580009 (by decide +kernel)
  · exact packed 14 0x40382e0a02c060b034010202e090180a0a0380204022060280202830000580002 (by decide +kernel)
  · exact packed 15 0x8814040183a0e0041e0a02c070102c0904c08070341106010010440c0901c000500008 (by decide +kernel)
  · exact packed 16 0x3c1a0a02c0b0102e090180a0a038020402606044020203c1c080200405c180201c000500003 (by decide +kernel)
  · exact packed 17 0xa0e04c1203004180502010034100680c16028020c07022028181205822040340e0e03c00010000d (by decide +kernel)
  · exact packed 18 0x4078381001008020300f0400a010500e038181f068180503c240a02403010100b07c1c0680c00088000a (by decide +kernel)
  · exact packed 19 0x83c200980e0607c1a060140f090280900c040402c1f0701a0306022018280f0380801010100e030000200010 (by decide +kernel)
  · exact packed 20 0x200a02848180680e0207c1608024240a00804044200983c020082806028100f8380d018301105c140d01c000600013 (by decide +kernel)
  · exact packed 21 0x5215048020e850200980e060541a0601414040200405c180c01c0d0503e11010060e83801078280b03c040f024000900010 (by decide +kernel)
  · exact packed 22 0x140901c1002c040200c01070340f054080102c010a026090100205828220a826080801a0b8181f0980407074180d814000880016 (by decide +kernel)
  · exact packed 23 0x781c18068020201c161103c1502042130400a0f8381301850110040c0c05c2b0b026010882a13850060483812058100e028000600010 (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
private theorem cases_24 (n : ℕ) (lo : 24 ≤ n) (hi : n ≤ 35) :
    ∃ a : ℕ → ℤ, Set.BijOn a (Set.Icc 0 (2*n)) (Set.Icc (-(n:ℤ)) n) ∧
      ∀ i : ℕ, 0 < i → i < 2*n → IsSquare (a i^2 - 4*a (i-1)*a (i+1)) := by
  interval_cases n
  · exact packed 24 0x4241084c1a028080e0b83000828190a8380b04c0c128441a018421409c2e0601c1c080080401018088200d00840090942c0383c000680002 (by decide +kernel)
  · exact packed 25 0x120b0701a02808050783c190801404020280c0041007c1c0980c2808832060a82e068101a098220c05c0e0601427090440904c2815854000080016 (by decide +kernel)
  · exact packed 26 0x290803817034240b014140101c180bc2c0b80c2a0c83e0803422050540f02020010a41c0203c250d0400b020181085001038400d02c0c0e04c000500009 (by decide +kernel)
  · exact packed 27 0x17060050b03e1101006148382c0780a1a0b82a0b8102c0c81a060b82612820220d8421403c0e0c03405010440b044181485c0c028061204c1203004000500010 (by decide +kernel)
  · exact packed 28 0x44040b03c19040400707424178641a01838160a8200a818060d82e0c03c021402c2f0d032150782201810240681a0a0942e02024210703a050d0261a060000e00014 (by decide +kernel)
  · exact packed 29 0x1e0e0280209810170a830050840c1086c2607832080ac2e0400c340a0681c034301204c090105411090340d0401f050080908c2c130341106056190100e1784800058001d (by decide +kernel)
  · exact packed 30 0x6088761c020161d87832098381a058300680808028521207c1a13054180500010044100280420048260e0ac2e0800c300a0060c0cc360403c330b036070d83a0b810000c80006 (by decide +kernel)
  · exact packed 31 0x1d878290f84c150901415040090d04011004041303c030e02e0b03802118301e06848160281013838150180c1b0ac300a8142a09832040d02e09818260e84e140601215848000380019 (by decide +kernel)
  · exact packed 32 0xdc2814064250f032070a01605848300e83a0a0c8260b830350f808090242c0d8340a008400e0a030040202a080420600c361003c0b0101a110d02a0c0100c100661c00c0a0a05c000d00003 (by decide +kernel)
  · exact packed 33 0x282103c041080c0c0d81a1e06c0e0c004010d0701905c0c1607c1f0904a0d05016160600c02058140ac2011054240b02c080941c148243c0b81820094380b014290604e110c03a0f82800098000f (by decide +kernel)
  · exact packed 34 0x370b80809090401a0701002058180b02815840220a8681606810068781b0383001004341c06417030581f014240c03403010100b0441c0680c16028520c09c22180741f0506a130e01e2288800108001b (by decide +kernel)
  · exact packed 35 0x1e05c0c1004a1c0580a1483027088601d07c141a84c2c0782a220601a01808080584e0e084060306c340f044080ac2c160540c0805814010080986033118300902c240d81c18008021a0e03206818000f80021 (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
private theorem cases_36 (n : ℕ) (lo : 36 ≤ n) (hi : n ≤ 47) :
    ∃ a : ℕ → ℤ, Set.BijOn a (Set.Icc 0 (2*n)) (Set.Icc (-(n:ℤ)) n) ∧
      ∀ i : ℕ, 0 < i → i < 2*n → IsSquare (a i^2 - 4*a (i-1)*a (i+1)) := by
  interval_cases n
  · exact packed 36 0x100461a0902c0a056100882a12058160404a0e0a4121e05c24100681c05008128601f058580d05c241c07c01030301906c34068040c038421e03c360400c0b0102c050a41813844300e83e0a0d4261c03c001100021 (by decide +kernel)
  · exact packed 37 0x26191103e148183d128040d0ec301a82c221186e2405c0211054240b0140809c1c1080c420d8381e078400480818038200409c280f024340901c100d4440f83c300984e0a0a43a0b044250602405104381d85c00108001a (by decide +kernel)
  · exact packed 38 0x2b128701f04c0c1e864340585024030400b8102300814210f0440f0202d0d012070c02613828290e82c1109418090142f0e07a170081e1a098260c0560e0c01a1c878330d8441509c280f024140901c10044040f80c001180016 (by decide +kernel)
  · exact packed 39 0x1684c1e038581a018101984801048482310c440f804381080020048200580816028520c09c222207431050082704c2c0800c0802066140e42a1806c2b0f04c0d0d01c010603d1305e0f1002e040703d120260b0e03215818000f80025 (by decide +kernel)
  · exact packed 40 0xf0440f0202d0d012070c02613828290e82c1109418090142f0e07a170081e1a0980a0c0360e01c0218034390f0661b0882a138501e048701210020238a00413826160500614010341007a2404c161c0640d0303a1f1104213808001180025 (by decide +kernel)
  · exact packed 41 0x4e020f85219850390a8601b0ac3c130343407004180f44c1783c120b84a1c0580a1483027088601d024141684c1e038781a0181000888331183c090e0242004047140082704c2c0100c170203e01130421a0803d120260b0e03215818000f80025 (by decide +kernel)
  · exact packed 42 0xd15092290a01200080120801a020800a1a848081182616058061481044138260a0b83a178303e0885e280ec420f01c3c0d0540803c441384c1600866140e42a1806c2b0f04c0d0d01c010603d1305e0f1002e040703d120260b0e03215818000f80025 (by decide +kernel)
  · exact packed 43 0x1a8883a0980812008500c85813018500701c3426084110505e2b1284e0d8100b118701f04c0c1e8640805880240bc381e85c020786826028300d83807008600d0e43c1986c3e0a83e14124521402400100241004c041001405150842508c1017074000600011 (by decide +kernel)
  · exact packed 44 0xc4581704423060841d01410100941315024050000414040491003e090f85219850390a8601b01c3c0d8340a008680e008301e8982f0788017020381e89013058701902c0c0d87c4a1185e040444e260ac07050502104c340c81c0201808160e8501a848000980022 (by decide +kernel)
  · exact packed 45 0x8e1b0a04a0f88813018580701c342c8b422098802a08010050602b0703e010e04200080120801a020800a1a848301186a160e01a128785215852041104e13828290e87011010182a0b001140701f04c0c1e8640805880240bc381e85c3407876260f82a0f850001480009 (by decide +kernel)
  · exact packed 46 0x11168882508c0c1987c2e05852140c84e00008380803e2005c42010041302010030d42c1308c2c0903c080b4340481c300984e0a0a43a1c044380605e2c0ec321a02409110922b0c01a1c878450d8881513050200902f0e07a170081e1a0981a0c0660e0900a308b800148002a (by decide +kernel)
  · exact packed 47 0x1200401110662301812160482e0400e1a16c5a1004c4c160200c00040170401d0101a211103e0981820128822a03c0a190643b0a068150f44c1783c400b8101c14c481f82c361782e280640e0700c440b02c1812c5c13844440e8520a1484e1281038158561e0a01a1b838000d80029 (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
private theorem cases_48 (n : ℕ) (lo : 48 ≤ n) (hi : n ≤ 59) :
    ∃ a : ℕ → ℤ, Set.BijOn a (Set.Icc 0 (2*n)) (Set.Icc (-(n:ℤ)) n) ∧
      ∀ i : ℕ, 0 < i → i < 2*n → IsSquare (a i^2 - 4*a (i-1)*a (i+1)) := by
  interval_cases n
  · exact packed 48 0x8c44018040604858120b810038685b16840131305808030501001010074602208c1d0101a211103e0981820128822a03c0a190643b0a068150f44c1783c400b8101c14c481f82c361782e280640e0700c440b02c1812c5c13844440e8520a1484e1281038158561e0a01a1b838000d80029 (by decide +kernel)
  · exact packed 49 0x681b04c04218644c1088a22158461c068201804a080800a098a8441282e061403e1484858188520a1484e12810381580e1e06c1a020041f070b62d080261c0b0290607e111183a220b80e0c0321605c061b01c3f140a62f02016200902f0e07a170d01e1d8983e0a83e141245214024001000010 (by decide +kernel)
  · exact packed 50 0x360387e2814c5e0402c401205e1c0f42e1a03c3b1307c1507c282d8a428048aa3210c32050843c1105c0801c342d8b420098702c0a4181f844460e8882e008301e858300281e2a03c360700c00010801010040010c01b0700e010e01a128785215852041604e14828501882e121103e0b818001280023 (by decide +kernel)
  · exact packed 51 0x1f8a053178100b10048178703d0b8680f0ec4c1f0541f0a0b6290a012168c8390c83007140401c0404d180700d0943c290ac29020b0270a414280c417090881f04c0c10094131501005044040f80c3e1188816118301f8b8290e87011080182d8b0070985c2d0f03405020231105621050021083800198001b (by decide +kernel)
  · exact packed 52 0xcc5e290ac29020b0270a414280c417090881f04c0c100942515040050e0102b0c0450d0982308c44158840c008560e0c01a108780f0d81c0306004180405b1404a0b12866178703d0b8680f0ec4c1f0541f0a0b6290a012168c8390c8080715040228905b16840130e058148303f0888c1d1105c25060000b00034 (by decide +kernel)
  · exact packed 53 0x88190d0402989003058582f19c641880c481a81e22094260600445090042d1104c03020390f0721b0b02a14868380780e0e07062178a81b0286c0d0dc38230a405060961d05822220b8220c0761607c0e1009c240a04004020200e8c0441183a0213c420b07c29140580907414380cc6016016341404a18818001580017 (by decide +kernel)
  · exact packed 54 0x5170b6290a0122a8c8430c814210f0440f0202d0d04a07008262c8900f08888350f44c1783c4a0b84a1c16c660902c3d140981d0ac242c8bc30028c62a04836060d83a0c04e0205c462209419030981f10c1c200b44c160200c140401c0404d180700d10c3c200ac170b03a150400214828161383a040b806288d0001880014 (by decide +kernel)
  · exact packed 55 0x288502e1883a3406806188103d1b82027074140b804400a886160e0562687838068a030040202608040060862c1305a0c838440f82e0609c4a1d08c0c010241818c6c1806c5915056051305e1e848120e8b62809416250cc2f0e07a171101e07898591a80411094481684c1e038781a028102188855108501916c640282400148002e (by decide +kernel)
  · exact packed 56 0x10c5c20054430b0702b1343c1c0345018060101504018050631a056051305e1e848120e8b62809416250cc2f0e07a171101e07898591a80411094481684c1e038781a028102188855108501916c640682428148522a040021e828311383437054080480c120d818360e830138081711888250640c2607c43070802d190580e030001c00031 (by decide +kernel)
  · exact packed 57 0xa2e16c521d0244c19004180b4341281c02098b22403c22220d43d1305e0f1282e128705b198240b0f450260742b090c62f0c00a2a0d0080a0982010018218b04c168320e1103e008185b128ec3903044110e02f0b02e030e832178201f1081823024040800429050a427094081c0ac4d0f0700d1a060148406f1b8901518c6c2a06c001500031 (by decide +kernel)
  · exact packed 58 0x70e0d2310302a2e8d80d1089c230d4101c0ac4d0f0700d1a0600b8403d1b820270a414140040d150b6290e812260c8020c0261a0640e1100c0c0b0ec3816c44008e44412832061303e2183840168982c020182a080300a0c6340ac0a260bc3d090241d16c500382c5c198a63a124320406c1b170481300404230445b12088350f44c0883c000b80004 (by decide +kernel)
  · exact packed 59 0x90204f130ba2303042378d82b0a8c0370741c308a44c07888381305808030501007010134601c034530f0582b0a454080043105008270642c0980c02038981a0e830368c843048b43b044382207c01030b625140721c888480b8601418c68158144c1787a120483a2d8a007058b83314c7424864080d8362e09026008084208866241785a1c810001880035 (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
private theorem cases_60 (n : ℕ) (lo : 60 ≤ n) (hi : n ≤ 71) :
    ∃ a : ℕ → ℤ, Set.BijOn a (Set.Icc 0 (2*n)) (Set.Icc (-(n:ℤ)) n) ∧
      ∀ i : ℕ, 0 < i → i < 2*n → IsSquare (a i^2 - 4*a (i-1)*a (i+1)) := by
  interval_cases n
  · exact packed 60 0xfc521b04c380b05020080301102007050b8210b434340ec43070802d1905816030571c026191103e008185b128a03902c441585c20018601418c68158144c1780e121143a1f02c6d140143319074230404d150d2311202a3a8d8180d8403c03c380400417010880f16c4c230d449120861105846268c0380684a1e14856188106513880370945c15824000380032 (by decide +kernel)
  · exact packed 61 0x2a370300210808491188c1109448300d4110505e2b0584e098100e018881606830358b81d078943d134600b034440f0640811c4c2e0842d0d0d03b07c1c2d8b420098c82c0b0182b8e0130c8881f0040c2d894501c872221202e18050631a056051305e03848450e87c0b0f450368cc36038c83a11820268a86918890151d46c0c06c5c1e0081c124401d824001480032 (by decide +kernel)
  · exact packed 62 0x2c1009e1c094122b0dc441707c1812c2c0a08c051907a0f0f0023e8f84a1e89a300581a22078320408e261704216868681d8860e1005a320b02c060ae3804c322207c01030b625140721c888480b8601418c68158144c1780e121143a1f02c3d140da330d80e320e8460809a2a1a46224054091b02a1b058061781011138c02b09414230d4011204811074040b04c001e00029 (by decide +kernel)
  · exact packed 63 0x248a404048b820060383a8f0480d8de3614c2a2b0dc441701c1804c2c0b00c2f02022271805612828461a8022409022008081f098d02d0b41c2e0ec470d064211104c0b0204d0f0940d1f4601e0f43d1f00a010501e348c85b118383116454158144c1787a120483a328a029058b03f120681c850500b8b622004722209413030ae1f0b032320e028060be2c1040e050cc001d00010 (by decide +kernel)
  · exact packed 64 0x104803e8fc3c008fa3e1287a268c016068881e0c810238985c1085a1a1a0760f8385b16840131905816030571c026191103e008185b128a0390e4442405c300a0c6340ac0a260bc070908a1d0f8161e8a06d1986c0719074230405b150d231050460c8c82007802021182212890601a8220a0bc560b09c130201c031102c2b06053170de371202a3a8d8180d8b83c0103824880000480029 (by decide +kernel)
  · exact packed 65 0x441e1505c1902047130b8210b434340ec1f070022d0902600808460884a241806a088282f1582c2704c080400c090b0a6231281a3e8c03c1e8fa3e10402430fc492009e370b0122c07034100ce3c0a00e320b02c060ae3804c322207c01030b625140721c888480b8601418c68158144c1787a120483a2d8a007058143319074230404d150d2311202a1f8d84b0d8a00f17c6435104000c00029 (by decide +kernel)
  · exact packed 66 0x6a148be1814082028c83d07878011f47c250f44d180600d1743c0c06c0d21094230bc080889c601584a0a1186a1b8900f088501301c042685446188c82a158203c8e80a1f8a82e0c810238985c1085a1a1a0762183840168c82c0b0182b8e0130c8881f0040c2d894501c872221202e18050631a056051305e1e848120e8b62803c16180cc451b028031242c1a01c581e0582013c3824824001b80040 (by decide +kernel)
  · exact packed 67 0x1782c5e1481a0c0cc6a380dc3b010aa391603a10070491e090170c028318d02b028e02f0642428104051907a0f0f0023e8f84a1e8a6300241a0408c290b03a03128261e8a06d1986c0719074230404d15046310b82a04810420c8c82207840349084b0d81c271504c050204b170ea3f0c0122d8d81f08888250a40c2f07c680f0f04019070300b003120d02d0b41c2e0ec070d098210d414370ac000c00043 (by decide +kernel)
  · exact packed 68 0x1844a1005c701e00e1c16c620d0545b1400e0b02866320e83a080da2a14c323710c350c0982b01c142e0842d0d0d03b00c1c300b4501209e2c1783e34078282007c3804c0c1284420018601418c681581470178321214082028c83d07878011f47c250f4531808a0d1204624110030206c131302c15080751b096090287e2a0b80e04096261a44e1e06c5f210600701c442f0a40d06066351c06e1d808001c8001d (by decide +kernel)
  · exact packed 69 0xae290b00a328b8470489837190702003043160d02d1241c2a8ec28108261a09c0e1800c7b1b01433190741d0406d150a6191b8861a860601584a0a1186a1b8900f088501301c040385454188b01c170401d0f0441300c081743c0c06c6121016231103e008185b128a0390e4442405c580a052341947e0902c6d1405e1d1d08a0c85870178321214082028c83d07878011f47c250f473180480d1208832100000200027 (by decide +kernel)
  · exact packed 70 0x18020582013c3824824861b882401f47e1e0047d1f0943d13460180345d0f0a81b1c4841b06454170640811c4c2e0842d0d0d03b02c1c250b42c110a41813c141b9145012862060fc562405c300a0c6340ac0a260bc3d090241d16c500382c0a198c83a11820268a807188501501c042584c18138d2360501e258c85c118c216080723d918530885c351fc781d81c62218be241103e3e0e0580608e441ac821300c001600029 (by decide +kernel)
  · exact packed 71 0x280a42101030271a46c2803c69190ac410b044290604f0506e451404a188183f15890170c028318d02b028982f0f424090745b1400e0b02866320e8460809a2a08c621a05418020582013c3824824861b882401f47e1e0047d1f0943d14c60048345c118c216080723d918530885c351fc781d81c62218be241103e320e020060b62c07c26340b42d070b83b11c3419084441300c081743c2a06c71210c01910c5c4591c000180044 (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
private theorem cases_72 (n : ℕ) (lo : 72 ≤ n) (hi : n ≤ 83) :
    ∃ a : ℕ → ℤ, Set.BijOn a (Set.Icc 0 (2*n)) (Set.Icc (-(n:ℤ)) n) ∧
      ∀ i : ℕ, 0 < i → i < 2*n → IsSquare (a i^2 - 4*a (i-1)*a (i+1)) := by
  interval_cases n
  · exact packed 72 0x22c882180c60238e22e04032179085014842020604e348d850078d2321588216088520c09e0a0dc8a28094310307e2b1202e18050631a056051305e03848450e87c0b1b450050cc641d08c1013454118c4340a830040b04027870490490c37104803e8fc3c008fa3e1287a298c009068b82312c2c2b8e4060d8881e0c810238985c1085a1a1a0760f8385b168401319058220305f1c0c41f0ec483f90c2e038a63c1ec6a01044002300048 (by decide +kernel)
  · exact packed 73 0xfa300f07a3e8f8410090c3f124800f8dc20048000401c38188c4260a8580a09820358a84e0284e4421092168385c1d88e1a0c8422209806040ae1e12c362e0e41f0b086230500606080481a07e140c42e280ac11030ce251c05a038e85b198240b1b4503487454228d2361401e0c8c88a2081812008903d918530885c351fc781d81c62218be241103e320e020060aa2c094262809c2f01020291c4843006419170ec4707c30288bc000680022 (by decide +kernel)
  · exact packed 74 0x25148982d050083388061138e44706c38300ac250508c3500448120441d010b8130b0783b90047048983711070080302b0a016031402e2d888731c8c0251c068128b06d1986c07210741304055250ca3f04816368a02f0e8e8450642c380bc19090a041014641e83c3c008fa3e1287a268c030068ba1e1503617908380c816061643e3908c001b12048038303b9181c188d62a1380a13910842485a0e170762386832108a82609810388b8000a80043 (by decide +kernel)
  · exact packed 75 0x38703118868150c4143107c3b120fe430b80e298f07b1a804110308c2d12045090041b18c70090745b1400e0b1c066338e811168a02501c0c058ac44258982008018358b059098b03f08068158500b018a01713c442e0e44b0b028231a4640c03c211b0a0270bc04080a471210c0190645c3b11c4f0c0682f1ac54270142722108490b41c2e0ec470d064211104c0b0204d0f0940d1f4601e0f43f1f0000106020249001f1b864090f4084e91400208004a (by decide +kernel)
  · exact packed 76 0x2870389081d098e02f064242810469190a80f1a46c36914120e8b62809416140cc200e03e0412412430dc41200fa3f0f0023e8f84a1e89a300c01a10878450d8400319058401301c0c090340e4282805c4f110b8390342c2208c44060162001c96280ac11030ce250585a420e85a080e64a0ac523509c4401004481ec8c298442e1a8fe3c0ec0e3110c31120681f0c414268541c188d62a1380a13910842485a0e170762386832108a8260d8103a8b8000c80047 (by decide +kernel)
  · exact packed 77 0x2a410f03e088082f0e8e8450a42c2c0bc23030ca2917026160f0772008e091306e220e010060561402c062805c5b110e6391804a380d025160da330d80e420e826080aa4a1947e0202c2c1408824050083388061138e44706c38300ac2b05104351cc3011134172607a0f0f0023e8f84a1e8a6300441a3308c24090fc4821c6c438b48c258ee4607062358a84e0284e4421092168385c1d88e1a0c8422209806040ba1e1503638908040c8e22e0442a2a10c001900011 (by decide +kernel)
  · exact packed 78 0xa0268323226c960e0644d270c03506c14390ac610e0ce470504e1a0800d0206a1501022268784a068fa300f07a1e8f817008ac0f02c981c06c110105e1d1d08a14858581784606194522e04c2c1e0ee40094122b0dc741701c181dc8c230c464150ac100d474418fc4e0284e4421092168385c1d88e1a14842380983014114480f4243090406038c6241805a2c8d865118741f230841f0207d250e03318058398d05b128a03902c441585c1001840140d4182702c001c00043 (by decide +kernel)
  · exact packed 79 0x1a8e8831f89c0509c88421242d070b83b11c3429084701306028228901e848612080c0718c48300b4591b0ca230e83e461083e040fa4a1c066300b0731a02225218722e8504e268a822108203c8c82f0e8e8450a42c2c0bc370303429004701e83c3c008fa3e1287a268c004068c21e06822399309b25838191349c300d41b050e42b184383391c141382820054080780c540d89a2a01c621605415010a2170f8163a118560c04a2e1dc6e160245c201163c124264913c000600043 (by decide +kernel)
  · exact packed 80 0x1c45c1d85492218920c22c9e2e04c101e08040044201e83c3c008fa3e1287a268c004068a61e03422380dc77150a8311448c1682c500b8b6221cc7230094081a0722c0d8121804870240a42811c4c2e0842d0d1083b09c1c27124832206a050a07e368e8170387c33230941d02065210b21f18046318d8181688824050083388061138e44706c38300ac4d050383526c9c0c864a025892322749a2900c25280701b04404178747422852161605e058181114898411303030050001c0004c (by decide +kernel)
  · exact packed 81 0x5a1f1f09e2d88874168f22e1107e378e83902900351842c0392c501581a061884a1a0c832180020207c1a0205413050220112812418d0a626838361a8a023868321088826018102e878540d8b64211c3232074531510647018164f8f018288e24e070220e0a038060720402482360f44f070e82f19090340b0610e106390c06e418f853038204521098080505c1c0d024150403a91041098f43111c304792440019124614c862b0cc3d080da230e04e4292831078c83b01424348a4000b80040 (by decide +kernel)
  · exact packed 82 0x67110b2430805a2a8584c01942521889e328f023098b0290440c070bc61280b8210b434420ec270709c4920c881a814561f9083a19820019288626822141cc7230094081a0722c0c01224848621b8ce201844e3911c1b0e0c02b134140e0d49b270e6190689630930040889a1e1281a3e8c03c1e87a3e00c021203c871b0ea1b1e0a21a908450f808071644c338cc4a118e82e0f8303691844058262a00c821605c1d01010151e46405874342289828030083c0905024070400b0100e030001c00031 (by decide +kernel)
  · exact packed 83 0x458f4180893e4e2a0a21c0f01b2605c0b0d004410c023191004b0e42c378d444028f23a2207e378b860208e82c190384292075158b8372447c0085454298a252068021e8507d228940d00c70288b40c048d024150403a91041098f43111c30479244001806461d8862684010198b8340b0182b8a03d0390c2f0706c35140070d044210d014250206121016231103e09818741287a2a23c9e2503c692000a171905226848541d812220d83216810640e8e24a1d04e1289860268ae1e11436400e4000700047 (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
private theorem cases_84 (n : ℕ) (lo : 84 ≤ n) (hi : n ≤ 95) :
    ∃ a : ℕ → ℤ, Set.BijOn a (Set.Icc 0 (2*n)) (Set.Icc (-(n:ℤ)) n) ∧
      ∀ i : ℕ, 0 < i → i < 2*n → IsSquare (a i^2 - 4*a (i-1)*a (i+1)) := by
  interval_cases n
  · exact packed 84 0x2870179082d0986c07070344d1402b1b11a410e016541309f1e030511c49c0e0445c140700c1c468208246c1e89e0e1d05e32120681601e1c15c720306c440f064081b44c3f8843a2383a540c81a1a00882181223205c96441344d090a83b024441b0642d020c81d1b4941e89c56118a610224662010c8f2308e031e8922f8601d1883445144282a0040129122531702a3a8f8171b8a02b04c0c3a0943d1511e4f1281e34900330b89029024142a07c390b0de351100a3c8e8741f8ba2e1505a34090001000044 (by decide +kernel)
  · exact packed 85 0xc6221ac8e2608c68120f8200408847950290c9103b05c24489348225868320b8600d80838059504c27c780c14471270381117050080304d1a0ec3300c202010c8f2308e031e8922f8601d1883445144282a0040129122531702a3a8f8171b8a02b04c0c3a0943d1511e4f1281e34900330b89029024142a07c390b0de351100a3c8e80a1f8a82e038103889864138ce4a0643a350845b020d0550bc841684c36038381a018a0318d803048942d14c7018034570f01e1b1a07232070741609e481b05e04838001e80041 (by decide +kernel)
  · exact packed 86 0x11120da471784230098801c0ac280bc840f84c2c038100c05080531501c0d134500ac6c4690438059504c27c780c14479270a0111e45c220fc6f1d072051506a04858480f8760a1dc52080b42d2506c1d024082a0644d111103b05c24279346225850021a04032120681601e1c15c721806c4d0f0a40d0d4601c954260b862081601e08110711a082091b07a02838851785827224ac0988c761980610100864791847018f44917c300e8c41a228a214150020094891298b8151d47c0b8dc5015826061d04a3c8a8002780032 (by decide +kernel)
  · exact packed 87 0x3085807258a02b04c0c3a0943d1511e4f1281e34900330b8902909c141807c030707e111100a3c8e8881f8ee2e26882440d8b02812e382e0ae4c110b32a12e3b1a0aa2a90840098c21a16c5a3e11c5b09110352a0984f8f08a288e84e04850168980f038640d0d0042f0c053190ce211903a369283d138ac2314c20448cc402191e4611c063d1245f0c03a310688a28850540080252244a62e054071f04037050181201053040c04d15c3c0786c681c8c81c1a0583412042100de220903249958461e8ae34078122989000058002f (by decide +kernel)
  · exact packed 88 0x124a02095c28038200c134683b0cc03080804323c8c2380c7a248be18074620d114510a0a801004a44894c5c0a8ea3e05c6e280ac13030e8250f4544793c4a078d2400cc2e240a409050a81f0e42c378d444028f23a1407e3c8b8180893e4e2a0a21c0f08d260560b1a882460d836100f2561b4463209c2d2506c1d024082a0644d111103b05c24489348225868320c8600e8083a068fe541b48e19084441300c0815c3c0786c681c8c81c1d058279206c178ba0e2707a4e1607c22006381445a21024431212e55158262e10800140001a (by decide +kernel)
  · exact packed 89 0xba220a432320ec0d090ce291a02a528f854298a252068020e8505f228f43111c30479244001806461d88626840561986e341402e0a0309c220ba581b07a0b8387c1784a1e1d09a2589869138601b25c842184c682a8c824050382f9004f108a81f1f050400b0652a100351842c0392c501582e0609c4a2908c3401044301ac640e81c681c93a560ec1e3a11c470d0ee2d0a83a3a1280a1003a2a0581a0f810470492037220704d140771b110411e45c220fc3f1d05605060224f938a8288703c28c982c82ca62b8a2082a09e23828002c80048 (by decide +kernel)
  · exact packed 90 0x242682808080080f830171b8a02b04c0c3a0943d1511e4f0b01e1e100571208c0924c68120f46f2b084191a0441408074240c01c1bc584410479170883f0fc7415814180893e4e2a0a2080f0a72600417170b44116034010bc3014c6433884640e8da4a0f44e2b08c0d081183322c4c3396440258560e0c01a2b878570d8043915c501e81c8617910362c0a04b8e0b82b930442cca84b8ec682a8aa4210026308685b168f84708c242a0d4090b0901f07414338a4680a94a3e150a6289481a0083a1417c8a3d0c4470c11e49100062b91800218000b (by decide +kernel)
  · exact packed 91 0x46164191306e331001a0b8383b258e45b0f4203688c64138ce4a14c3a2f0843419104301700401160a72d020172a0984f8f018288564e0fc2222014791d1103f1bc5c3010474160501c1a090210806f110481924cac230f4571a078090b048479003d078e84f04c5428094170303e2b0806e0a03024020a6081809a2b878570d8043915c501e81c8617910362c0a04b8e0b82b930442cca84b8ec682a8aa4210026308685b168f84708c242a0d4090b0901f07414338a4680a94a3e150a6289481a0083a1417c8a3d0c4470c11e49100062b91800218000b (by decide +kernel)
  · exact packed 92 0x1f06a248488a2389a040b08653968100b9504c27c785d144ac2707c580d48c0800c1b050800d1641c2d92c6814852162607e1f8688c2c81a26158661e8406d118c82719c94298745e10868320b860068081c0581a060fc2224014211d0925b1283e2183075158b8372447c0085454298a252068020e8505f228f4311dc301b1249d2e0d01325c8459954981d9705425c885815c881c10c500f46c2b8bc02038ae2815c723006c170f0864d1485a02820741287a2a23c9e1603c3c200ae2411812498d0241e8de56108323408828100e84818038378b000208002e (by decide +kernel)
  · exact packed 93 0x8826008102e078780e088402a4b81a83c4a268e23406412120f46f2b084191a044340801c241002c1540811974a02c8b6121848e200b4550d0d01325c8459954981d9705425c885815c881c10c500f46c2b8bc02038ce28110721c8b83d058301127c9c54144101e14e4c0082e2e168822c0680217860298c867108c81d1b4941e89c56118a610224662010c8f2308e031e8922f8601d1883445144282a004a5290d05319c7c0e85448148120a1503e1c8586f1a888051bc742d0fc33120521b1001a0b8386d2591c5b07c180b8dc5015826061d04a418a8002780041 (by decide +kernel)
  · exact packed 94 0xa5290d05319c7c0e85448148120a1503e1c8586f1a888051e474440fc7717134412206c58140971c170572608859950971d8d0551c4842184c7c1784a1e1d09a3889864138ce4a14c3a130845c1906408164541805c80160aa0408cba501645b090c2470b05a238683e0382e300e46e20034170717e4b2b0b641978011c8a0250d40c420ac6c141485c160283412042100de220903249958461e8ae340f012160908f2003a0f1109e279683d058b8110ac9c0608c0f010340118c380486ca8289483c100982616034060a610224662010c8f2308e031e8922f860001880045 (by decide +kernel)
  · exact packed 95 0x2293448148120a1503e1c8586f1a888051e474440fc7717134412206c58140971c170571e08846950570d8043915c500981c1c1793a420f0263c1703c2005a1c0f4160c0449f27150510407853930020b8b85a208b01a0085e180a63219c42320746d2507a27158462984089198804323c8c2380c7a248be18074620d114510a0a801004a44894c080a8d63e0085a2209816040561e1001a0b8386d2591c5b07c180b8dc5015826061d04a1e8a8ad278700f2f4bc3697ca02384612154b2401741c020d02c1a090210806f110481924cac230f4571a084090ec4848154000d0003b (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
private theorem cases_96 (n : ℕ) (lo : 96 ≤ n) (hi : n ≤ 107) :
    ∃ a : ℕ → ℤ, Set.BijOn a (Set.Icc 0 (2*n)) (Set.Icc (-(n:ℤ)) n) ∧
      ∀ i : ℕ, 0 < i → i < 2*n → IsSquare (a i^2 - 4*a (i-1)*a (i+1)) := by
  interval_cases n
  · exact packed 96 0x2048c3b07c971c1705726088369505d1d884191a044340801c241002c1540811974a02c8da122f48e1c17cad2f07a0f1d09e098a8501282e0607c563d0dc0d0616443170b42d1601f010c81720c6c25134711a082091b07a098387f1781021020a0238c02c0388e1a1dc5a320746d2507a271804628040442009a240981a218a02c018581c004c04690438059504c27c780c14479270a0111e45c220fc6f1d072052006a118588c258ba3215c720306c440f0840805c4c2796c5c1983a0a19c5234054a51f0a853144a40d0041d0a0be451e8623b860362493a5c1a02656908002a80056 (by decide +kernel)
  · exact packed 97 0xf83702048021003b0e022031d83e448e07c2b81a321404a0e81882158082a168b03c8b8180893e4e2a0a21c0f08d260560b1a882460d836100f2561b4463209c772508e1d0b05a1d86805038e82105c4c2796c5c1983a0a19c5234054a51f0a853144a40d0041d0a0be451e8623b860362493a5c1a0264b908b32a9303b040a83991038068703013c201c03cbd2f0da5f2808e11848552c97c5d19c083b9848025872161bc6a13014881d110601d0503a0b04f240d82f1041c388f44a048363400c9a1a0640f010361b0d87e2e07852040e24614072388882c0b81a5a2488618830002780050 (by decide +kernel)
  · exact packed 98 0x640e8da4a1e44e3e08c8f2b1183908c644012c390b0de351100a3c8e8501f8f22e1c02263938a82f80e62170620b8181f158f437034185910c5c2d0b45807c043205c831b0944d1c468208246c1e8260e1fc5e04084082808e300b00e308685b169404708c242a964802e838041a0583412042100ba221b4324c0ecb82a12e441d8ae088e03b0f858030b038009808d208700b2a098048f099288f81b1fc8c55184770c06c49274b83404c6b21134550ec200d114510a0a801294a43414c671f03a15170522782817198845b1104c0b020430f0880d0b048479003d078e84f20c541b094002f00028 (by decide +kernel)
  · exact packed 99 0x5018c20080e04010060268a02a068ae24128120d8d0032686819014041106c5d2c0d83d13c1c3a0bc1c241002c1540811974a02c8da122f48e1c17cad2f07a0f1d09e098a8501282e0607c563d0dc0d06058431c4b42805c71110a4391708c190206e0f14032040a0161803b0e022031d83e4b8e0b82b930442cca84b8ec682a93a420d8263b9707a248be18074620d114510a0a801294a43414c671f03a15170522782817198e85b0144c1d8842c0388e1a1dc5a320746d250f2270d846461586a1005636234821c02ca82613e3c060a23c93850088f22e1107e378e83902900351dc2c6292c003080062 (by decide +kernel)
  · exact packed 100 0x20450358c4a02c8da122f48e1c17cad2f07a0f1d09e098a8501282e0607c563d0dc0d0616443170b42d1601f010c81720c6c25134711a082091b07a2783874178384817058100101018150501ac403395474108581c004c04690438059504c27c780c14479270a0111e45c220fc6f1d072052006a1185814258d6320740e3e0e4792b0da231904e3b928470e9102d1b4340118c510a0a801294a43414c671f03a15170522782817198845b1104c0b020170f03a0d0800628040a420010242d4c83a11481230ec1f25c705c15c102211e54024324c0ec6f1113e5d0c0364e90836098ee5c2a89200860003080062 (by decide +kernel)
  · exact packed 101 0xd2652f8c22a810232e940591b4245e91c382f95a5e0f41e3a13c13150a0250a40c2e8ac140383232014961a06405010441b174b0360f413070fe2f230425a1405a320b8460e810068783e268ca300e40a2a0d4230b0821f058063e088ae1c02a5a220c62386877168c81d1b4941e89c6011860101f08030870111c8f43702c185890c8a2d918561a840158d88d208700b2a0984f8f018288f24e140223c8b8a61f8283a118c03489854048f8481c0680e8b05c1983a0a19c5234054a51f0a853144a40d0041d0a0be451e8623b860362493a5c1a0264b908b32a9303b2e0a85c910282b8f2620282e26890000680028 (by decide +kernel)
  · exact packed 102 0x13068a0211641c040bc0d33126371500e0a988062d8a214150025294868298ce3e0742a2e0a42905016331682e2e008b22c01a5a248862083074278262a1404a2081849159106311c343b8b4640e8e24a0384e2209806040ae1e17436460e423191584b08c2c32984802e838041a0583412042100de22090320c958711e8940920c6853134881b1605025c705c15c98221665425c76341549d2106c131dcb83d1244f0c1143111c50501646d0917a470e0be2797840078a0102908004090b5320e84502c8c1d87c2c018581c004c04690438059504c27c780c14479270a0111e45c220fc6f1d056052686a1d8c0003280023 (by decide +kernel)
  · exact packed 103 0x160f42b2707e111100a3c8e80a1f8a82e0c8103b89870108fa5602c4e2e0a42905016330b02e10808270a95051220782d9307c1a8da122f48e1c17cad2f07a0f1d09e098a8501282e0607c563d0dc350615243098466419808200cc5815c3c0786c0a1c8761c02c063a07cb52301045100c83b8905403926622f8b614088b83011038218a04d8d85717978651b41c4d95c66268d23419032118c8ac258f616204c2241045010050100ac601c82c3c0483848200582a810972e9145913c503d0c4770c06c49274b83404c97211665526076081509d220e80d304b44219c772508e1d2205a3686802318a214150025294800298003e (by decide +kernel)
  · exact packed 104 0xe050501a0881811038218a04d8d85717978651b41c4d95c66268d2340f032378c811058583d0ac9c1f84430028f23a0dc6a320cc2f010f4311dc301b1249d2e0d01325c8459954981d82054274883a034c12d108671dc942387488168da1a008c6288505400946521a8a6448f03e0b8ba4c0e42a3306c080f19058098805499835118f44301c184f0dc1c1f17c6024c442a16c773108007020485a99016228c04612020408807b20958611842c0392c5015826061d04a1e8a8ad278700f2f4bc3697ca02384612154b2401741c020782c21c90258240a1f8a82e0c8103b89870108fa5602c4e240a41d050761f0280637870001c80051 (by decide +kernel)
  · exact packed 105 0x6a051c0421795850138560219c5234054a51f0a853144a403004150a0a85b1dcc42001c081216a641d08a05918410f8400316c440802c881e0b64c1f06a36848bd238705f2b4bc1e83c74278262a1404a2081849159106311c343b8b4840e9824a1d0ce4e9681006930442cca84b8ec682a93a420d8263b9707a2489e18228624b8a0552c9005d04008088b0bf348583d1e49c28044791714c3f050742318069130840919c903385c26119906612080471604d050aa391e88614830521b8c61c18c3627144400f09010204403d904ac308461619096348c8660c936341b49a5e15c5707136652185e440d888281403808060269a0001980008 (by decide +kernel)
  · exact packed 106 0xd1f1584b1ec2c40984482088020138200a8780328898330b0102e070881208840074c8298545400946521a8a6448f01e0b8b64c1f06a36848bd238705f2b4bc1e83c74278262a1404a2081849159106311c343b8b4840e9824a1d0ce4e9681006930442cca84b8ec682a93a420d8263b9707a2489e18228624b8a0552c9005d070081e0b06924020091dc4c380842f2b0a027074041d8a4d6349582e278d05499835118f44304418518dca01c9526a1107e1f8e82b02858110449c378f43c058d232198324d8d06d269785715c1c4d994861791036220a0040e0261807e0a1500e0a988bc2d8a814294c03786c7422816461043e0500c001100058 (by decide +kernel)
  · exact packed 107 0x2b040a91d0b83f17cd42082c800a82a562d8d61a880ac2584616194c24017420020ee2c20072228f8931b8a80724cc40416c691109603060a2159381d0884c050bc181f1046815040081008002180510a0a80128ca43514c891e03c1716c983e0d46d0917a470e0be5697859079044f0f438380cc3b051003d1240c5490c9e1195866358d01d8b8d1349242920cc835914560f8d02622060440e086281363615c5e5e1946d07136571289a2b8d0120482a240d03607808500c916320a44e451644f140f4311dc301b1249d2e0d01325c8459954981d820542748821034c02d100481d8b0248786b12910212c48c4219c772508e1d2205a2486800318002b (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
private theorem cases_108 (n : ℕ) (lo : 108 ≤ n) (hi : n ≤ 119) :
    ∃ a : ℕ → ℤ, Set.BijOn a (Set.Icc 0 (2*n)) (Set.Icc (-(n:ℤ)) n) ∧
      ∀ i : ℕ, 0 < i → i < 2*n → IsSquare (a i^2 - 4*a (i-1)*a (i+1)) := by
  interval_cases n
  · exact packed 108 0x13c22100e480160ca0408cba56184350b16c4b05440401ac412b0be1517016549a8441f86a3a0980a3083030208906c15c48250249b1a0da4d2f0ae2b8389b3290c2f2206c44140681c0ac301ac4c4187c92229a2640ec526b1a4ac1713c682a4cc2488c8021876061c07a1e82882198b21c2b49e1c03cbd2f0da5f1f08e2d8481e1a9124c1a82e518f054298a252010022005020300d04000810158a8931b8a80724cc40416c691109603078a2461382e080463e0d03607808500c916320a44e451644f140f4311dc301b1249d2e0d01325c8459954981d820542748821034c02d100481d8b0248786b12910212c48c4219c772508e1d2205a2486800318002b (by decide +kernel)
  · exact packed 109 0x1ae511c0da339a805018a01922c641489c8a2c89e281e8623b860362493a5c1a0264b908b32a9303b040a84e91042068605a220901402072201024e12c36410cc590e15a4f0e01e5e9786d2f8f84716c240f0d489260d41728c782a14c5129004011b4284418c470d0ee2d2103a5892888338d646124423b094340f1045822c54090ac23341003d1240c5490c341181a6624c6e2a01c933117c5b0a0445c180881c10c5026c6c2b8bcbc328da0e26cae25134571a090090c048309b0262086a0c1100a028e8351f87411070142b0c06b131061f2488a689903b148bc691b05c07040771f040392005832810232e958610d42c5b12c15101006b104ac08854000580002 (by decide +kernel)
  · exact packed 110 0x6b228ac1f0704c130c021050580711c343b8b4840e9624a220ce359181d1089c2502408200a488320a624224564f08cac33074682345c3300cb7360b06924068258302d319785715c1c4d9948617910362e0a04c0e09e301063e1846e340e4600e1322c07c82581b43b15100430ac0c160f42b2707e111100a548e85c1f8be6a1041640054152b16c6b0d4405612c650b17261118120f960ad278700f2f4bc3697c7c238b6120786a449306a0b9463c150a628948060083a14244b64f1744811110400c010211209d2d0200d2608859950971d8d055274841b04c772e0f44913c30450c42914116591404e078c8340c8120218c3627144740f0bc102fcdc508cc002680062 (by decide +kernel)
  · exact packed 111 0x50988bf26964332e0dc5c180881c10c5026c6c2b8bcbc3285a0e12cae4818c2006056341ec463900c9f361806f18c3c049446a0d8c802008d048998500c916320a44e451644f140f4311dc301b1249d2e0d01325c8459954981d820542748821034302d11048120104f100911103a5d018b6288505400946521a8a6448f01e0b8b64c1f06a36848bd238705f2b4bc0f83c4627972581941256184350b16c4b05440401ac412b0be1517016549a8441f87e3a0ac0a160442b271003d0ec0c5810c1f151326d18082340b0610e106390486e360f85e080762e004d2270a41d020d625220425891884338ee4a11c3a160b4210d04c07070142b0c06b131061f0208a4419000120002b (by decide +kernel)
  · exact packed 112 0x348e050988bf26964332e0dc5c180881c10c5026c6c2b8bcbc3285a0e12cae4818c2006056341ec463900c9f361806f18c3c049446a0d8c802008d048998500c916320a44e451644f140f4311dc301b1249d2e0d01325c8459954981d820542748821034302d11048120104f100911103a5d018b6288505400946521a8a6448f01e0b8b64c1f06a36848bd238705f2b4bc0f83c4627972581941256184350b16c4b05440401ac412b0be1517016549a8441f87e3a0ac0a160442b271003d0ec0c5810c1f151326d18082340b0610e106390486e360f85e080762e004d2270a41d020d625220425891884338ee4a11c3a160b4210d04c07070142b0c06b131061f0208a4419000120002b (by decide +kernel)
  · exact packed 113 0xfe3e2a476260cc77370bc1f0103c4f100911103a5d018b6288505400946521a8a6448f01e0b8b64c1f06a36848bd238705f2b4bc0f83c4627972581941256184350b16c4b05440401ac412b0be1517016549a8441f87e3a0ac0a160442b270e83d1240c5c0dce0301dc701dcc45e1a464040105427cb808864b0218862a2b8da378b0b0208922e2e0de148987a2489e1822862148a08b2c804271d0642704027210421b0680604028881811038218a04d8d85717978651b41c4d95c502688034014182984c5c0393a5a1781a5b91087289106311c343b8b4840e9624a220ce359181d1089c2505c084d0a4c12411a71238aa1b8709a1c8c802278d04499853119102b020486d99000228006c (by decide +kernel)
  · exact packed 114 0x73180200d040885c950500c9106414c48448ac9e119d866328d0599b84c2288a3e0140e2004c100613a34188666e1a86a04152722406e440e086281363615c5e5e1946d070c2570809a158281c018922e2e0de148987a2489e1822862148a08b2c804271d06427040ab210241b39cd8771a4e03102070010c0288505400946521a8a6448f01e0b8b64c1f06a36848bd238705f2b4bc0f83c4627972581941256184350b16c4b05440401ac972b02e152b882218b0b0368762a20086158182c1e8564e0fc2224014211d0da5b1783e020789e2003222104ba3a0ec370111c3923438609549a3882e48138520e8106b12910212c48c4219c772508e1d2205a1c868c9318d43f2b4b81982c00288005a (by decide +kernel)
  · exact packed 115 0x398c00a0692e442c0ae440e086281363615c5e6c194810703e731d07a088186a1b9b872188104e9a8101988034014182284c4c039663e3288a761b8ce34056662409a1a828b0218862a2b8da0b8b0972090015054ac5b1ac35101584b1942c5c984460483e582b49e1c03cbd2f0da5f1f08e2d8481e1a9124c1a82e518f054298a2520100208050e0301dc7039cc4331a48d36038031245c5c1bc29130f44913c30450c42914116590084e3a0c84e0813e421bc364f17404110bc401b43c1087c482d87e3a0ac0a2e04479270a6232205628090b932044190d4a83a0ec370111c3923438609549a3882e48138520e8106b12910212c48c4219c772508e1d2205a1c868c9318d43f2b4b81982c00288005a (by decide +kernel)
  · exact packed 116 0x20a8288505400946521a8a6448f01e0b8b64c1f06a36848bd238705f2b4bc0f83c4627972581941256184350b16c4b05440401ac972b026152c082248b8b837852261e892278608a188522822cb20109c74190641022c8434074832313433064684f19c29180ea371300e598f8ca229d86e338d048998332688c2500408170849b2203613150ae1f96823018d40b324b8378fcd0318ca0a2c0da1d8a8802183e062047a6c1cc5707136652185e0e0d8ba280cc1a370d43302021390f05111018480b02c1c1106414c483c8ac301196e4e05436771a4e031050700bcc01f84448028423a1b4b62f07c040f13c400644420974741d86e022387246870c12a934711e4903b8a438168ae4a13c1a04064003600074 (by decide +kernel)
  · exact packed 117 0xbc0303cb82007c23010e621100226a988bd288ec630cca02284c4c039663e3288a761b89e341126614c46440ac981207664238b608830611b91c3923438609549a388f2481dc52080b4b12501a1d1d0ce5396801068504d134e42a09407051282f1cc6c6c194810703e732007a1d818b0218862a2b8da378b0b0208922e2e0de148987a2489e1822862148a08b2c804271d064270409f210de1b260ba048888f1d820192e0a83c9108e2b8081a00870260784002160303c0e072180b736158692a0680a1006d3a01c33144282a004a3290d453224780f05c5b260f8351b4245e91c382f95a5e07c1e2313cb92c0ca092b0c21a858b62582a20200d6209585f0a8b80b0acd43c8fc200295a3a088ea4a11800040004e (by decide +kernel)
  · exact packed 118 0x3b188bc2704014400e03a240ce320f4060f0d489260d41728c782a14c512901c011b4280a0cca83a118402a8681d108c43b02c281e49c2988c881588024024c82b0a41d020202d2c49406874743394e5a0041a1413497390ca252505e398d8bc328be0e320ae498688d3891c5518438088e44e1b8960c060366b998912d9305d02444478ec100c9a05403488741ccb0181e070030c0211b05c0f07c0805c8c200840f0103c1f134b8400f43b031604310c54571b46f16160411245c371bc801302018328d0599b84c2288a3e0cc0e3b04cbd281aa63100a22898856088921004cd2501646d0917a470e0be569781f0788c4f2e4b032824ac3086a162d8960a88080358825617c2a2e02c2b350f23f0800a578e8003a80049 (by decide +kernel)
  · exact packed 119 0x7c9d8e4349e06c2c0c0741c00d181a0730408847950090c9303b1bc444f9744e0d8e84200820458c829139145913c503d0c4290c170491244c581bc6f1715c4110c58581b43b15100431340c0f0f40f2e0801f08c043988440089aa622f4a23b18c332808a131300e598f8ca229d86e278d04499853119102b260481d9908e2d8220c1846e470e48d0e18255268e23c92077148202d2c49406874743394e5a0041a141344d390a82501c144a0bc731b1786517c1c4715c040d14c381e43c131dc1d02058032a0680a1006d3a01c33144282a004a3290d453224780f05c5b260f8351b4245e91c382f95a5e07c1e2313cb92c0ca092b0c21a858b62582a20200d6209585f0a8b80b0acd43c8fc200295a3a088ea4a11800040004e (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
private theorem cases_120 (n : ℕ) (lo : 120 ≤ n) (hi : n ≤ 131) :
    ∃ a : ℕ → ℤ, Set.BijOn a (Set.Icc 0 (2*n)) (Set.Icc (-(n:ℤ)) n) ∧
      ∀ i : ℕ, 0 < i → i < 2*n → IsSquare (a i^2 - 4*a (i-1)*a (i+1)) := by
  interval_cases n
  · exact packed 120 0x11c7c069cc401081e020783e26970801e876062c086218a8ae368de2c2c082248b8b837852261e892278608a188522822cb20109c741909c10174843906c200f1a070170c0489302903994453b0dc671a0e5330504d25ce43289494178e6362f0ca2f838202b8661a03c022806488320a6241e4562e08c2b2707e111100a548e85c1f8be6a1041640054152b16c6b0d4405612c650b17261118120f960ad278700f2f4bc3697c7c23826121206a3a88888099ae620bcea5814c6b050e85d2b48c1d85cd43493652330b6060c00c361003c0b0104c110432a0e63b10006480e090281684031068721d06f3c0845110c183a0340d2d162670403a3b92879169342930490469c48e2a8c21c2b4721a0dc433b080330c00827850003b80063 (by decide +kernel)
  · exact packed 121 0x1663e3288a761b8ce341ca660a09a4b9c865129282f1cc6c6c194810703e732007a1d818b0218862a2b8da378b0b0208922e2e0de148987a2489e1822862148a08b2c804271d064370404d21016791004201808810f9b47720c283518c272e04c0710c081a0ccad3b0c2372387246870c12a934711e4903b8a410169624a0343a3a19c432d0840d1bc1872144c43c16874240684810040280e63810c064c0ec2c2a120440d0106813020301bc702103c661b09b181a85b0eca4569a4740b8d6462c0ba17828d729910751d4c42404c13110f8351b4245e91c382f95a5e07c1e2313cb92c0ca092b0c21a858b62582a20200d6209585f0a8b80b2a4d4220fc3f1d05605170223c93853119102b1404807990330c84001114344995c000d8003c (by decide +kernel)
  · exact packed 122 0x18221a8702a0580618042360b81e0b81008918202b86a1a05c023806c8f190825d1d0761b8088e1c91a1c304aa4d1c479240ee290405a589280d0e8e86710cb413034470601019020b84a9501b09960411245c5c1bc29130f44913c30450c44714140591b4245e91c382f95a5e07c1e2313cb92c0ca092b0c21a858b62582a20200d6209585f0a8b80b2a4d4220fc3f1d05605060224f938a8289103c0f498368d42c0185838290c828090902001010374a01018c9d3d0ec2304c606414c131117875264c4540dcc41a008743c4f04087c303b8801410c085e0cc0d3b176690e02e3e94811138982b1341426884dc3c93a42090b6418f82903994453b0dc671a0e5330504d25ce43289494178e636360ca408381f399003d0ec0c5810c00150006d (by decide +kernel)
  · exact packed 123 0x15814180893e4e2a0a2080f0812600e172206a1a878c829826222f0ea4c988a81b98834010e8789e0810f860770902814010340802054274883a0340d2d162670403a3b92879169342930490469c48e2a86e1c1d072208088f1d9105d1ac64430ac9b181a85b37ca44a1a4d93b02e13080c6689e88f119a057020b856990230d970491244c581bc6f1715c4110c58581b43b151004307c0c408f4d8398e60e250ca328d8971785025394e467134ec33194680a4dc4191414039763e3e0f640140443802c0c0c014180201e1c0661a05c02250644f0c1143111c50501646d0917a470e0be569781f0788c4f2e4b032824ac3086a162d8960a88080358825617c2a2e02ca9351703f0d4745f9e4861996046300804e180813603c2112c480d80c001380042 (by decide +kernel)
  · exact packed 124 0x1010380907c141104c0a4782f8c41c018922e2e0de11898ad248101b340c847970d12b8b023304f4128cca02384612154b24017430020de2c0642e5810c49151666d1e84e58118c0201386039cd8268846e3c8e84213820160c8321c026060e016238288322828072ec7c7c1ec80281d870220183c9f0972090015054ac5b1ac35101584b1942c5c984460483e582b49e1c03c012f01c5f0c43008804220c86a541d0761b8088e1c91a1c304aa4d1c479240ee290405a589280d0e8e867274b42f034bf221ac513b0dc671a0e5330504d25ce43289494178e636360ca40838c7398583d0ac9c1f84444029523a0507e4a9a8861593630350b66f94894349b27616c266d18c810a1e2770103e621e0a83a132342f06e09988c83a86a22220a626878001a8001a (by decide +kernel)
  · exact packed 125 0x15e3e268e23c92077148202d2c49406874743393a5a1781a5f910d6289d86e338d072998282692e721944a4a0bc731b1b0652041c639cc2c1e8564e0fc2222014a91d0b83f17cd42082c800a82a562d8d61a880ac258ca162e4c2230241f2c15a4f0e01e5d978792f8e0451e434128acf83d9a0503c0e04e180e73609a21370f256908d42d9be52250d26c9d85b099b46320428789dc040f988782a0e84c8d08e1b9286227860298c8c83a86a22220a642878581a9407c07c48360c415051403b110982e150170406a19028061b8704a1c810021a0303d100b323092272c0da0c8a86f2186017200582a810232e94059094246091c58199a27a23c466815c082e15a6408c365c12449131606f2945c029040a3e91e3c14c0e0b154110601c010400c0c0a0001c00010 (by decide +kernel)
  · exact packed 126 0x90260580826088059506c1d83e0a280622c090853e110350d43c6414c531113c7525064470c02b310d63710006620d0043a1e2782043e6d1dc130a17c632d0ec2d0e02b1f058130d40c048641e2d928521b82026908e73c938213c0d868180f83804a501e4f6380ac790d176450e0be569781f0788c4f2e4b032824ac3086a162d8960a88080358825617c2a2e02ca9350883f0fc74158142c0898e4e2047a6c1cc7307128651946c4b8bc28129ca723389a76198d6341f26e0d8a25c1f8101411040088305991849139606d064543790c300b9002c1540811974a02c84a123048e2c0ccd13d11e23340ae04170ad320461b2e09224898b03794a2e01482051f4171e050070dc04470e48d0e18255268e23c92077148202d2c4940687474338865a0381a23830000080069 (by decide +kernel)
  · exact packed 127 0x15820881a86a1e320a63c888f13a90007280f80f8906c188160a0887663950540c950740b080358d02b0191c37250c4070c0701901c0c2b07c68130d0301f070094a03c9ec70158f21a0c48a6617c840c1e06c01478529f4b0208922e2e0de11898ad248101b340c847970d12b8b023304f4128cca02384612154b24017430020de2c0642e5810c49151666d1584e5c11880081e2782043e6d1dc5b0a1b263250266f9d8d43495a52370b668908c63c9206e04070070a03703100012d4fc6e9fc681095a5e07c1e2313cb92c0ca092b0c21a858b62582a20200d6209585f0a8b80b2a4d4220fc3f1d056050b02263938811e9b0731cc1c4a194651b12e2f0a04a729c8ce268c866268d01b8088e1c91a1c304aa4d1c479240ee290405a589280d0e8e867274b42f034002200051 (by decide +kernel)
  · exact packed 128 0x2d4fc6e9fc681095a5e07c1e2313cb92c0ca092b0c21a858b62582a20200d620958190a8640b1300c630e0d137134792b084110a0a9350883f0fc74158142c0898e4e2047a6c1cc7307128651946c4b8bc28129ca723389a321983634026020ec0e4a09c0b231606d064543790c300b9002c1540811974a02c84a123048e2c0ccd13d11e23340ae04170ad320461b2e09224898b03794a2e01482781f4841e1986c0c4303c97c70228f21a094567c1ecd0281a0700d0c0481302c041304402ca8360ec1f051403116048429f0881a86a1e320a6298889e3a9283223860159886b1b858032a0682a100cf3a01219350b66f94894349b27616c266d18c810a1e2771083e379e042288860c1d01a06968b1338201d1dc943c8b49a1498248234e247154470e02c390fc2021004001f00080 (by decide +kernel)
  · exact packed 129 0x9e3e304d63e054b52b0f25f1c08a3c86825159e87b250a0261b075100b80b2a4d4220fc3f1d056050b02263938811e9b0731cc1c4a194651b12e2f0a04a729c8ce268c866268d01b8088e1c91a1c304aa4d1c479240ee290405a589280d0e8e867274b4080349822016541b0760f828a0188b024214f8440d4350f1905304c445e1d42b310d6370b006540d0542019e74024326a16cdf2912869364ec2d84cda31902143c4ee4007cb83c0ac102cc8c2489cb0368322a1bc861805c80160aa0408cba5016425091824716066689e88f119a057020b856990230d970491244c581bca51700a41348fa378f0c0288b0182f8e0118c8ac258ca162e4c2230241f2c15a4f1a01e6e978b5109007f0dcfc0700404031342834484791e4b837010601a07028020b018218802249827a0400038000c (by decide +kernel)
  · exact packed 130 0xbf218504d25ce43289494178e636360ca40838c7398583d08c9c2084432019103e220e02c060681412c402045469144051e14a7d2c082248b8b837846262b4920406cd03211e5c344ae2c08cc13d04a332808e11848552c9005d0c0084c8b0540b82e82304d63e054b52b0f25f1c08a3c86825159e87b250a0261b075100b80b2a4d4220fc351d0040513c184481d0c409604c14100340c00804170383c8c0689b8dc3c95a42350b66f94894349b27616c266d18c810a1e2770103e621e0a83a132342f06e09988c83a86a22220a642878581a9407c07c48360c40b051303b040a84e910740681a5a2c4ce0807477250f22d26852609208d3891c550dc384d0e4640100468244cc3206423191584b1942c5c984460483e582b49e3403cdd2f16a21200fe1b9f80a0085806158205991800138006d (by decide +kernel)
  · exact packed 131 0x10944262b84a1408c0616044c7271023d360e63983894328ca3625c5e14094e53919c4d2b0cc031a0611708e051d0667d9e889039f08108098759b05511a087d0807880200c8201b8780a0c85614064061b05c150403c9f09720900153b4ac2a1ac99410b4171b4585810c49151666d1c04e5e9183f189b8770f0686d980330d8447b33ce814864dc2d9a242318f2261b8761c044060307c271c06c190840806c743e87c800096a7e374fe34084ad2f03a0f1109e1e968380587a0a2908a38868e22f886242b9064d96095159403f0c4d43a0e435011303b040a83d910170693c3711c605899c100e8ee4a1e45a4d0a4c12411a710f8aa0b8703a048aa0408cba50164590916c4713c505c1bc2913154490bc303b984802581a162206a1a878c829826220b8ea5a18802081be52250d26c9d8000980063 (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
private theorem cases_132 (n : ℕ) (lo : 132 ≤ n) (hi : n ≤ 143) :
    ∃ a : ℕ → ℤ, Set.BijOn a (Set.Icc 0 (2*n)) (Set.Icc (-(n:ℤ)) n) ∧
      ∀ i : ℕ, 0 < i → i < 2*n → IsSquare (a i^2 - 4*a (i-1)*a (i+1)) := by
  interval_cases n
  · exact packed 132 0x1e0606d980330d8447b33ce814864dc2d9a242318f2261b8321c0620619c167117c431215c8326cb04a8aca01f8626a1c0721e8082b1b99c5716034801e020202088015478759f420119f06c224987da04740388e7a1846603014ac1719c68394cc1413497390ca252505e398d8d8329020e31ce6160f42327082110c806060f84e380d832108100d8e87d0f900012d4fc6e9fc681095a5e1dc1e5c13d004207e342f4ee380c4b323092272c0da368a85a219322c1502e76a08803592e561e42a2a104d83e0c8202b0b8140303c281906416c286c98c94099be76008d25a1482e0802662320ea1a888882981a1e2006a3b8582f25954610a4305c1244f1316c6f164505011c23090aa590e8ba0b8103e0491a1c304aa4d1c479240ee290405a589280d0e8e867274b4080349822016542007613828002280051 (by decide +kernel)
  · exact packed 133 0xf27c25c8240054ed2b0a86b265042d05c6d161604312454599b4701397a460fc62801dcb81a0ee842b49e3403cdd2f16a21200fe3e9f81b008841f1b074270200c19064701047c1180c2c0898e4e2047a6c1cc7307128651946c4b8bc28129ca723389a5619806340c22e11c0a3a0ccfb3d112073e10210130eb360aa23230fa380f0701014030370a064190e03c0604036cc01986c223d99e740a4326e16cd12118c79130dc190e031030ce0b388be21890ae419365825456500fc31350e0390f404158dcc82b9261a234e21f154170e074091540811974a02c8b2122d88e278a0b837852262a8921786077309004b0342c440d4350f1905304c44171d4b4310041037ca44a1a4d93b06a13200c6521705c0a0f2481dc52080b4b12501a1d1d0ce4e96810069304402ca8400ec270507245330a232030004000085 (by decide +kernel)
  · exact packed 134 0x733e05e850e8122a810232e94059164245b11c4f141706f0a44c551242f0c0ee612009606858881a86a1e320a6098882e3a96862008206f94894349b2760d4264018ca42e0b8141e4903b8a410169624a0343a3a19c9d2d0200d2608805950801d84e0a0e48a6614470061e080370a064190e03c0604036cc01986c223d99e740a4326e16cd12118c79130dc190e031030ce0b388be21890ae419365825456500fc31350e0390f404158dcc82b9261a234e236154580e1182015478759f420119f06c224987da04740388e7a1846603014ac1719c68394cc1413497390ca252505e398d8d8329020e31ce6160f42327082110c806060f84e380d832108100d8e87d0f900012d4fc6e9fc681095a5e1dc1e5c13d004207e342f4ee380c4b323092272c0da368a85a219322c1502e0ba08c13587415370ac250c0004300041 (by decide +kernel)
  · exact packed 135 0x3f158341701c280dc0c40004b53f1ba7f1a04236978590788c1f02ce84a11433051c24f330b663a18c4208864235906098c0c829826220b8ea5a18802081be52250d26c9d85b09990630002825990af3e904191ac787f214580d160781a080450e08d0f006512e0de14898aa2485e181dcc24012c770b02e35431020c1310c4005e343dd0e67134ec330746836cdc0c05508361a28423cf2070dc831210205030ee6c1f08c1011e5c344ae2c08cc13d04a332808e11848552c8745d05c081f0248d0e18255268e23c92077148202d2c49406874743393a5a0401a4c110432a0f23b0c806060f84e380d83204810278e8ca2f90a0c150d64ca085a0b8da2c2c086248a8b3368e0270548c0a8c4280386202280724a9a89b1f9542b12cb06d9ec180d9c060088a04b9c865129282f1cc6c6c194810718e730b07a1e93800088000b (by decide +kernel)
  · exact packed 136 0x379041e098d82e01820204f8419dc0402930243708068a100b3c8e83707c0c408f4d8398e60e250ca328d8971784425380e4581402c300be440f40e50084dd2f14e7f188ae2b8a05a0b8da2c2c086598a862368ca781041637054742b114382343c6d94470378da6e03c022406c8d3f190630002825990af3e904191ac7878214650d1946b1c4183817c7927070111345c2c83c460f816742508a19828e1279985b31d0c6210443211ac8304c606414c131105c752d0c401040df2912869224ec2684c2e138d83a13810060c832380f23e0ac066d0ecfb441547b26cb04a8aca01f8626a2687232008ce341ee660bc9a8621c181a2188005c983ba04801a8f61630096541b0a12a070311648c1f0248d0e18255268e23c92077148202d2c4940687474338e25a15c1a2c08cc13d04a332808e11848552c97c5d17c0855184000c00049 (by decide +kernel)
  · exact packed 137 0x626a2687232008ce340326629c9a3a0340d2d162670403a3b92879169342930490469c43e2a89e1c124124e0dc7c201965c290363f9b90c448fe0636d06550acfb2c2247b40d105f9ccd4319723a3e8d266990b83e83a42200760582846228b2741343e1603c5f1706a03210624b888d72985c752d0c42104077290da252504e05918b0368da2a168864c8b0540b9da82200d635958340a8b82008428030fc83120da05388ee701c838280da60150264687803289706f0a44c551245f0c17c611540811974a02c84a123048e2c0cc9d3d1082303060721b0bc1e102702b4be1d044c4270042807cec5e15c5707136650a05e398d821038383d374bc5a884803f96a7e11402661042b431545b044186013cb43e01844294704782d1e3c886842950a3206423191004b1dc2c0b8d50c408304c43100248d106439003e1c0f01d020000d00054 (by decide +kernel)
  · exact packed 138 0x6f2e106770380a2c890a41b826220b8ea5a18842081a25229c4a86204b02602080170601801099160a81705d04609ac7c0a96a56374be22114c83a02820320a8448d0b3378101f2cc8c2489cb03693a2a03886629e01f1a9584b1942c659847c049966a400e615908824295e3c21c32701f42f0d04a63270923082867299403f0a0285c99002348d83a13810060c832380f23e0ac066d0ecfb441547b36cb03f8ad0c418fe06291123f9b8490d8cc231604c541009c0c2106c23d08529e40c059683830088089f0aa278560c330b622a18b520900012d4fc6e9fc1c108425e1cc7a1401c9b1b0ae2f2f0ca0f838022b988760e8503c93838088f62e1141e2a1446d0f07013380c061140013914e4d1d01a06968b1338201d1dc943c8b49a1498248234e247154370e1343919004811a0ed33222872e0ba609e82519940471ac247196400188008a (by decide +kernel)
  · exact packed 139 0x3c8e80a1f8a82e048104a8980c11a228a4090e321989a3406e021f0723c0707c201965c290363f9b90c448fe0636d06550acfb2c1b47b0ad103c8ec34018423e378be00880803f96a7e1140266104e1431065b2009e1e8786d188bc0b16478401dc3b0d10a211502e0ba08c1358501526cac4a114b41c1b044214f86e9cc58048126a2b0c23d858c0258c06c254a816014372100079150581e0102d141d67d290aa2e180a71a13a0f2590a5f9d02c089b24e38c7a4922ca9420500726c6c2b8bcbc328760e0acae4e1242f0506253290ea3d8886d1b94059094246091cb8199ae7a22cba5f1343112134711e4903b8a410169624a0343a3a19c432d0840d084186f144bc391447024c643b0d4d42f0dc18364ec2d84cc83185014244c85c9a4280c9a0502c06086200a7261a2811084a5a148320801a622ccde0407cb323092272c0da4e8a8002180078 (by decide +kernel)
  · exact packed 140 0xb050140902d020f60b360ee0485858309ba6a214126c1ccb43e1284426c7014114c12b02e15150d642a083b0b8d42107034431409b1b0ae2f2f0ca1d8382b2b93849174146914c471617e7f0f87e409004500998413850c4196c80278b21e25862560b902341da664450e5c174c13d04a332808e2d848ad2c8c005300a8529b0a02595a323989a669e02d3e8e0370dc04470e48d0e18255268e23c92077148202d2c4940687474338865a0981a27830430ca20750b0b888230b0182188029c9868a044212968520c82006988b3378101f2cc8c2489cb0368e62a14886538d09d0792c852fce816044d9270d23d3d11601888f93497451395083b0d4d42f0dc18364ec2d84cc43182014400c01d1c07f450fe23290363f9b90c448fe0636d06550acfb2c1b47b0ad103c8ec34019323e048be3e0e822041a042068c8591f85c130683c1e4404001c003900079 (by decide +kernel)
  · exact packed 141 0x1288d0b050140902d020f60b360ee0485858309ba6a214126c1ccb43e1284426c7014114c12b02e15150d642a083b0b8d42107034431409b1b0ae2f2f0ca1d8382b2b93849174146914c471617e7f0f87e409004500998413850c4196c80278b21e25862560b902341da664450e5c174c13d04a332808e2d848ad2c8c005300a8529b0a02595a323989a669e02d3e8e0370dc04470e48d0e18255268e23c92077148202d2c4940687474338865a0981a27830430ca20750b0b888230b0182188029c9868a044212968520c82006988b3378101f2cc8c2489cb0368e62a14886538d09d0792c852fce816044d9270d23d3d11601888f93497451395083b0d4d42f0dc18364ec2d84cc43182014400c01d1c07f450fe23290363f9b90c448fe0636d06550acfb2c1b47b0ad103c8ec34019323e048be3e0e822041a042068c8591f85c130683c1e4404001c003900079 (by decide +kernel)
  · exact packed 142 0x3471e88b22c445f9a42c1e97e4e258224e9d0a7428a40f1cc685810c49151666d0204e599180d0f8646f2d0c421040d12914e2543102581311040028302d1186e19085141367519032118c8ac2581216160c26e9a885049b0732d0f84a1109b1c05045304ac48854643583e720a00e1b8088e1c91a1c304aa4d1c479240ee290405a589280d0e8e86710cb4210340f0617451395083b0d4d42f0dc18364ec2d84cc43182014400c01d1c109450aa23230fa040f044100100422c486b934b82e9827a094665011c5b0915a591800a721509c361ee781a02e7e9f80b1b82c791f08409020991d0685f1e47c1580cda1d9f6882a8f66d9607f15a18831fc0c52224cb371241b3e4b8361dd0f411220b3591a0e06886281363615c5e5e1943b0705657270922e828d22988e2c2fcfe1f0fc812008a013308270a18832d9004f1643c4b0c4ac1720468114cc49a1c001080026 (by decide +kernel)
  · exact packed 143 0x7518ca0330a0701f0402c8306c3ba1e82244166b2341c0d10c5026c6c2b8bcbc328760e0acae4e1245d051a45311c585f9fcbc1f9c840144f88123c030e0907318cec2f04c270a0ae6f0190e188600f0092c1930cc8611f49b1c05045304ac48854643598a720e40e1f154ec470c430300bc2b0103a310688a138500d008ac131cc603850c4196c80278b21e25862060b806340d83a02810118c8ac2581216160c2399a83b048101f2cc8c2489cb0368e62a14886538d09d0792c852fce816044d9270d23d3d11601888f93489c513ed085888ccc3a9fa7e02c6e371e4942108410344a453894b6409aa4c2c86a3fa30a71c93817390f0301b0ad2a0b605280b212848c1239703335cf445974be2686224268e23c92077148202d2c49406874743393a5a1601a621105c1e1be80074421a17c791f05603368767da20aa3d9b6581fc568620c7f031488932cdc1306c002e00041 (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
private theorem cases_144 (n : ℕ) (lo : 144 ≤ n) (hi : n ≤ 155) :
    ∃ a : ℕ → ℤ, Set.BijOn a (Set.Icc 0 (2*n)) (Set.Icc (-(n:ℤ)) n) ∧
      ∀ i : ℕ, 0 < i → i < 2*n → IsSquare (a i^2 - 4*a (i-1)*a (i+1)) := by
  interval_cases n
  · exact packed 144 0x13cde5e23c84101083c030d8278604500998413850c4196c80278b21e25862560b89e34086662104642020bc3e17e4011c7e691fc5d16138530ac141d924bc2b8ae0e26cca430bc1c1b1ac502443487a346c059f282248ee65970a40d8fe6e431123f818db419542b3ecb06d1ec2b440f23b0d0060e8f8df2f8502144100201c0a73c0fe171007292230d42208e902b4b221014c92a0e4872508421040d12914e252d9022d9307c1a84a123048e5c0ccd73d1165d2f89a188909a388f2481dc52080b4b12501a1d1d0ce21968420684e0c00ca27a1a469111b28b0b07a5f938960893a7429d0a2903c731a1604312454599b40813876461cc3e2c02409351586108c2c3212c9b1904219330ea7e9f8d11b960793e1080187048399b27616c266418c000a18664308fa4d8e02822982562442a321acc539072070f8aa7623862181805e158081d188344509c28068040a09800300003a (by decide +kernel)
  · exact packed 145 0xc28084e42114443060e80d034b45899c2a0e9684a128401e9a8561682e042685218920be389162435c9a5c174c13d04a331f08e2d848b61a94e4c3450221094b42906410034c4599bc080f966461244e581b473150a44329c684e83c964297e740b0226c938691e9e88b29c44761a4983e1a86000c38241ccd93b0b613320c600050c3321847d26c7014114c12b0f2153f0d6038993848a228a4090e5619896340b22e2006241878e1279985b1150c409043e0097e4011c7e691fc5d16138530ac141d924bc2b8ae0e26cca430bc1c1b1ac502443487a346c059f282248ee65970a40d8fe6e431123f818db419542b3ecb06d1ec2b440f23b0d0060e8f8df2f8502134100561c0261e0f83a0581005908793c938370f030301b0ad2a08e05350b29224040220fe8c29c725305cc13c22a8f0f84648a10ac3084616190964d8c8210c8d875084fc080241b01072070f8aa7623800180005e (by decide +kernel)
  · exact packed 146 0x5822006141443600024c81e18664308fa4d8e02822982561e42a7e1ac071327091445148121cac3312c681645c400c4830f1c24f330b622a18812087c012fc80238fcd23f8ba2c270a6158283b249785715c1c4d994861783836358a0488690f468d80b0a5047c1dc700c110801fc5019084ec2f07c300e51c589546a0386a5c364c62404c033b1a8732603876180a73e1e8691a4446ca2c2c1e97e4e258224e9d0a7428a40f1cc685810c49151666d0204e599180d0f8646f2d0c421040d12914e252d9026a930b21a8fe8c29c724e05ce43c0c06c2b4a82d814a02c84a123048e5c0ccd73d1165d2f89a188909a3882e48158521e8104a169686a0a840589280d0e8e86710cb42103421061bc511d0e47f1c094012849000d248aa3c3e11922842b0c21185864259363208432661d4fd3f01637058f23e10812041323a0d0be3c8f82b019b43b3ed10551ecdb2c0fe2b431063f81800448006e (by decide +kernel)
  · exact packed 147 0x4024c5822006141443600024c81e18664308fa4d8e02822982561e42a7e1ac071327091445148121cac3312c681645c400c4830f1c24f330b622a18812087c012fc80238fcd23f8ba2c270a6158283b249785715c1c4d994861783836358a0488690f468d80b0a5047c1dc700c110801fc5019084ec2f07c300e51c589546a0386a5c364c62404c033b1a8732603876180a73e1e8691a4446ca2c2c1e97e4e258224e9d0a7428a40f1cc685810c49151666d0204e599180d0f8646f2d0c421040d12914e252d9026a930b21a8fe8c29c724e05ce43c0c06c2b4a82d814a02c84a123048e5c0ccd73d1165d2f89a188909a3882e48158521e8104a169686a0a840589280d0e8e86710cb42103421061bc511d0e47f1c094012849000d248aa3c3e11922842b0c21185864259363208432661d4fd3f01637058f23e10812041323a0d0be3c8f82b019b43b3ed10551ecdb2c0fe2b431063f81800448006e (by decide +kernel)
  · exact packed 148 0x160ee6e1d074061ce6802c6e161e495210bc051e4a8631640b0a2426d0b1267ea380d0f8646f350c41f04127392848f2512449240310114e252d9022d9307c1a84a123048e5c0ccd73d1165d2f89a188909a3882e48158520e81010169624a0343a3a19c9d2d0bc0d2dc887094448319da7e290363f9b90c448fe0636d06550acfb2c1b47b0ad103c8ec34019323e048be360e80a04046322b096488583e309a6842604640948933a87c092305c190c07f2f07c211c45016044d9270d23d3d11653888ec349307c350c0018704839912761c4261109ca34a14e851481e398d05c219122a170327c1b0a4100fe8c29c722005d103c1e07039100319708f2a8a0073207861990c23e936380a08a60958790a9f86b01c4c9c2451145180871e4cc400c4830f1c24f330b622a18812087c012fc80238fcd23f8ba2c270a6158283b249785715c1c4d994861783836358a0488690f4690c0b3b10443060003500046 (by decide +kernel)
  · exact packed 149 0x1343919004811a111332708746d145ba44b0358f22632c8a66104e1431065b2009e458782b18a388d3c0b868200ac380f43c2e0742c0c0d84411038218a04d8d857179786509c1c2115c33360b2151a00a60978253193849174146914c471617e7f2f07e12100ff3e19a37438fa6a9e05a3a918420b8100f928683485a221442e1402ccd231904b3a50402934d62e93e1c24cf22017c5f0d098091fcac3c8b49a148be48354e21c0344432070841104000010271218a5117846849d07f109f8950e45c7b19c2f1407c8f350e4190400d311fa6f0b03e90a380b4998c6d14428619648c089ca6a2a8f66d9607f15a18831fc0c52224ed370241b390fc17240791f0860326076681507b221da731d00e609e825198f84716c245b0d4a7261a2812704a68948943b92e5a1c43a640f4fb271148b1bd18060045b0b16c550c41879184c4490dc6017c642e06473150a44329c685183c22428e2942244e3704c003b00018 (by decide +kernel)
  · exact packed 150 0xcf28848632d4cc0685c5c27946420e01a221903842068200d40843054f94a0ae2f2f0ca1d8382b2b93849174146914c471617e7f2f07e12100ff3e19a37370fa6a1e09822086541cc762000cc01c070502e1103d0c0ac1d1a03c3c0e08e2002b2e1168d11062238784b09908270cc6c6b1749f0e12679100be2f8684c048fe561e45a4d0a4312417c712744864134cd410504b2ac8c3f02d13340a0730152c2408c310114e252d9022d9307c1a84a123048e3a0cc813d0800707c44171a49c2506c08344a44a1dc972d0e21d3207a7d9388a458de8c010021d858aa3aa12741fc427e25439171ec670bc501f23cd43906410034c47e9bc2c0fa428e02d26631b4510a1865923022729a8aa3d9b6581fc568620c7f03148893b4dc0906ce43f0a4901dc7c128143a1c9a85e08830339d8a7428a40f1cc682e10c5f150dc193106479180f3490da61300aa2403117362708746d145ba44b0358f22632c8a6610400430005b (by decide +kernel)
  · exact packed 151 0x4b170b41d0a03434100080c03028068200d40843054f94a0ae2f2f0ca1d8382b2b93849174146914c89161de7f1e81e839c05313990971e4cc400c4830f1c24f330b665a187920960452dc4c8d9ad3848a2e8a1210e601b06d061e6553c8c262248ee30012322dd1a3618c731501e19330963d8d8fb408e807304f4128cc7c238b6122206a6a130e01e218880e1086a9905f06934711e4903f8a44c168be5610012498689f2f9ac790143845974a22690224170a2289182d058d01707c44171a49c2506c08344a44a1dc972d0e21d3207a7d9388a458de8c010021d858aa3aa12741fc427e25439171ec670bc501f23cd43906410034c47e9bc2c0fa428e02d26631b4510a1865923022729a8aa3d9b6581fc568620c7f03148893b4dc0906ce43f0a4901dc7c128143a1c9a85e088306e9d8c84298a420108660a08bc1f848403fcf8668dcdc3e9a8782608821950731d87403174701384c481280a021404689a58003980068 (by decide +kernel)
  · exact packed 152 0x258b85a0e8501a1a0800406018140341006a042182a7ca505717978650ec1c1595c9c248ba0a348a6448b0ef3f8f40f41ce02989cc84b8f2662006241878e1279985b32d0c3c904b02296e2646cd69c245174509087300d836830f32a9e4613112477180091916e8d1b0c6398a80f0c9984b24c6c8ca047c0b9b898350a86e110cd3c1fe7d0906e5e1f0c1200083f315046410cdd2104485350ec1d060252f0ee391480a720f812481da7e290363f9b90c448fe0636d06550ace52c1187b30cd428844c62c81614484da1624cfd4701a1f0c8de6a1883e0805e723d91e1c8a0fc338fe2e4252a550843b3a008751bc2c45004fb461908b1c49c4b8f4940e9a25a0d8ee4e1482e0403e4a100d24088874039827a094663e11c5b091103535098700f10c4407084354c82f8349a388f2481fc52260b45f2b0800924c344f97cd63c80a1c22cba5113481120b8512ac8c3f02d13340a0730152c2408c27010ba250e826398e000018003b (by decide +kernel)
  · exact packed 153 0x1542928c983a2346d0b1261733102078d87d258dc193106479180f3490da61300aa2403117362708746d145ba44b0358f22632c8a66104e1431d25b2e09e6a210801a0e050140602e080580e15a3c0744a4a1dc0b2d0701d09c044c86cc0318da7e1f06a12848c1238e833204f42001c8b1117e693207a11938dc4592e3a170a2559187e05a2668140e698a58611190c99354c83c834be388aa2428c9a34024092b1b05f02434331e4e54606e130c8ba4e1282e0402852149203b8f8250287439350bc11060dd3b19085314840210c43410fe3f0f00212100ff3e19a37370fa6a1e09822086541cc761400c101c1f08000890831b8101502098299103c878c8188a66641d2e3d09cef381120f348fe2e8b09c298560a0ec925e15c57071f2652185e1aa50580a8b004394b8428b50c448fe0636d06550ace52c1187b30cd428844c62c81614484da1624cfd4701a1f0c8de6a1883e0805e723d91e1c8a0fc338fe2e4252a55084003a00075 (by decide +kernel)
  · exact packed 154 0xa01d9404c28ca85f0f4b1221988103c6c0292c300c80e020382e568f02d1286c77270a41902037251ca5d1982604a30d83c8121a1a0be5195855049444d204482e144ab230fc0b44cd0281cd314b0c223219326a9904506890713bd344e0a4092d1c26304836721f852480ee3e0940a1d0e4d42f04418374ec64214c52100843305045e0fc24201fe7c3346e551f4133c0761d0980208078104420c98008547c1b81024050801b4701b80c7c1a84a123048e3a0cc813d080072b444549a50045876162a8ea849d07f109f8950e45c7b19c2f1407c8f350e4190400d311fa6f0b03e90a380b4998c6d14428619648c089ca6a2a8f66d9607f15a18832140c72a2458168b05c0d40843054f94a0ae2f2f0ca1d8382b2b93849174146914c31161607f2e49c640c4533320e971e84e389c034078a01c1c040400c0d428170343a5087093ccc2d996861e48258114b7132366b4e1228ba2848439806c1b41879954f230988923b8c02d8c800468003a (by decide +kernel)
  · exact packed 155 0xb8ec6a46938520c81009928982e8401c224780f05c5b260f835094246091c74199da7a17c0e281cc054b090230c4041b894b2409ca5c2145a862247f031b6832a856729608c3d9866a14422631640b0a2426d0b1267ea380d0f8646f350c41f0402f391ec8f0e4507e19c7f17212952a842919d09f3a9189904008380802818172501cc32041a42b0b036010d82a55920990da1c634e0fc70240a14c12a2f0e84e521b86e1c0be361d05251888fe258089a1a9104187866098128c360f204868682f94656154125f13479121aa710c01a4c1912b4a136033212e4b9989218988323c8c079a486d3098055120188b9b13843a368a2dd22581ac7913196453308270a18e92d9704f02108368d04302960392fc7c4a1dc972d0e21d3207a11938dc4592e3a170a23691856059702a3a1005e1a0d42a1b844334f07f9f4241b9787c30480020fcc541190433748411214d43b134183e4bc13a6cbc328760e0acae4e1245d051a45322458779fc000780070 (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
private theorem cases_156 (n : ℕ) (lo : 156 ≤ n) (hi : n ≤ 167) :
    ∃ a : ℕ → ℤ, Set.BijOn a (Set.Icc 0 (2*n)) (Set.Icc (-(n:ℤ)) n) ∧
      ∀ i : ℕ, 0 < i → i < 2*n → IsSquare (a i^2 - 4*a (i-1)*a (i+1)) := by
  interval_cases n
  · exact packed 156 0x25138779c089079a47f174584e14c2b05076492f0ae13838f9329349b350bc11060dd3b19085314840210cc1411783f090807f9f0cd1b9b87d350f05e110e82a1706815900368a85c0592e46370a2118e8c8458e24e25c7a4a074bf2d1607710c7c368e40802970343a5087093ccc2d996861e48258114b7132366b4e1228ba2848439806c1b41879954f23098892248c04b8c8c818936664ad2e4c00c304a1aa641e41a5f1c455121464d1a01204958d82f8121a198f241a306a098081e3f91051a6874258be221b852520d83a1c12a6e2844e700bd384c21c90264fc5598c360d836480ac2a04004730b172690a0323814010181182027c0891a64aa3aa12741fc427e25439171ec670bc501f23cd43906410034c47e9bc2c0fa428e02d26631b4510a1865923022729a8aa3d9b6581fc568620c85031ca892c85a1b970314089025014042808c5f4b1da731d00e609e825198f84716c240f0d48926040172607809870322e9384a1a8100b94800468003b (by decide +kernel)
  · exact packed 157 0xb01d50120321c1184e0e82041cf84b83cdc4592e3a170a228918410584c17334a8410f4d43906410034c47e9bc2c0fa428e02d26631b4510a1865923022729a8aa3d9b6581fc568620c85031ca890085a5c97065179785709c1c7c9949a4d9a85e088306e9d8c84298a420108621a08c51f930014d53491a64aa3aa12741fc427e25439171ec67304509ca3cd434998982406840100c72801627410ee75968a03e9da6e12036619f8e8319a0380e1001f1e00f0b050070d404418e45c1b8ce3e0342a320a44d090a83b2444437065304b160681a9104187866098128c360f204868682f94656154125f13479121aa710c01a4c1912b4a136033212e5c998b0188624e348fe2e8b09c298360a07c92881cc891522e9d16046609e8411992447114086612cb11b13481214882c094981e0261c0c8ba4e1286a04076523b91a620c8f2301e6921b4c260154480622e6c4e10e8da28b7489606b1e44c65914cc209c2863a4b60d13c0d420ca350700a460c0002600048 (by decide +kernel)
  · exact packed 158 0x324822a9e0a44e8e1dc04282389c0b0983c9e089149401b3acdc911f4ac2d074980ec24100145018128401b41879954f230988923b8c01d8c86a46938520c81009928982e8b01c214784d094b122198811146c4912c410218247160668b9e88911a209d07c540d9cc9c248ba0a348a6188b0b03f9724e320624d9992b4b930030c1286a990790697c711544851934680481256360be04868663c9068c1a8265807930440dc683d52c4a8649231a0e7c25c1e6e22c971d0b8511448c1682c500b89e222087208058c8240c03818100400806e081727e2bc76040f4fb39034353a5087093ccc2d996861e48258114b7132366b4e1228ba28124394a6c1702a228f8931b8e00740cc4609a4f647872283f0ce3f8b9094a9542148ce89a9d4984c98a9a10c02020fcc541190433748411214d43b134183e4bc13a6cbc328ca0e2e4ae010bce52e10a2d431123f818db419542b394b0461ecc3350a211318b2058512136858933f51c4487cc83784034034a839074000100070 (by decide +kernel)
  · exact packed 159 0x1c8d09c248ba0a348a6188b0b03f9724e320624d9992b4b930030c1286a990790697c711544851934680481256360be04868663c9ca8c0dc26191749c250d4080eca477234c4191e4603cd2436984942a8b00c3508084930984c98a9a10c02020fcc541190433748411214d43b134183e4bc13a6cbc328ca0e2e4ae010bce52e10a2d431123f818db419542b394b0461ecc3350a211318b2058512136858933f51c1887c9a3798e503144e171dd0c4f17c303acdc911f4bc2d1749827444188dd404f9f0683392045988c11c95829221382e080580e1463c1d44a361a469090fe1b3d91e1c8a0fc338fe2e4252a550843b3a1cc752602c201c0f73c12c17420fc0812088400ac381643c1c874781d86a020207a7d9c81a1a9d2843849e6616ccb430f2412c08a5b8991b35a709145d140921c333604a150b00a1a040d02a13a44440e6448a9174e8b023304f4208cc922388a04330963d8d8b34080c073b07c5f220f54b12a19248c6839f097079b88b25c742e14400230000b (by decide +kernel)
  · exact packed 160 0x1e036500c0d4380e444288b41e0485e24076161583a44078d01c230801ccf0619f440029404c334a8040f4fb39034353a5087093ccc2d996861e48258114b7132366b4e1228ba2812438f66c1302a4e888311ba809f3e0d0672408b3104639288524e0093e5018a9e31cee4d09c31281fa6f0b03e90a380b4998c6d14428619648c089ca6a2a8f66d9607f15a18832140c72a2402169725c1945e5e15c27071f265269366a178220c1ba763210a629080421886823147e4c005354d246992a8ea849d07f109f8950e45c7b19cc1142728f350d266260281a128401b41879954f230988923b8c01d8c86a46938520c8101b928e52e8cc13025186c1e4090d0d05f28cac2a824be268f224354e21803498322569426c066425cb933160310c49c691fc5d161385306c140f92510399122a45d3a2c08cc13d082332488e22810cc258f6362cd020301cec1f17c883d52c4a8649231a0e7c25c1e6e22c971d0b8512048c2f82c6e1d9d87e0b820621b8884e0b82016038298f0001280017 (by decide +kernel)
  · exact packed 161 0x120342acb8180ec51230820b0982e66950081e9f6720686a74a10e1279985b32d0c3c904b0228f226304d63e054092b1b05f02434331e4e54602a13420ba601b11b4e0d21d348fe2e8b09c298560a0ec925e15c27071f265269366a178220c1ba763210a629080421886823147e4c005354d246992a8ea849d07f109f8950e45c7b19cc1140368f1b0d22e848a40d8fe6e431123f818db419542b394b0461ecc3350a211318b2058512136858933f51c1887c9a3798e503144e9f1dc9c4f144a008c04458a4ce1c9f06250120189a09d4f974370d044012611f4b0ae250490e4c9205d049b85125c7483a2c68079587c07098128c03502930071551484a44280c9a0781e1003b0e0740b1583c29ce06091c5819a2e7a22446882749d15144732fc884e0bc033f0982d060083a0808d0e1e06335cb4119f4b62a8620c3c8c262248ee30076321a91a4e148120407a4a325426612c391b0dc812307c11040832717c4d1e4486a9c43006930644ad284d80cc84b8f2662986234078004400040 (by decide +kernel)
  · exact packed 162 0x421a52820907e82a88f0319ae5a08cfa5b15431061e46131124771803b191908d05ca43f8ec4c049584415c405b9a4780d9064e2f89a3c890d5388600d260c895a509b01990971e4cc400c4830f1c24f330b665a183d208b0450100834070ac180d04c41cf84b83cdc4592e3a170a228918410584c17334a8040f4fb390a03544108508d11f43804250d12c5d2609d11062375013e7c1a0ce481166208c72510a49c0127ca03153c639dc9a13862503f4de1607d214701693318da28850c32c91811394d4551ecdb2c0fe2b4310642818e5448042d2e4b8328bcbc2b84e0e3e4ca4d26cd42f04418374ec052148c21024080f49464a84cc25992360f902761b852080227e3d91e1c8a0fc338fe2e4252a55085233a26a75261324ca681e0095026341100c1002a2402e120d40a4c01c5545212910a032681e078400ec381d02c560f0a73818247160668b9e88911a209d07c540d9cc9c248ba0a348a6348b11b3f9801d421380a9b0e52e8cc13025186c1e4090d0f85f304ac2785400358003e (by decide +kernel)
  · exact packed 163 0x74138f828040983c8f052858213c9ec8f0e4507e19c7f17212952a842919d1353a930993153421804041f98a82320866e90822429a876268303f979214d940153850c7496c1a279f6840206a0b9c8731e8500726c6c2b8bcbc3285a0e3e4ae5a18ccd4b03e192c08a5b8991b3582c911f11443080bb0d21a870a14251958550497c4d1e4486a9c43006930644ad284d80cc84b92e6624862620c8f230062922d8c211830d72a9187d10cb42885c5c0592e46370a24b8e907458d00f2b0f83413094180041c480dc091b114511583c29ce06091c5819a2e7a22446882749d151a0730d08868150a0082208050120909a0b24f9068c1a82634078d044030401689010848670d8b80522cc4118e4a21493802409407da78a7208645d270943502017290468d1c8760b810861ba369c1a43a691fc5d161385315c14651245f1c1c0810f4445f97c26139ca5c2145a862247f031b6832a856729608c3d9866a14422631640b0a2426d0b1267ea38890fa246f04c686428ce93f056253a0d25a8f8003b8004b (by decide +kernel)
  · exact packed 164 0x3c94874138f828040983c8f052858213c9ec8f0e4507e19c7f17212952a842919d1353a930993153421804041f98a82320866e90822429a876268303f979214d940153850c7496c1a279f6840206a0b9c8731e8500726c6c2b8bcbc3285a0e3e4ae5a18ccd4b03e192c08a5b8991b3582c911f11443080bb0d21a870a14251958550497c4d1e4486a9c43006930644ad284d80cc84b92e6624862620c8f230062922d8c211830d72a9187d10cb42885c5c0592e46370a24b8e907458d00f2b0f83413094180041c480dc091b114511583c29ce06091c5819a2e7a22446882749d151a0730d08868150a0082208050120909a0b24f9068c1a82634078d044030401689010848670d8b80522cc4118e4a21493802409407da78a7208645d270943502017290468d1c8760b810861ba369c1a43a691fc5d161385315c14651245f1c1c0810f4445f97c26139ca5c2145a862247f031b6832a856729608c3d9866a14422631640b0a2426d0b1267ea38890fa246f04c686428ce93f056253a0d25a8f8003b8004b (by decide +kernel)
  · exact packed 165 0x7a073689658910f647872283f0ce3f8b9094a9542148ce89a9d4984c98a9a10c02020fcc541190433748411214d43b134183e4bc13a6cbc328ca0e2e4ae010bce52e10a2d431123f818db419542b394b0461ecc3350a211318b2058512136858933f51c4487d12378263432146749f82b129d06910c7c8a9dc02139389e28940118088b1499c393e0c4a024121341649f395181b84c322e9384a1a8100b94823468e43b05c08430dd1b4e0d21d348fe2e8b09c2981a0a28c9270204b1111fc5f24d487b18cac09244983acb4141f46f3708a1506036380c030080b840228384507914511583c29ce06091c5819a2e7a22446882740b1520c732f09c07220671b02605320624d9992b4b930030c1286a990790697c7115448519342804a1a562ed424321c7c0d02c2046d145ba44b0358f22632c8a66104e1431d25b0689e7da10081a99a720987a20950510b8b80b25c8c6e144971d20e8b1a01e941f0fd26016a5318f2040589828190483407084200843c1806c1b41879954f230988921b8c0578c8000c80096 (by decide +kernel)
  · exact packed 166 0x9b25190433748411214d43b134180f4bc8026c731b178651941c5c95c02179ca5c2145a862247f031b6832a85625961113d95c1b3912c631200b2722073224548ba7458119827a29c665611ce4380183c300d8580c0c028000801608001020340f0f81c1642086a1c285094656154125f13479121aa710c01a4c1912b4a136033212e4b9989218988323c8c018a48b6308460c35caa461f4432d0a217170164b918dc2892e3a41d162503d4b3e1fca54514c2b0e06d370dc152f0342f22124510bc2010d04628fc9800a6a9a48d32551d5093a0fe213f12a1c8b8f633842282951e791e4200b2207807930619a8510898c5902c28909b42c499fa8e2243e891bc131a190a33a4fc15894e8348863e454ee0109c9c4f144a008c04458a4ce1c9f06250120909a0b24f9ca8c0ec263b17491220e6192c09650130cd2a0103d3ece40d0d4e9421c24f330b665a187920960452dc4c8d9ac984886a8a05c0e1801493091fc632c5487017ca31101a81270922e828d2298d22c46cfe43074174e0e43708c080b8ec004680052 (by decide +kernel)
  · exact packed 167 0x2c8a1153b804272713c51280230111629338727c1894048242685813e48230eb520240b45ca8842645b51126470d80a6393029478f43f08c080b8ec6a46938520c81040928d52e8601b3a0f08d1c00b2b192a133096228d9214090c3746d3834874d23f8ba2c270a60d8281f24a2073224548ba746c118c67a1bc2e5404c4741212952a842399d0b53a884011d08c6f2208a091785a3093004088861e1101a280903020050100a010140604a1006d061e6553c8c262248923012e32320624d9992b4b930030c1286a990790697c7120c485e13411271445f1b4386410cdd2104485350ec4d060f92f04e9b2f0ca32838b92b8042f394b8428b50c448fe0636d06550ace52c1187b30cd428844c62c81614484da1624cfd471121f448de098d0c8519d27e0ac4a881a4e51f1d6a7158c64091017038103d3ece40d0d4e9421c24f330b665a187920960452dc4c8d9ad3848a2e8a0490e6d9b0560aa286e3f870a5a984a52a0e7c25c1e6e22c5d1d0c651000123e878190c9f47d2312c63140210b1b87940534118cc00338002e (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
private theorem cases_168 (n : ℕ) (lo : 168 ≤ n) (hi : n ≤ 179) :
    ∃ a : ℕ → ℤ, Set.BijOn a (Set.Icc 0 (2*n)) (Set.Icc (-(n:ℤ)) n) ∧
      ∀ i : ℕ, 0 < i → i < 2*n → IsSquare (a i^2 - 4*a (i-1)*a (i+1)) := by
  interval_cases n
  · exact packed 168 0x3ecce18284ab2d0ba09370a24b8e907458940f52cf87f2951453154383fcdc7092c48439806c1b41879954f23098892248c04b8c8c818936664ad2e4c00c304a1aa641e41a5f1c483121784d0449c5117c6d0e190433748411214d43b134183e4bc13a6cbc328ca0e2e4ae010bce52e10a2d431123f818db419542b394b0461ecc3350a211318b2058512136858933f51c4487d12378263432146749f82b12a20693947c75a9c56319024405c0e040f4fb39034353a5087093ccc2d996861e48258114b7132366b059223e2283a100721a0e42a1e06c7d0f032193e8fa46258c62814a16084f26123c21141743f1d02421220b5230e6012a8ea849d04710950951bd043184c6c0ba2e7a22446882741f1503673270922e828d2298d22c46cfe43074174e0e43708c080b8ec6a4693852188101b9292a408202e04150612604c111603c1802088200d83815078360903b0c0cd4d1183315080499305b02a104745d4409264eb2a1200b5814890a31404f9f0683392045988231c94429270049f280c54f14a772104e528d8002e80056 (by decide +kernel)
  · exact packed 169 0x1f8671fc5c84a54aa1095a74434ea0608d3c4c058a4434f03a04d4b4b27a774293e7a2780e240de5604032378883c049ae5a08cfa5b15431061e461311244918097191903126ccc95a5c980186094354c83c834be38906242f09a08938a22f8da1c320866e90822429a876268307c978274d978651941c5c95c02179ca5c2145a862247f031b6832a856729608c3d9866a14422631640b0a2426d0b1267ea38890fa246f04c686428ce93f05625440d2728f8eb538ac63204881281c261e882541442e2e02c97231b85125c7492a2cb0078429a478f24605942540e0623c9181404920340408044140280c1003816020341205c140dd200be5d4413a0f8a81b3993849174146914c69162367f2183a90a70451b998813246c1e92c12509384a1a8100b94823468f43b0a408638fc36479264c0cc0a5111d1c3d054280fd4442264570f02a1b2c8722a0681a440026e11c2a20004381e1da7c318668b9b13843a368a2dd22581ac7913196453308270a18e92d8344f3ed08310d4f43909c1016d0406aa4501382602004527f294005300038 (by decide +kernel)
  · exact packed 170 0x4438e6a62606640040e4380603c444d82d89c345483e820342a0d004ac010aca84d1540b0811b4516e912c0d63c898cb22998413850c7496c1a279f6840206a0b9c8811e8ac073ac887298d10538563e3a4d264094133f224a3224687e9bc2c0fa428e02d26771b46f0a198813246c1e92c12509384a1a8100b94823468e43b05c08430dd1b4e0d21d348fe2e8b09c298360a07c92881cc5f151ba9d2e0ba68100b82826e9014c5225295073e12e0f371164b8e85c288a246104160405c402a1264c16c0a8411c3f511089915c3c0a86cb21c8a81a3d9100a9b8c32c91811394d4551ecdb2c0fe2b4310642818e5448042d2e4b8328bcbc2b84e0e3e4ca4d26cd42f04418374ec642146d2114443044385e17c832717c4d1e4486a9c43006930644ad284d80cc84b92e6624862620c8f230062922d8c211830d72a97c7d310b44d0e015310ba3f04012378880e0c9e856428909ea794b4f8e8774352c1604d3c3c018a4435305688caa3aa12741fc427e25439171ec670845052a3c9a3c90016080609028028401e4681a0249f230003d0009a (by decide +kernel)
  · exact packed 171 0xb5aac04438e6a62606640040e4380603c444d82d89c345483e820342a0d004ac010aca84d1540b0811b4516e912c0d63c898cb22998413850c7496c1a279f6840206a0b9c8811e8ac073ac887298d10538563e3a4d264094133f224a3224687e9bc2c0fa428e02d26771b46f0a198813246c1e92c12509384a1a8100b94823468e43b05c08430dd1b4e0d21d348fe2e8b09c298360a07c92881cc5f151ba9d2e0ba68100b82826e9014c5225295073e12e0f371164b8e85c288a246104160405c402a1264c16c0a8411c3f511089915c3c0a86cb21c8a81a3d9100a9b8c32c91811394d4551ecdb2c0fe2b4310642818e5448042d2e4b8328bcbc2b84e0e3e4ca4d26cd42f04418374ec642146d2114443044385e17c832717c4d1e4486a9c43006930644ad284d80cc84b92e6624862620c8f230062922d8c211830d72a97c7d310b44d0e015310ba3f04012378880e0c9e856428909ea794b4f8e8774352c1604d3c3c018a4435305688caa3aa12741fc427e25439171ec670845052a3c9a3c90016080609028028401e4681a0249f230003d0009a (by decide +kernel)
  · exact packed 172 0x5c76352349c29024080f49464a84cc2584e36449023a11876440c2122c832a01e8d0540f4981243c2b05cb1141f23f5b1562da080d548a02705c045c0a4d04817050374802f975104e92e2a47ce67c0e420560a68c184361702c342b14c7814444440dc170d1b85125c7483a2c4a07a967c3f94a8a298721c0a86e0a0080a040e82a2406808100882806818192700f0126b968233e96c550c41879184c44905c6018c641a804c818936664ad2e4c00c304a1aa641e41a5f1c483121784d0449c5117c6d0e190433748411214d43b134183e4bc13a6cbc328760e0acae4e1245d051a4531a458709fc860ea1862338903daa8a9178e81352d2c9e9dc344f8f69e2104610858dc3ca029a08c667e19c7f17212952a842919d13b3aa109916d444991c360285e4c2511e4c0f034101ca5c2145a862247f031b6832a856729608c3d9866a14422631640b0a2426d0b1267ea38890fa246f04c686428ce93f05625440d2728f8eb538ac63204880b81c081e9f6720686a74a10e1279985b32d0c3c904b02296e2646cd69c24517450248742cd86405400520009c (by decide +kernel)
  · exact packed 173 0x920b1001e141d1014e1903126ccc95a5c980186094354c83c834be38906242f09a08938a22f8da1c320866e90822429a876268307c978274d9786509c1c2115c033601a1506802520086e5417aa601c2e5b0d4440f1c49841d342d8b4ee368de1433102648d83d25824a127094350203b291dc8d3106479180314916c6108c186b9543c3e9565a174126e144c51d1848b0a4a8390dc4d020a63b4d132269194249816385b15695a095f54a64752d1443f2405d091481b1fcdc862247f031b6832a856729608c3d9866a034227916518390508044510018853843a368a2dd22581ac791319645330829ba190d2d99ca5244f83c8a4801397050374802f975104e83e2a06ce64e1245d051a4531a458709fc860ea1862338903daa8a9178e81352d2c9e9dc344f8f69e2104652859293c8488f4e1184a0811c561583c29ce06091ce019a767a3315a7ea38890fa246f04c686428ce93f05625440d2728f8eb538ac63204881981ccc1e9982812148429701c0283830328980e068ec4220ea002c727e19c67171d6953087e1a1585e3c0f022180205b9a0000c8004f (by decide +kernel)
  · exact packed 174 0x103548884f1dcb42382c801397050374802f975104e83e2a06ce64e1245d051a4531a458709fc860ea1862338906caa81c178b642110263c878c818936664ad2e4c00c304a1aa641e41a5f1c483121784d2b49c8097cf021a9aa24c8ea1a2586e4c06422160241c040e034184783acac338fcfc4a8162e41cce760e46c5019e84174126e144971d20e8b1281e869f137529985b32d0c3c904b02296e2646cd69c2440345222870a0428c220f24001a7230cb246044e5351547b36cb03f8ad0c418fe0629112089b8350d810011fc349a2644d2326893350707c270352e16c550c41879184c4490dc6029464088645c42822ae29852520086e5426aa615c2e1223d38461282047158560f0a73818247380669d9e8cc569fa8e2243e891bc131a190a33a4fc1589510349ca3e3ad4e2b18c812204a072807a4a1501c261363021c0aa01f42941242ab1786a6a1d89a0c1f25e09d365e19427070845742cd841054c95222c77004501a27c7b4f108230842c161e5074d0b62d3b8da37850cc40992360f496092849c250d40805ca411a34721d892042906e82240000e00074 (by decide +kernel)
  · exact packed 175 0x6f2a4b33a12a353507e61958fc4a8162e41cce760e5345027e843f4f294294682620e7c25c1e6e22c5d1d156511e012029687d5796c550c41879184c4490dc6029464088645c42822ae29852520086e5426aa615c2e1223d38461282047158560f0a73818247380669d9e8cc569fa8e2243e891bc131a190a33a4fc1589510349ca3e3ad4e2b18c8122042073607a7c978274d9786509c1c2115d0b361041532548471dc47141402722c2c64a84cc258de363b9022d851073699c2d251342b1a059090c4113b0d443060db410500b350b89a2704d1c16c932f08c2b0c10e3b068224c930a6a58f03aa02a22b4865e17c832717c4d1e4486a9c43006930644ad284d80cc84b8f2662006241878e1279985b32d0c3c904b02296e2646cd69c2440345222870a0428c220f2401ae72178b266950730288c7d2ccf00e04cd92119c2f4315443120e1310d21d348fe2e8b09c298360a07c92881cc5f151ba9d2e0ba1810060280c8102903824a40721b8460405c76352349c29004084449425aac084c86a1a044025206c7f37218891fc0c6da0caa1586a58464f61a08c004f0009f (by decide +kernel)
  · exact packed 176 0x20548530bc780b0f09020090380404d1c16c932f08c2b0c10e3b068224c930a6a58f03aa02a22b4865e17c832717c4d1e4486a9c43006930644ad284d80cc84b8f2662006241878e1279985b32d0c3c904b02296e2646cd69c2440345222870a0428c220f24001a7230cb246044e5351547b36cb03f8ad0c418fe0629112089b8350d8100112c3488a6402559384a1a8100b94823468e43b05c08200dc284e1b65c270162da08a95491c2731c509e9dd724f9189e3b9603a04812281c2621a43a691fc5d161385306c140f92510398be2a3753a5e1744c2019a541cc0a231f4833c09e132904671908295096c611f4180295478579565a174126e144971d20e8b1a01e941f0fd262aaa50b0f283a685b169dc6d2842865204b33a12a353507e61958fc4a8162e41cce760e4bc501d884170386a9a0420a84e6c2f0ae39839003287a363613610978811e8ac073ac887298d10538563e3a4d264094133f224a3224687e9bccc0fa768e3815a609e8a71995847470e04a0f138560482015d189aa3c6e0b948a629950088085c14822ae2950a37064c4190dc604f1245f06000550004b (by decide +kernel)
  · exact packed 177 0xc421355486da0caa159ca58230f63d9a8010893c2323024b92c0014f22c9f25c504e1dc871b14a2d3c096301e0d848020182e0a06e9005f2ea209d30454429cd1847916064a5123a05cbc500d08412c383d84cce17a18aa2189070988690e9a47f174584e14c2b05076492f0ae13838f9329b09b084bc408f456039d644394c68829c2b1f1d2693204a099f91251912343f4de6607d3b471c0ad304f4538ccac23a3870250789c2b004102a28c1fd32a9284af082aeb12381652298a654022021705208ab8a5428dc193106479180314916c610d4187c154d42e2689c134705b24cbc230ac30438ec1a089324c29a963c0ea80a88ad219785f20c9c5f13479121aa710c01a4c1912b4a136033212e3c99880189061e3849e6616ccb430f2412c08a5b8991b35a709145d145121cab361081b02c84109e4721b8460405c76352349c29004083d4942b2acbb340bc0535ca8791651839270800c910a2a685b13868a93bd0432854ee369421432902599d0951a9a83f30cac7e25451171c86703c2c899f478579565a174126e144971d20e8b1a01e941f08b26008a5134341a804001c8006e (by decide +kernel)
  · exact packed 178 0x15559190a33a4fc1589510349ca3e3ad4e2b18c8122042073607a1e979004d8e6362f0ca1d8382b2b93849174146914c69161c27f2183a86188ce241b2aa0705e59908200991078329603e868471ca2c77004501a27d194f02223230f6619a80d089e459460e49c200fe441229a1f49637064c4191e4600c5245b18435061f0551e0b882a70a20da2e6c4e10e8da28b7489606b1e44c65914cc209c28620cb64013c790f1903126ccc95a5c980186094354c83c834be38906242f09a569387b2f8d44323c382d89c34549de821942a771b4a10a194812cce84a8d4d41f986563f12a288b8e43381e1644cfa3c2bcab2d0ba09370a24b8e907458d00f4a0f87e9313f52a68791d10894a808b0ba30892440c9023c480c024903cd44010b4db2c1aa2b189068ba90b710a64750d12c872605611178762d86026918e049920382e0a06e9005f2ea209d194540e1cc130902a011580a7a9a002559384a1a8100b94823468e43b0a408440dcc82a112343f4de6607d3b471c0ad304f4538ccac23a3870250789c2b004102a28c1fd32a9284af082aeb12381652298a654022021705299ab800428006e (by decide +kernel)
  · exact packed 179 0x31a1c360483012140904c1003a042485a431288dac01f229f86b01c4c8624543451285b3455c2605ca51f0841509cd85e15c27071f2653613610978811e8c007180889ba9029209a88d22c8c6091ce019a767a3315a7ea38310f9346f31ca01289cb83b9ba52194729f22c3d1416ab31d162028086e098082a3d9100a9b8c32c91811394d4551ecdb2c0fe2b4310642818e5448b02d180b81b810c80c922965395e3f841634f8148f4714c2b0c10e3b0202204130052a0311704a032181a97990ed4ca54ab1a4588d9fc4c0e8089c25d40398a47c109be4a0c4967425405211805318c34771b4a10a194812cce84a8d4441f8c25614c166106cb746288a729c1474a74f8289f04c2fd58749a4c812aaa7e2514660ac858079603438ca83a1cc713904c011cc3875a95223e9e23c0c94292218860c1e69e0f4925b15431061e4613112467180cc19204681d5346499c700282a623c126108d8972e91423390748d1c0c15517c7120c485e134ad272025f3c086afa892b3a9d4a942104680e038401e4780dc2c8f1e4dd4223685348768ea4034319387c1bc40368bc80278f21e3206209998004b80037 (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
private theorem cases_180 (n : ℕ) (lo : 180 ≤ n) (hi : n ≤ 191) :
    ∃ a : ℕ → ℤ, Set.BijOn a (Set.Icc 0 (2*n)) (Set.Icc (-(n:ℤ)) n) ∧
      ∀ i : ℕ, 0 < i → i < 2*n → IsSquare (a i^2 - 4*a (i-1)*a (i+1)) := by
  interval_cases n
  · exact packed 180 0x38ca8671cd243921c4054d64a7a84643e86e96180322c010e52e10a2d431123f818db419542b394b0461ecc33502a113d8b2021b8b2440a62a3146e4a05d43572185b01d147e2441f132366b4708ab22c01a5a248862183079a783d2496c550c41879184c44919c60330644f1a1314d136033212e3c99880188da1e1bc9e4e0bc341023a7c348c68da40dd1da3c850dd08791e4380b1a07842100750e12b412bea93c0ea80a88ad219785f20c9c5f134c1122347139154631c0981d0605009c90148244a028202e041508726056112387602860b1a987f479889f19020140f0f53210a23039261487003008300f2946c1289cb83b9ba52194729f22c3d1416ab31d1620b8085d098841509cd85e15c27071f2653613610978811e83407074886a2348b2318247380669d9e8cc569fa8e2243e891bc131a190a33a4fc5f894f8349f0ac3a49853945444e96e0a3094e29a30610d8880b254ac598fcca1a942743b90231850c03680a1a3a0a618908df4a8f84b1cc944b8840414898a046d38348752a3f9da2c2f5569026457090f4873ad2805834e22eab2a415482192bcbc2d0f40838cc486294001f00067 (by decide +kernel)
  · exact packed 181 0x9031144340605c971d04223210ba528d8251397077374a4328e53e4587a282d5663a2c41b010f4130405c082a10e4c0ac22470ec050c163530fe8f5393e48840c85799a9607c3258114b7132366b4e12246a28b743864033b07c971c14857230883c900069c8c32c91811394d4551ecdb2c0fe2b4310642818e5448042d2e4b85a8bc622ba48862183079a783d2496c550c41879184c44919c6033064811a0754d1a6671e80a009b122509d63c21cfa9c29475090ac93350dc29020d933182733a0a618908df4a8f84b1cc944b8840414898a046d38348752a3f9da2c4bd5643264d5320f20d2f8e241890bc2695a4e404be7810d5f51256750d15277a08650a9dc6d2842865204b33a12a351107e3095853059841b2dd18a229ca7051d29d3e0a27c130bf561d2693204aaa9f89451982b21601e440d0012a09e370b012480706010114b04795434038b03c1504003870071887415088040c4a07e9bccc0fa768e3815a609e88b199a8470a48c9ba3460208c0a4204881081cd81e9f25e575360b194f15a1cc4f1dc90a625cd10f21eb5170b62c968000086e16478f26ea111b429a43b475208818c003e00094 (by decide +kernel)
  · exact packed 182 0x4307260730b1383a25095101001540d547425405211805318c34771b4a10a194812cce84a8d4441f8c25614c166106cb746288a729c1474a74f8289f04c2fd58749a4c812aaa7e2514660ac8580791034344a8688dd1e3c9ba8446d0a690ecc34812a6324862620c8f230062922d8c21e830f32a90c494913c31060b543172572f85e6e970ac498d64a20c5226084e1310d21d4a8fe768b12f5590c99354c83c834be38906242f09a56939012f9e04357d44959d468548f2821481239870eb52a447d004783d284d3360ea05408ce4a2687a340b2120844642174a51b04a272e0ee6e948651ca7c8b0f4505aacc745880a0208826340a81004010402c0f0470e0111d0924b1e82e3f841634f8148f4714c2b0c10e3b0202204130ad2a03717190af3352c0f864b02296e2646cd69c2448d4516e870c806760f92e38290ae46110792000d391865923022729a8aa3d9b6581fc568620c850327e890985ac02d95058238a0248f817198540b088040c4a07e9bccc0fa768e3815a609e88b199a8470a48c9ba3460208c0a4204881081cd81e9f25e575360b194f15a1cc4f1dc90a625cd10f21eb5170b66396800008006e (by decide +kernel)
  · exact packed 183 0x470e0111d0924b1e82e3f841634f8148f4714c2b0c10e3b0202204130ad2a03717190af3352c0f864b02296e2646cd69c2448d4516e870c806760f91e382baae4c0e616270744a12a202002a81aa8e84a80a42300a631868ee369421432902599d0951a8883f184ac2982cc20d96e8c5114e53828e94e9f0513e0985fab0e93499025554fc4a28cc1590b00f2206868950d11ba3c79375088da14d21d98690254c6490c4c4191e4600c5245b1843d061e6552189292278620c16a862e4ae5f0bcdd2e158931ac94418a44c109c2621a43a951fced1625eab219326a990790697c7120c485e134ad272025f3c086afa892b3a8d0a91e50429024730e1d6a5488fa008f07a509a66c1d40a8119c944d0f468164241088c842e94a360944e5c1dcdd290ca394f9161e8a0b5598e8b1014043704cc815230883c900069c8c32c91811394d4551ecdb2c0fe2b43106428193f4484c2d6016ca82c11c501247c0b8cc2a0584402062503f4de6607d3b471c0ad304f4458ccd423852464dd1a301046052102440840e6c0f4f92f2ba9b058ca78ad0e6278ee485312e688790f5a8b85b11cb40d0046807020782a080430200037000b7 (by decide +kernel)
  · exact packed 184 0xe0080a080dd42236853487661a409531924313106479180314916c610f418799548624a489e188305aa18b92b8042f394b8428b50c448fe0636d06550ace52c1187b164d42b0449409204681d5346999c7a028026c48942758f0733e8a4a51e438340252b412bea93c0ea80a88ad219785f20c9c5f13479121aa712181a97990ed4ca54ab1a458709fc4c0e906621ac42560a44b251e09336c6c9d175805b2a0b05b1403f9f14b5b810234c128aea711e399d8ae0c8e01d8f80a018980e13810889993843a368a2dd22581ac1f1319a45320321ba595a578202e041508726056112387602860b1a987f478f49f124200885c8e259603a02070981e06820224b843cb46896d4c5a8ee1e3992e789201627abab43e4ca6c26c212f1023d1800e301113752052413511a45918c1239c0334ecf4662b4fd470621f268de63940251397077374a4328e53e4587a282d5663a2c405010dc13320548c220f2401e272110b2009b82b0a8000118c2c689e4881b8b054304684a03d5559190a33a4fc5f894f8349f0ac3a49853945444e96e0a3094e29a30610d8880b254ac598fcca1a942743b90231850c03680a1a3a0a681908004a800aa (by decide +kernel)
  · exact packed 185 0x1c24b1205aafa892b3a9d4a940104040e1303c1304038970478a8ad219785f20c9c5f13479121aa712181a97990ed4ca54ab1a458709fc4c0e906621ac42560a44b251e09336c6c9d175805b2a0b05b1403f9f0d15b81823314744e85c525289e1c16c12070dcc4491246025464618c4d231a3690374768f2143742000791642c2e0050f2d1a25b5316a3b878e64b9e2480589eaead0f9329b09b084bc408f460038c0444dd4814904d446916463048e700cd3b3d198ad3f51c1887c9a3798e500944e5c1dcdd290ca394f9161e8a0b5598e8b106c043d04c1017020a8439302b0891c3b0143058d4c3fa3d4e4f922103215e1ba58600c8c0042e4b85a8bc622ba48862183079a783d2496c5505c1865985165c92812408d03aa68d3338f405004d891284cd1e0b47d350dc2702111332708746d145ba44b0358a6260808a1d83832019d83e478e0aeab930398589c1d1284a880800aa06aa3a12a02908c0298c61a3b8da50850ca40966742546a220fc612b0a60b308365ba31445394e0a3a53a7c144f82617eac3a4d264095553f128a3305642c03cbc1a1f05446110792000d391865923022729a8aa3d9b6581fc568620c000300089 (by decide +kernel)
  · exact packed 186 0x5637248862183079a783d2496c5505c1865985165c92812408d0aca68ec33838b0290783401114381f86c30d204a98c921880832038c0198b810028760e130060c8f93850a22664e10e8da28b7489606b07c4c66914c80c922965395e3f841634f8148f4714c2b0c10e3b1b822419309e2e8ea1c25682515528c1d518441e480034e4619648c089ca6a2a8f66d9607f15a18832140c72a2402169725c30c5e0615c215111e4b1800e301113752052413511a45918c1239c0334ecf4662b4fd470621f268de63940251397077374a4328e53e4587a282d5663a2c4110105e13148124e870c55281817344743f88cf25b9f67c008766e9e0d81e9f25e575360b194f15a1cc4f1dc90a625cd10f21eb5170b62c96822008f8164e950a1a4930398589c1d1284a880800aa06aa3a12a02908c0298c61a3b8da50850ca40966742546a220fc612b0a60b308365ba31445394e0a3a53a7c144f82617eac3a4d264095553f128a3305642c03c881a1a2543446e8f1e54b422cc851115c712e08f1515a432f0be41938be268f224354e2430352f321da994a956348b0e13f8981d20cc435884ac148964a3c1266d8d8be2e9b0b6180107810000500007d (by decide +kernel)
  · exact packed 187 0xb9b85915880032745c672947807110404d170620f0983e0c860080382e0604c021ca58230f6619a80d089e459460e4a42012e442c0ae440e02e280d3360ea05408ce4a26916341961205d725b1843d061e65546092aaa78715ba18832140c72a2402169725c2d45e2615d2f430de2337952599d0951a8883f184ac2982cc20d96e8c5114e53828e94e9f0513e0985fab0e93499025554fc4a28cc1590b00f2206868950d11ba3c79375088da14d21da4690470c68ca093850a22664e10e8da28b7489606b07c4c66914c80c922965395e3f841634f8148f4714c2b0c10e3b1b82241930982e8e81c2b0784e9606dad8f02e896362b12635928831489821384c4348752a3f9da2c4bd5643264d5320f20d2f8e241890bc2695a4e404be7810c1b510f8750d0284a880800aa06aa3a12a02908c0299621a3e4da9c2ecb91f15e7d028962e0c8320412a2a0dc2ea0205304a2869c4e8e63e24822540b2161700287968d12da98b51dc3c7325cf12402c4f575687c994d84d8425e2047a3001c602226ea40a4826a2348b2318247380669d9e8cc569fa8e0c43e4d1bcc72804a272e0ee6e948651ca7c8b0f4505aacc74588220210c2614024001d00031 (by decide +kernel)
  · exact packed 188 0x5316a3b878e64b9e2480589eaead0f9329b09b084bc408f41a0383a443511a45918c1239c0334ecf4662b4fd470621f268de63940251397077374a4328e53e4587a282d5663a2c4210111213430b68da28b7489606b07c4c66914c80c922965395e3f841634f8148f4714c2b0c10e3b1b822419309e2e80a1c172821f496380dc0715054310901c210204d0b04279360c616848f03aa02a22b4865e17c832717c4d1e4486a9c48606a5e643b532952ac69161c27f1303a519886d1099441330745d2409a2d0f82e2e0787e101383e1b6bc494fa020ad84542b8a45d57032a147a5292a202002a81aa8e84a80a42300a60a8686c368de6e0400218070814216e87130060c8f8dc50a32662a4763e2e4040c0a81413008729608c3d9866a03422791651839290804b910b02b910380b8a034cd83a81502339989a338d0620c8f230062922d8c21e830f32aa30495553c38add0c4190a0639512010b4b92e16a2f130ae97a186f119bca92cce84a8d4441f8c25614c166106cb746288a729c1474a74f8289f04c2fd58749a4c812aaa7e2514660ac876079ca3404976649509004ab0784e9606dad8f02e896362b1265e928c514a6073501381ba50004080017 (by decide +kernel)
  · exact packed 189 0xae581c02e2c05037421e4790e02c681e13840020386497037a58f95e93c27324a05c1dcdd290ca394f9161e8a0b5598e8b10ac044a04c8f5d288a729c1474a74f8289f04c2fd58749a4c8128267e44946448d0fd379981f4ed1c702b4c13d116333508e1491937468c04141148141108c3007e1c070621a838280195e322e4969c1f4f91f162bb300da02868e829a06422012a4aaa8740a858204c128a1a711c399469226d021c0446b170160f2e07a020f1383e1f84013978881b8b804290a853960921c888461b8901200882950f03aa02a22b4865e17c832717c4d1e4486a9c48606a5e643b532952ac69161c27f1303a419886b109582912c947824cdb1b0085d1756c599645c00a1e5a344b6a62d4770f1cc973c4900b13d5d5a1f26527136519781f0c960452dc4c8d9ad3848a228a4e10e8c9991c50a3282104c63b2145c1111c180e4746d2bd1c3b0143058d4ca7a3ca64f96e980ac0e590dcdc15274884b564981ec99352a6a528812b02b910380b8a034cd83a81502339289a458d065848175c96c610f418799551824aaa9e1c56e8620c85031ca890085a5c970b517898574bd0c3788cde54966742546a220fc612b00a0b118362584000158003b (by decide +kernel)
  · exact packed 190 0xf7520b201010ba12ad8a92c85c09324a05c1dcdd290ca394f9161e8a0b5598e8b10ac044a04c8f5d288a729c1474a74f8289f04c2fd58749a4c8128267e44946448d0fd379981f4ed1c702b4c13d116333508e3791935468c01b561506f2c0fe411382e4c8f0828d9625ead89647910762f8082a128400f418799551824aaa9e1c56e8620c8b03252891d02e9a280d14214a790f06e258c83a028221c47102a1a4930399489c271280c820831489821384c4348752a3f9da2c4bd5643264d5320f20d2f8e241890bc2695a4e404be7810c3f51252752c81e6eaf0b81e9e83c4e0f8782e12840076380114a729a837089d07b4dd64568b4ec4294844404c0729053850a22664e10e8da28b7489606b07c4c519149c0c9f25e575360b194f15a1cc4f1dc90a625cd10f21eb51d8b6521687a081ba4a2f9265c970b517898574bd0c3788cde54966742546a220fcb72b0720b3e0c2562308c360aa2020856520a89e2c0dc721704447060391d1b4af470ec550c1455312a075093e941b928482b0980f8e057ab84f1d8dc271f4282f92ce43e916161acce7718c99021a68f459724a048d2340d29a070621d83828019f23e2c576601b4050d1d05340c8440254005500015 (by decide +kernel)
  · exact packed 191 0xb4afc800aa06aa3a12a02908c0299621a3e4da142ec3b1f038031a41c690c4944d22c6834c244cae4ee478d60422cc67219c5f0b0fa7d1b89627850af1387c3b5615c941c1284c28490254dca2a7caa03a38a6368601c9d88e578b83a1b8304f088a4391045815454460acac101f06c0e5185b984440592a562cc7e6f0d46f3a25ea9130465aa18b92b97c2f374b83d24ca4250ec1043cb46896d4c5a8ee1e3992e789201627abab43e4ca4e26ca32f03e192c08a5b8991b35a7091445149c21ce533202a12908276180ad2226e853a05a1bac8e53d808110ecd494294f01c270803d1705c1f0dd1e1643d4a5781f83cf03aa02a22b4865e17c832717c4d1e4486a9c48606a5e643b532952ac69161c27f1303a419881910938292901098251434e23873045241d2044b0e0780529464688dd343c8e8844a5404585d0c448e206555068c2dcf34f07a49250aa04030ec2023c545b17cb1221054b264bd2706c7f1e0de172b082181609aaa06f0d9a88d22c8c6091ce019a767a3315a7ea38890fa246f04c686428ce93f17e253e0d27c2b0e92614e515113a478289453856ba1d0265a8083d58a7cb3194506ea2cb81c992520b8ee549402504808591656c7b9740000800a4 (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
private theorem cases_192 (n : ℕ) (lo : 192 ≤ n) (hi : n ≤ 203) :
    ∃ a : ℕ → ℤ, Set.BijOn a (Set.Icc 0 (2*n)) (Set.Icc (-(n:ℤ)) n) ∧
      ∀ i : ℕ, 0 < i → i < 2*n → IsSquare (a i^2 - 4*a (i-1)*a (i+1)) := by
  interval_cases n
  · exact packed 192 0x16008701a0d060112203a46e071ed245909c403fce43786cd446916463048e700ccc13d2d2ad2c81e6eaf0b81e9e83c4e0f8782e12840016385554a001e4694d038310ec1c1400cf91f162bb300da02868642988e42150220a8491c31a32824e142889993843a368a2dd22581ac1f1314645270327c9795d4d82c653c5687313c7724298973443c87ad4762d9485a1e8206e928be499725c2d45e2615d2f430de2337952599d0951a9a83f30cac7e25451171c86717c2c3e9f4a02591014124a857a3c2816896320e80a088711c40a86924c0e6522709c4a0320820c5226084e1310d21d4a8fe768b12f5590c99354c83c834be38906242f09a56939012f9e043145446f9d43e05a006a4c15055160e93f17e253e0d27c2b0e92614e515113a478289453856ba1d0265a8083d58a7cb3194506ea2cb81c84a52294ee4209cdb1b0085d0956c549640804a0050531607c1b07f4616c610f418799551824aaa9e1c56e8620c8b03252891d02eba28153422c4bd5b12cb12213c5f1d0a42b0c067910a8209fa8e2243e891bce31a19ca3094f02a8ac20008da2a33d723b2145c1111c180e4746d2bd1c3b154305154c4a81d424fa506e4a120ac2603e382baae2e076b4aa8000a800bf (by decide +kernel)
  · exact packed 193 0x21672018969da4014229d0a43b0c01291146429d23c4ed820a11d273d03e333315a7ea38890fa246f04c686428ce93f17e253e0d27c2b0e92614e515113a478289453856ba1d0265a8083d58a7cb3194506ea2cb81c992520b8ee549402504808591656c3e9742c0096a2a1885601ae135468f01b041508c200b80c2b098478e0aeab930398589c1d1284a880d40aa06aa5457e250b4cc49144582d474719046a3d9828c1902202908c0298c61a3b8da50850ca40966742546a6a0fcc32b1f8951445c7219c0f0b0967d0515e178c811018940b1301c531e13c4d12c085c544ac9d5a05e812b248d76680c4953728a9f2a80e8e2981618264762108c9c2f0e42014e7c3e51e0603d50362c0c039d60109e4721b83a040bc760d294c4350ec1043cb46896d4c5a8ee1e3992e789201627abab43e4ca6c26c9b2f17c3d3d06c3d220975f0d4271ec385690cbc2f9064e2f89a3c890d53890c0d4bcc876a652a558d22c384fe2607483310d6212b0526e928be499725c2d45e2615d2f4311a2345152168f8fc3583e26531223a21129501161743112388195541a30b73cd3c1e924b62a82e0c32cc28b2e404090dc683d52c4b8651c31a32824e14288998de439288a0187035888000280054 (by decide +kernel)
  · exact packed 194 0x11b391743b4d5500186c624696ab80b0563e8a859008085d0956c549642e04992502e0ee45948a31c8b431310d43b0410f2d1a25b5316a3b878e64b9e2480589eaead0f9329b09b26cbc5f0f4f41b2c4884f17c74290ec3004a445190a748f13b608284749cf40f8cccc569fa8e2243e891bc131a190a33a4fc5f894f8349f0ac3a49853945444e91e0a2514e15ae8740996a020f5629f2ccb5141848b344a8738dd603caa0b0031807c9b0a7079c88f4e0f842101325e02c46470ec550c1455312a075093e941b928482b098478e0aeab930398589c1d1284a880d40aa06aa5457e250b4cc49144582d474719046a3d9828c1902202908c0298c61a3b8da50850ca40966742546a6a0fcc32b1f8951445c7219c0f0b28a7d3215e7aa58970ca3863465049c28511331bc87531140d0e01d61148a5014441289c3a058aa080a0961a8c8100184a0e0e00a28060284022c6832c240bae4b63087a0c3ccaa8c125554f0e2b7431064581929448e817531400fa10fc4885a26450d6468f92f54898232d50c5c95cbe179ba5c2b12635928831489821384c4348752a3f9da2c4bd5643264d5320f20d2f8e241890bc2695a4e404be7810d71512b2756817aadac8bc5d86878160382a81000228009a (by decide +kernel)
  · exact packed 195 0x4ea30b53d8c811014846014c630d1dc6d2842865204b33a12a353507e61958fc4a8a22e390ce2f858af3e8504b0d4640800c2507070050403034200da54152220948ab22bc2f3503aa51c87610810e71bac0795416006300f93614e0f3911e9c1f08420264bc0588c8e1d8aa1828aa62540ea127d283725090561308f1c15d57260730b1383a25095101a81540d54a8afc4a1699892288b0368e8a32089821384c4348752a3f9da2c4bd5643264d5320f20d2f8e241890bc2695a4e404be7810d71512b2756817aadac8bc5d88878090381a82046059b25413462a3214e91e276c10508e939e81f19998ad3f51c4487d12378263432146749f8bf129f0693e15874930a728a889d23c144a29c2b5d0e8132d4041eac53e598ca28375165c0e4c92905c772a4a012824042c8b2b61f4ba16004b5150c42b00d707fa34840da5a721c4523530cec4d0ec1043cb46896d4c5a8ee1e3992e789201627abab43e4ca6c26c9b2f17c3d3d06cb12213c5f1d0a4230c074910aa13a98c23787088a293843a3266471424ba08f5318dc190112c8b1a0cb0902eb92d8c21e830f32aa30495553c38add0c41916064a5123a05d4c5003e843f12216899143591a3e4bd522608cb543172572f85e6e97000498004a (by decide +kernel)
  · exact packed 196 0xb04e358883802918545b1881d8e130528b26a2d4f63204405211805318c34771b4a10a194812cce84a8d4d41f986563f12a288b8e43381e16514fa642bc554b116193301606300f93614e0f3911e9c1f08420264bc0588c8e1d8aa1828aa62540e6827d193702c311415c8c260500c05080458d065848175c96c610f418799551824aaa9e1c56e8620c8b03252891d02e9a280d142042791c86e09810291d8d4c33b1343b0410f2d1a25b5316a3b878e64b9e2480589eaead0f9329b09b26cbc5f0f4f41b2c4884f17c74290ec3004a445190a748f13b608284749cf40f8cccc569fa8e2243e891bc131a190a33a4fc5f894f8349f0ac3a49853945444e91e0a2514e15ae8740996a020f5629f2cc65141ba8b2e072649482e3b952500941202164595b0fa5d0b0025a8a86215806b84d51a3006d485429cb0490e48a231234823863465049c28511332708701d147e2442d132286b2347c97aa44c1196a862e4ae5f0bcdd2e158932f494628a530398589c1d1284a880d40aa06aa5457e250b4cc49144581b474519044c109c2621a43a951fced1625eab219326a990790697c7120c485e134ad272025f3c086b8a89593ab40bd56d645e2ec443c0b81c154101412c3519040031f41c29114006100070 (by decide +kernel)
  · exact packed 197 0xd0814c5345f0656c4b2c4884f17c74290ec3004a445190a748f13b608284749cf40f8cccc569fa8e2243e891bc131a190a33a4fc5f894f8349f0ac3a49853945444e91e0a2514e15ae8740996a020f5629f2cc65141ba8b2e072649482e3b952500941202164595b0fa5d0b0025a8a84a15aaab84fd4a9a1e47442252a022c2e8622471032aa834616e79a783d2496c5505c1865985165c85012140d054200120c19e362c4369730cec1f07c702bd5c278ec6e1384614154963e0dc5307160452dc4c8d9ad3848a228a4e10e8c9991c50a4682450c6b62416c46118c40ed502382c680280a72300da02868642996a42164221d1ecc4350ec1043cb46896d4c5a8ee1e3992e789201627abab43e4ca6c26cdd2f0f83d1d0f018010270e2025f3c086b8a89593ab40bd0256491aecd01892a6e5153e5501d1c5302c304c8ec42119385e1c84029cf87ca3c0c07aa06c44180a02c0fd1c3028d3218a62b0814018963203d5e721f4510b1f86730c5c6a254952b1663f3786a379d12f54898232d50c5c95cbe179ba5c2b1265e928c514a60730b1383a25095101a81540d54a8afc4a1699892288b0368e8a32089821384c4348752a3f9da2c4bd5643264d5320f20d2f8e241890e6269404e241301f020001100054 (by decide +kernel)
  · exact packed 198 0x10963028af314646400d81611fac55011a880e15058198c03e4d87009d6c46118c40ed502382c680280a72300da02868642996a42164221d1ecc4350ec1043cb46896d4c5a8ee1e3992e789201627abab43e4ca6c26cdd2f0f83d1d0f018010270e2025f3c086b8a89593ab40bd0256491aecd01892a6e5153e5501d1c5302c304c8ec42119385e1b8404c4f834205314d0dc190112c8b1a0cb0902eb92d8c21e830f32aa30495553c38add0c41916064a5123a05d345027e84554f225294b55c0582b1f4542c804042e84ab62a4b217024c92817077374a4328e53e4587a282d5663a2c42b011281323d74a229ca7051d29d3e0a27c130bf561d2693204a099f91251912343f4de6607c1f4724ead050669d9e8e923a8cc10947876214e8222786058948082f8f844110184b8e0588f8cf618481b15c6c0d03c9011140083993041938be268f224354e2430352f321da994a956348b0e13f8981d28cc436884a2209983a128b0a8a4903169a8bf255543a0542c1026094315385e9ccac149ba4a2f9265c970b517898574bd0c3788cde54966742546a6a0fcc32b1f8951445c7219c5f0b0fa7d2809644050192a24a8f3487691a411c31a32824e142889993843a368a2dd22581ac53130f8451c41c170dc005700080 (by decide +kernel)
  · exact packed 199 0x611d4580717050020306c1a0de381d2520d0bea2a289c15a70bc39080539f0f94789c0f42cd829974fc4885a26450d6468f92f548482346d0c9f9dc643daceb60385ec42b97850300b81695004a88370d820012c0389fa10d13cad8a52bc44a631c2b2128c8529c78adb043213a709a241109c200c604022be2d8c21e830f32aa30495553c38add0c41916063ed123a05c9d3900c053f06cab2403f63240872f42476a652a558d22c384fe26074a3310da2128882660e84a2c2a29240c5a6a2fc95550e8150b04098250c54e17a732b0526e928ca4995e5c2446e5012cd1230b6454f9161e8a0b5598e8b10ac044a04c8f5d288a729c1474a74f8289f04c2fd58749a4c8128267e44946448d0fd379981f4ed1c702b4c13d082332288e22810752186811314646400d81611fac55011a880e17058298c0329188e1d8aa1828aa62540e6827d2337012316817653ac8e35e8280b1b0885b9803f0489457354c83c834be38906243989a32139524c13a2a585722c0e4f8520fa54300a631868ee369421432902599d0951a9a83f30cac7e25451171c86703c2ca29f4c8579ea9625c328e18d19411b8a1394cc010ecdd3c1b03d3e4bcaea6c16329e2b43989e3b9214c4b9a21e43d6a3b16cc42d13410044d4c8b0c002c800c4 (by decide +kernel)
  · exact packed 200 0x3d08c451a141570421b1712621af8bf1799003605847eb1540468f03849960109290f39810290b1383a25095101a81540d54a8afc4a1699892288b0368e8a32089821384c4348752a3f9da2c4bd5643264d5320f20d2f8e2458903d2685c5d0ec200c014631b1f875144247e21cc951182450906e9c1f09c2028abc33856a022810442a49823c54042e4ff29174094c18c7020100300d45056d345389d46608563c5310a579096c639a2224fd4a9a1e4f8420d8a038c885382da05e812b248d76680c4953728a9f2a80e8e298ca18298764e11806300f93615a0f1a91eaa278920c27eb646cf6121dd2f4311a2345152168f8fc359ba2610d22562dca3191902504cfc8928c891a1fa6f3303e9da38e0569827a104664511c35021de433e0d27c2b0e92614e515113a478289453856ba1d0265a8083d58a7cb319450a7a2c201cad0c41cd488620c8b031f6892882e9c1c920481e2a800cbe501248907040574e1909d1c01135052c32e8b22f820b6308760c418aa26139125c21e5a344b6a62d4770f1cc973c4900b13d5d5a1f265361366e978021e9ca78370768c9991c5092e823d4c664065454b01eaf390fa28858fc339862e3512a4a958b31f99435284e877204630a1806d1f4342914c612a02c010f4385392c00088005c (by decide +kernel)
  · exact packed 201 0x1c84a1a8a0ada68a713a8cc10ac78a6214af212d8c7344449fa95343c9f0841b14071910a705b40bd0256491aecd01892a6e5153e5501d1c531b430494ecbfabce23aa20be2804098180ba401fec60201247949525c8202a501306722145451382b4e17872100a73e1f28f0301ea81b11060280b03f470c0a34c86297ec201406320bd3f5b2367b090ee97a188d11a28a90b47c7e1acdd13086912b16e518c8c8128267e44946448d0fd379981f4ed1c702b4c13d082332288e1a810ef219f0693e15874930a728a889d23c144a29c2b5d0e8132d4041eac53e598ca2853d16100e568620e6a44310645818fb44944174e0e490240f1540065f2809244838202ba70c84e8e0089a829619745917c105b1843b0620c551309c892e10f2d1a25b5316a3b878e64b9e2480589eaead0f9329b09b374bc010f4e53c1b83b464cc8e28497411ea631b832022585634092121902220918552580c051d4300d86cfc43a6aa24488ab3a306e64a989e30820aeab84a399be9c014525f13479121aa712181a97990ed4ca54ab1a458709fc4c0e946621b44251104cc1d0945854524818b4d45f9f6aa0f82a77970b71b9e0930cc6c11174610e0a4011f4a86014c630d1dc6d2842865204b33a12a353507e61958fc4a8a22e390ce19858003e80094 (by decide +kernel)
  · exact packed 202 0x9450850241f0403e010dd3c1b03d3e4bcaea6c16329e2b43989e3b9214c4b9a21e43d6a7b16d142d22c904e53429974fc4885a26450d6468f92f548482346d0c9f9dc643d80ab62fc5e6400c03612b0c532c644624cd5310f611408e628870e447a707c27080a2af0ce15a808a04110a92608f15010b93fca466024dd6309c430ec701d82c2c079464a2787626138ee2816a020f5629f2cc651429e8b44072143111b4e0d21d4a8fe768b12f5590c99354c81e83516389b8ae348d04c8d8c3319a83f30cac7e25451171c86703c2ca29f4c85780a960c43204004a00c04080380c03704037411724b1d00a7d9c88b0ba18891c40caaa0d185b9e69e0f4925b1545f06174610a410089653a61a706a080e083b20fb2b8404d3e1483e950c0298c61a3b8da508513a408d6745b14a578894c63856425190a748f13b608284749cf40f8cccc569fa8e2243e891bc131a190a33a4fc5f894f8349f0ac3a49853945444e91e0a2514e72ae82c099e2461b84e6e329265c01212564ead02f40959246bb340624a9b9454f954074714c0d0c11d3b1f8454a5449021d08361a28418cf2300dc6f070702902d7caeb242a1a952943a4be6a0857046320c0181609aaa0a50da688d060884a280fb2e1a81540d54a8afc4a1699892288b0538e8002080066 (by decide +kernel)
  · exact packed 203 0x11948bf179900300d84ac314cb1911893354c43d844d4398581c404c072904dc509ee66354765723427360da211700287968d12da98b51dc3c7325cf12402c4f575687c994d84d9ba5e1f07a621e04402062503f4de6607c1f4724ead050669d9e8e923a8cc10ac78a6214af212d8c720c4467294cc251ac3813d0477204630a1806d1f4347c14c202a1f6a441c9a1015d386427470044d414b0cba2c8be082d8c21e830f32aa30495553c38add0c41916063ed123a05c4739052050e016149387d2181c09330742516151492062d3517e7daa83e0a95e5c2446e0512cec2316c105458c7c17c10422127432032a2a580f579c87d1442c7e19cc3171a89530cac0d8fca8319702410c88c1b2c6c438c6a211036378383814816be35d924f0d4dc1b22c680f55c6a9c48606a5e643b532952ac69162367f1303ab827180502b4b04fd6c8d9ec243ba5e86234468a2a42d1f1f86b14c4c9ca45162e8409a5212063881525c8202a501306722145451382b4e17872100a73e21e8f1101e822014f620ca394f9161e8a0b5598e8b10ac044a04c8f5d288a729c1474a74f8289f04c2fd58749a4c8129ae7e5b5463709cdc6524cb802424ac9d5a05e812b248d76680c4953728a9f2a80e8e298ca18298761611876300ad1a1ee454f0f2262a0004a00018 (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
private theorem cases_204 (n : ℕ) (lo : 204 ≤ n) (hi : n ≤ 215) :
    ∃ a : ℕ → ℤ, Set.BijOn a (Set.Icc 0 (2*n)) (Set.Icc (-(n:ℤ)) n) ∧
      ∀ i : ℕ, 0 < i → i < 2*n → IsSquare (a i^2 - 4*a (i-1)*a (i+1)) := by
  interval_cases n
  · exact packed 204 0x25cee3e2e42c0c0c01410020121c0e44216824484c028284054b0ca1918802861987a6414e4e15c165d1645f0416c610f418799551824aaa9e1c56e8620c830319e893188686118ba401fec60f8127c148c02826aa8294369a2341822128a03ecb86a05503552a2bf1285a66248a22c16a3a38c821d1ece946152210a8beaea500b1a870c91bd7c300a463071ce37580f2d42c1b5601facb4918602080fd361d65b26102939a89e0b8b6cc5316a3b878e64b9e2480589eaead0f9329b09b374bc3e0f4ec3c0d0041ace8b6294af11298c70ac84a3214e91e276c10508e939e81f19998ad3f51c4487caa3782634214761703ccc25014380dd045c92c680280a72300da3e868f829840543ed486e9344c2ba5e86234468a2a42d1f1f86b14c4c9ca45162ea289a52920899680f579c87d1442c7e19cc3171a89530cac4c8fcd2319b836458d01eab8d53890c0d4bcc876a652a558d22c46cfe14075104e29ec4194729f22c3d1416ab31d16215808940991eba5114e53828e94e9f0513e0985fab0e9349902535cfcb6a8c6e139b8ca4997004849593ab40bd0256491aecd01892a6e5153e5501d1c5303430474ec7e11571510b0870156c5f8bcc801806c25618a658c88c499aa621ec22811cc510e1c88f4e0f84e101455e19c2b5011408220004c0002a (by decide +kernel)
  · exact packed 205 0x26b246d3e4e08d383e1384051578670ad40450208854930478a8085c9fe522e81286318c64019e4620c868622471032aa834616e79a783d2496c5517c185d184570414e59080162c938d5399181132cc4ac24c0319190c52fd840280c5817ae2b63f10e8ea881a22a38760586099a996646a267053d9a0512ccc4105c38214940983caa1d912343f4de6607c1f4724ead050669d9e8e923a8cc10ac78a6214af212d8c709c44a9a94f65e9ba783607a7c9795d4d82c653c5687313c77242989716c3c4f2d52766130173acd47ea04042da486c3f440dab0d84659a8c03a518548842a2faba9402c6a1c3252d5f10229498ea6e0486e5c2daca35c4e6428ce93f17e253e0d27c2b0e92614e515113a478289453856ba1d0265a8083d58a7cb319450a7a2d101c850c446d38348752a3f9da2c4bd5643264d53207a0d458e26e2b8d2341323630cc66a0fcc32b1f8951445c7219c0f0b2267d5295e8a16916482729a14cba7e2442d132286b4247c552a47f54014011e430749dc680280a72300da3e868f829840543ed486e935102b8d68634d424a06c1822128a03ecb86a05503552a2bf1285a66248a22c16a3a224829d1ecdc07064c84252c08064643a0d084030200c05029020a00717ccc7623c100e22060420a073ac08f3c99c373344891aec00188006e (by decide +kernel)
  · exact packed 206 0x17058098a046d3834874d23f9962c4bca62430d17510821b280ee781700f120fe99491423e0412842138202414837850a80f99e8e318821291146429d23c4ed820a11d273d04a333395a74a30a9108545f57528058d43864a1abe2bc52581752f4311a2345152168f8fc3598a260e522931d4dc09024b857594338dd5849806323218a5fb0813019002f48d345889c424387a540a40a3c02c21271dabd338de660e84a2c2a29240c5a6a2fd03550701539cc4899354a3c818c602920198680500990195152c07abce43e8a2163f0ce618b8d44a986562647e6918cdc1b22c6847d5c3f1c4bb3207a0d278ae661280a1c29e8244c96b3335333802c8d4714c0d0c0a73b16a45340624a9b8cd4f868073ac844f0ed4f620ca394f9161e8a0b5598e8b10ac044a04c8f5d288a729c1474a74f8289f04c2fd58749a4c812aaa7e2514660ac8760780a345497659aa102398a21c3911e9c1f09c2028abc33856a022810442a49823c54042e4ed2917a094995678ad0e6278ee485312e2d8789e5aa4ecc2602e759a8fd40a445b3a4d8b631c6b110d0a53b0e83e010dd3c1b03d3e4bc87a6d2e32ab066341907c3001804194506116c730612f670f26d2d8c21e830f32aa30495553c38add0c419060633d126310cd02310080148c024838940881a5a491967e9c8002c8007b (by decide +kernel)
  · exact packed 207 0x45181354b156093413e5a9b8a71883445470ec0b0c133532cc8d44ce0a7b340a25a10821807090200101004ca017d8c3e8ec58039764239cf21c13503311a81540d54a8afc4a1699892288b0708e84620b52c810d0e5c32cf022192241b59e2c0442b070da6f1d976608d09407aaab232146749f8bf129f0693e15874930a728a889d23c144a29c2b5d0e8132d4041eac53e598ca2853d16880e428622369c1a43a691fccb1625e533918697a883a10a368c460f6321d1244217e1012542b6294e911244c73f4d87596c9840a4e6a2782e2db314c5a8ee1e3992e789201627abab43e4ca6c26cdd2f0f83d470f0500107454120a41bc286607c1f4724ead050669d9e8e923a8cc11ac7806214330d01a0110032329c8ad2c88005100a879a50df1aa185f6118044971525c8202a501306722145451382b4e17872100513e2048f10c38101cc91270ae0b33086479190c448e206555068c2dcf34f07a492d8aa3c8312f309cc6d6119c61060055b17e2f3200601b0958628ce3257526090dcdc6524cb80e424629d4fc4885a26450d6468f92f54960232bd0c86974381491abe5dd924506cdc571a4682646c6198cd41f986563f12a288b8e43381e1644cfaa52bd142d25490115346a9c48606a5e6444532012ac9c2506c08094a4639dcb813870505dd600795c005e80066 (by decide +kernel)
  · exact packed 208 0x16cb44b91c2e04992500d8ee4e14802042224a4bd5643264d53207a0d458e26e2b8d2341323630cc66a0fcc32b1f8951445c7219c1d0b2987d1d150482906f0a1981f4ed1c702b4473d106331780a6b951242c8ca722e19678110c9120dacf16022158386d378ecbb304684a03d5559190a33a4fc5f894f8349f0ac3a49853945444e91e0a2514e15ae8740996a020f5629f2cc651429e8b2787275b10341d99a422540e6827cb53714e310688a8e1d81618266a63391a6a9c0df1aa185f6118044971525c8202a501306722145451382b4e17872100513e2048f0ec38309ccec2b93004131408da70690e9a47f32c589794ce461a5ea20e84271a30b53d94441330742516151492062d3517e81aa8380a9ce6244c9aa51e59863290903c170842000a1c29e821cc96d4334b030300d038040232c0054b066190300235869464294e3c56d824009c134d17e2f3200601b0958628ce3257526180dce565286af03836c3a503864a1abe2bc52581752f4311a2345152168f8fc3598a260e5227e1d4b10911c876116c730612f670f26d2d8c21e830f32aa30495553c38add0c4191e06331122b91891218f40b4309cc932123331ecbd374f06c0f4f92f2ba9b058ca78ad0e6278ee485312e2d8789e5aa4ecc2602e759a8fd40a445b3a4d8b631c491117ea54914232040004200074 (by decide +kernel)
  · exact packed 209 0xacc80141c1a8244c009a24e44c9a581e47f6306c111ac2864095553f128a3305643b03c531a08abb3f10e1c848c53a9f8910b44c8a1ac8d1f25ea92c04657a190d2e8702961d7c07325434a1ca1b0c15eaeb28671bab09300c6464314bf6100a033085ec22d8e60c25ece1e4da5b1843d061e65546092aaa78715ba188323c0cac224032320acf409326e0d9163407aae354e22503507320285741d347790cf8349f0ac3a49853945444e91e0a2514e15ae8740996a020f5629f2cc651429e8b2787275b10341d99a422540e6827cb53714e310688a8e1d81618266a63391a6a9c0df1aa185f6118044971525c8202a501306722145451382b4e17872100513e2048f274389c1cd23331ecbd374f06c0f4f92f2ba9b058ca78ad0e6278ee485312e2d8789e5aa4ecc2602e759a8fd40a445b3a4d8b631c491117ea5491423204010422127411832702598058160206a1a0399814f668144b42104780e14840050b8459203586946429d23c4ed820a11d273d03e333315a7ea38310f9346f11ca03b89c18058665a009564e12806040fe521a9a2569506502a4859194e45c32ca8220362430cc66a0fcc32b1f8951445c7219c1d0b2987d2b150a22909802098a046d3834874d23f9962c4bca67230d2f510742138d185a9eca2209983a128b0a8a4903169a8bf40d5446054003100077 (by decide +kernel)
  · exact packed 210 0xb7291f8910b44c8a1ac8d1f25ea92c04657a190d2e8702961d7c7f324f34a1be35430bec2300892e2a4b9350547d2614f410e64b6a19aa0181366820e9a128ae6a9903d06a2c713715c691a0991b186633507e61958fc4a8a22e390ce0e8594c3e958a82a1481e8101f1587075364944b814e64f9f67c008766e9e0d81e9f25e575360b194f15a1cc4f1dc90a625c5b0f13cb549d984c05ceb351fa81488b6749b16c6384e225054a722f4fb330ce3756126018c8c86297ec201406610bd845b1cc184bd9c3c9b4b63087a0c3ccaa8c125554f0e2b74310647818cc448ae46244861002c4327204731243877a3d52438ca4449196789c8f62c9b06e5411014101226402e963a49a5c024b85818e5002c4ea41dc3d2d136d1160de36838c908af4cf11448682ad035501c15310c4791c0fd210c6791d976608d09407aaab232146749f8bf129f0693e15874930a728a889d23c144a29c2b5d0e8132d4041eac53e598ca2853d16880e428622369c1a43a691fccb1625e533918697a883a10ab68c1a8f674af0a71883445470ec0b0c0bf532028d04032321d124420fe102a5420d2640f0403a012e00e0eb19515f8942d3312451160071d0f44120024140e0285c22c901ac34a3214e91e276c10508e939e81f19998ad1bd1c3407c600a216542b8366834920401a0205a940bca280057800ca (by decide +kernel)
  · exact packed 211 0x36024194529ecd0289666208421c1b24a25c0a7327cfb3e0043b374f06c0f4f92f2ba9b058ca78ad0e6278ee485312e2d8789e5aa4ecc2602e759a8fd40a445b3a4d8b631c6b112b4a5204e897284b30a1048d06d301582c20009122a611720417004601aa640f41a8b1c4dc57204684146c01a65586791e4643112388195541a30b73cd3c1e924b62a8f20c4bcc2731b5846711c182c56c7e21c390918a753f12216899143591a3e4bd525808caf4321a5d0e052c3af984648189435540340acec220f8245ed9063aad024793a1c148e6261983e0411c0e460e49c200de440269a2fc5e6400d87611eec5251265b8c8e410b36a25318691b29052c9ac5f4714c0d0c0a73b1d2451a8627eaf0b53d944413307425161514903a2d2e17e66b181903838353ac9c3e8659a57b1096621a0142e116480d61a5190a748f13b608284749cf40f8cccc569fa8e0343ea01bd1931314d1400b4282c0ac300ba043b09a7eaa8952b9a4531a4588d9fc860eade9c2346e9b34cc338186633507e61958fc4a8a22e390ce0e8594c3e9b8a84a148660807b42246bd2c04e689b8843c9da423003644b489721868112c0a860100c92817077374a4328e53e4587a282d5663a2c42b011281323d74a229ca7051d29d3e0a27c130bf561d2693204aaa9f89451982b20981e658d0e00a8a8c4511186d840005d800cb (by decide +kernel)
  · exact packed 212 0x45d549d9b4b630b08ce3083002ad8bf179900361d847bb14924995032160405e220582a182342501eaaac8c8519d27e2fc4a101a468561224405c1291134504b200c8218700c938cd1a970070758ca8afc4a1699892288b05a8e8fd208d47b3a578538c41a22a38763586082a99232fa985966d942430c63510881b1bc1c1c0a5875f308c9031288aa801f1587075364944b814e64f9f67c008766e9e0d81e9f25e575360b194f15a1cc4f1dc90a625c5b0f13cb549d984c05ceb351fa81488b6749b16c638d6225694a409d12e50966142091a0da6043058d401560ccc4340285c22c901ac34a3214e91e276c10508e939e81f19998ad3f51c0687d4037a3262521a268968b83b9ba52194729f22c3d1416ab31d16215808940991eba5114e49828ee4e8424c360a2248484c47ab6d2440860ca294f668dc4b3d1040f0404b3927cbd2208494200b504268ab02cdc3c9e474109381c0e4c091a1c4c138229a4b4e64d0546962262af08032aa2114c5203aa8390fa28858fc339862e3512a61958c31fa6c63234e0b7b4c861ba369c1a43a691fc951609e531c0ae100108f12090110311892350e3281605d4bd0c4688d145485a3e3f0d63c8994c48a022a50576c22e4082e008c0354c81e83516389b8ae408d0828d8034cab0cf23c8c8622471032aa834616e79a783d24928551c018901000058000cb (by decide +kernel)
  · exact packed 213 0x30a1220e83c8509413a50a40d040ada104939a90cb4249ca29f59a57b1096621a0142e116480d61a5190a748f13b608284749cf40f8cccc569fa8e0343ea01bd1931314d11a0b4a02c0fd1c3028d3218a62b08100194632531763c8a8fc4885a26450d6468f92f549602338d0c921740c28090d41251837844a204a46b43955678134202217eac3a4d264095553f128a3305641003cb41a1381c06d302182c6400a1e663e4ca6c26cdd2f0043d3ecf0730ec973e1b29f0e00a0f929153a8182b611403fa50af64900292804820971173b8901b66d44a630d236520a59358be8e2981a1814e763a48a350c4fd5e16a7b28882660e84a2c2a2920745a5c2fccd63016073286a75980d44a9865630c7e9b18c8d382ded32186e8da70690e9a47f254587e94c702ba8eaa3785e9c268904417080018106490806438fa541b81a040b9a8600ecc86116c730612f670f26d2d8c21e830f32aa30495553c38add0c4191e0656112019190567a04993706c8b1a11f5728c71094c89e3542537172671102a6e948cb0c88c9353d88328e53e4587a282d5663a2c42b011281323d74a229c93051dc9d084986c14449090988f56da48810c194529ecd1b8967a20822082b6722d5726e2f444021be401d8426a2f91e5401616344f2b6294e911244c73f4d87596c9840a4e6a2782e2db314c5a8ee1e3992e1792000278000e (by decide +kernel)
  · exact packed 214 0x82a262943c08261a5839438b821120086e100232224aab4f0ce129b9466aa3e64458e26e2b9023420a3600d32ac33c11231a089304840a11d273d03e333315a7ea380d0fa806f464c4c5344682d280b03f470c0a34c86297ec203406380bcfd5512a57348a6348b11b3f90c1d5bd38468dd36699867030cc66a0fc3f2b1ea950286a2a980ba159c80e0399087b58201c9ba5232c32b624dac620eea02bd923b0a49d121904d53d040c92d1066ab68a13086b7b4854479f88801028941d028540d48010c2c1a054bf17170070758ca8afc4a1699892038b0528e8690487075364944b814e64f9f67c008766e9e0d81e9f25e575360b194f15a1cc4f1dc90a625c5b0f13cb549d984c05ceb351fa81488b6749b16c63892222fd4a922847c08250843304062a910d399d02704534a33046b1e22c850a034c4241585c0d4d010ccc0d8049c059689808038608d09407aaab232146749f8bf129f0693e15874930a728a889d23c144a29c2b5d0e8132d4041eac53e5992a284111602849193ca90cb0149c961f4a519236af030224c9c95f5e8901b66d44a630d236520a59358be8e2981a1814e763a48a350c55b5e2c07b0311842350ad280520d2c0ba97a188d11a28a90b47c7e1ac79132989140454a0aed845ca385c225801f1dc440315c081e97cc22d8e60c25ece1e4da5b1843d061e65546092aaa78005b80083 (by decide +kernel)
  · exact packed 215 0x75a54441f89656018163284097029cc9f3ecf8010ecdd3c1b03d3e4bcaea6c16329e2b43989e3b9214c4b8b61e2796a93b30980b9d66a3f5029116ce9362d8c720c445c294bf251962b4d0eac22807f4a15ec91d8524e890c826a9e8206496883355b4507443351a4a5260ba0d290b2028388225836641122e1a802ac1998868290b826920329d87308994154dd7871905603d8188c211a876940a306a90af3d49c52a44dc3e8e81402cc0668d4b80383ac65457e250b4cc4901c5837c746d0257c6b1ac304154c9197d4c2cb36ca12186afa88990db30bd3f4e4c732cd019280c03104094210c55221a730c84e56268324408812120086e100232224aab4f0ce129b9466a912643c4e22903c5f4009ea10e8421c820200c9ba52194729f22c3d1416ab31d16215808940991eba5114e53828e94e9f0513e0985fab0e9349902504cfc8928c891a1fa6f3303e0fa392756828334ecf47491d46608563c4510a6490908439f05407ce8a423c891522cb9394b87e974243ba5e86234468a2a42d1f1606b14c4c7a114bf072b4d73715c811a1051b006995619e479190c448e206555068c2dcf34f07a492d8aa3c8312f309cc6d6119c3d0618e5b1a8be4795026858fd3ca6c63234e0b7b4c861ba369c1a43a691fc95161fa531c0ae06aa8bf1799003605847eb1540468d038629608c9696c688626255d26150c40062000bb (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
private theorem cases_216 (n : ℕ) (lo : 216 ≤ n) (hi : n ≤ 227) :
    ∃ a : ℕ → ℤ, Set.BijOn a (Set.Icc 0 (2*n)) (Set.Icc (-(n:ℤ)) n) ∧
      ∀ i : ℕ, 0 < i → i < 2*n → IsSquare (a i^2 - 4*a (i-1)*a (i+1)) := by
  interval_cases n
  · exact packed 216 0x305641003cb41a1381c4ed304882cc851a1e7e38c4a2623d5b692204306514a7b346e259e88208820ad9c8b55c93cbd0dc0805884583c89e6e158127203856642f8d63586082a99232fa985966d942430d17510821b280ee40170af120fe296119206251155003e2b0e0ea6c92897029cc9f3ecf8010ecdd3c1b03d3e4bc87a6c6432912660c0025b8b870179faaa254ae6914c69162367f2183ab7a708d1ba6cd330ce06198cd41f9d6563292a05980cd1a970070758ca8afc4a16998923e8b05a0e8ea54042123b8a249931444e91e0a2514e15ae8740996a020f5629f2cc65141ba8b080726e948cb0c9c093671887a051b16c10ea1641765d869466a87e643e0e2178588e43b08b63983097b38793696c610f418799551824aaa9e1c56e8620c8f032b08900c8c82b3d024c9b836568d008ab86a6b97042240109c200324421a9a3144e941ccc452280843404007300c51919003605847eb1540468d038629608c969406881a623f4de6607c1f4724ead050669d9e8e923a8cc1134786ca1462189fa543601a9eaf94865a124e514facd2bd884b310d0521704d240653b0e6113282a9baf0e320ac07b0311892350e3281605d4bd0c4688d145485a3e3f0d63c898f84892a2a44cce34114f0561ca4448c9a8a2ad285a1d8401ace8b6294e911244c73f4d87596c9840a4e6a2782e2db314c5a8ee1e3992e5f920002780069 (by decide +kernel)
  · exact packed 217 0x302c23f58aa0234681c314b0464b4a03440d311fa6f3303e0fa392756828330ccf44991c56029d24c29ca2a22748f05128a70ad743a04cb50107ab14f966328a14f45970392c1883c850c8139f0a42d4a87f94d1c26aa2b23993e7d9f0021d9ba783607a7c9790f4d8c865224cc18004b7170e02f47d549415d47372d0d9241109c200ae040f4be6116c730612f670f26d2d8c21e830f32aa30495553c38add0c4192e065f112da2a1ac6a362d821d42c82ecbb0d28cd547cc88b1c4f4570446836c8c5e82526559e2b43989e3b9214c4b8b61e2796a93b30980b9d66a3f5029116ce9362d8c720c445c294bf251962b4d0eac22807f4a15ec92005250090f92e14877285040385470189101c3f47886a1540608e6423ccfe2402d303a1fabc2d4f651104cc1d0945854524548b5525f83a2c4e926a41d98848310b8669a00ca58a05782232170422a0104720328b9194e4a932d11220ea875a19e288d87e4c8884e1c8207203856642f8d63586082a99232fa985966d942430d3b510c41b28d30861f449090988f56da48810d85451a8cd3358c0581cca1a9d6603512a61958c31fa6c63234e0b7b4c861b8d69c18c3a2c04443290c20f2101a10a682c3c9021630c069c2f4b0601a0500d04002a10ff398dc1958d185792d7a6b8263432146749f8bf129e46944d584a914f8338f22a3f12216899143591a3e4bd525808c00430005d (by decide +kernel)
  · exact packed 218 0x212e002d9430fa248484c47ab6d244086c2a28d46699ac602c0e650d4eb301a895464ac8f0fd2c6d0f48810ca43083c8406a269a3f4f29b18c8d382ded33106eb02708020160c0340a01a08005421fe731b832b1a30af25af4d704c686428ce93f17e253c8d289ab095229f0671e4547e2442d132286b2347c97aa4b01195e86434ba1c0a5875f308c94d12865a80bf3a9702b20c94b6294e911244c73f4d87596c9840a4e6a2782e2db314c5a8ee1e3992e78921262797ab41ed5607024600b10008458d08fab9463897664641aa43869b15db58a16d1b0be3509754218891c40caaa0d185b9e69e0f4925b154790625e61398dac23388e0c2ceb61d90e67a608a08a4846669a00ca58145798a3232006c0b08fd62a808d1a070c52c1192d280d1034c47e9bccc0f83e8e49d5a0a0cc333d126471580a74930a728a889d23c144a29c2b5d0e8132d4041eac53e598ca2853d165c0e4b0620f2143204e7c290b52a1fe534709aa8ac8e64f9f67c008766e9e0d81e9f25e43d36321948933060012dc5c380bd1f551dc574e0dca4201485c27490074eca924ca9162a2bf1285a66248a22c16a3a3f482981ec485e1e6741cc16a01fd0d211fac12210a380f0070e142312902a05a09173b8901b66d44a630d236520a59358bebe29856181c8d61c990220387e080a24e5a132708d8f0679702419488ca32d5b3916ab92797a0c81000108001d (by decide +kernel)
  · exact packed 219 0x95300950b29873584cc3c364d75f104193f47886a1540608e6423ccfe2402d303a1fabc2d4f651104cc1d0945854524548b5525f83a2c4e926a41d98848310b8669a0b6a58dd57814ab1843829004b52a1fe534709aa8ac8e64f9f67c008766e9e0d81e9f25e575360b194f15a1cc4f1dc90a625c5b0f13cb549d984c05ceb351fa81488b6749b16c63906222e14a5f928cb15a6875611403fa50af64900293204856971856d8903150554381e4bf41044093d08c8b1a03d571aa711281a83990262ba409a3008018200702800e080804e5f8b8d403b0ac64419a38a2895218f40f4b0a48f221196d1a83f0fcac7aa54741a98860074289b18c8d382ded32186e35a709d0e9d011125a48623c91092267d320964c230012213c212d408adaf5945c9fa7202196628c8c801b02c23f58aa0234681c314b0464b4a03440d311fa6f3303e0fa392756828330ccf44991c56029d24c29ca2a22748f05128a70ad743a04cb50107ab14f966328a14f45840393918894290d410112845e9ae098d0c8519d27e2fc4a791a5135612a453e0ce3c8a8fc4885a26450d6468f92f54848233f50c7b9dcac2e8d66e1245e40054870d362bb6b142da3617c6a12ea843112388195541a30b73cd3c1e924b62a8f20c4bcc2731b5846711c1866d6c3aa1d68678a2361f9322213872081c80e15990be358d61820aa648cbea61659b65090c34ed440506c004c000d5 (by decide +kernel)
  · exact packed 220 0x501607e8e18146990c5315840d00c34192c49803cccd0af52e2bb56dc370f66baf8820c9fa3c4350aa030473211e67f12016501d0735e0ca1526822a41d98848310b8669a0b6a5881579a4ab1d02421101554115a31321b640170af120fe29611929a250cb5007a75168561c8107b1794441330742516151491522d5497e128b01149a54732802cb0300344025e8c39042cda894c61a46ca414b26b17d7c530ac30391ac3932044070fc101449cb4264751b222cf5490e32911946580a7249d726412cf7371fa5d090ee97a188d11a28a90b47c7e1ac79131f091254548999cf22297eac3a4d264094133f2f4a3224686a35d28421c82008148a7b10651ca7c8b0f4505aacc7458856022502647ae9445394e0a3a53a2b1449326066050508e939e81f19998ad3f51c0687d4037a3262061a24f96822049e846458d08fab9463897664641aa43869b15db58a16d1b0be3509754218891c40caaa0d185b9e69e0f4925b154790625e61398dac2338ca0c030b61c0a003820201397e2e3500ec2b191066ab68a30086b5b48ae0dade9c2346e9b34cfd3822663210f230a6843068f40f4b0a48f221196d1a83f0fcac7aa54741a9b8600b4283c1f48d5503c1d1843829004b52a1fe534709aa8ac8e64f9f67c008766e9e0d81e9f25e575360b194f15a1cc4f1dc90a625c5b0f13cb549d984c05ceb351fa81488b6749b16c63906224f14a919280047800d9 (by decide +kernel)
  · exact packed 221 0x122251b9b6c22d8e60c25ece1e4da5b1843d061e65546092aaa78715ba188325c0cbe225b454358d46c5b043a85905d9ca1a581aa8a1119846328d0149b891228b8072109822980648d8dd0aab0b94955c439dcbe3382e103b8ae9c1b94840290b84e9200e9d952499522c5457e250b4cc49144582d4747e905303d890bc3cce83982d403fa1a423f58244214701e1421c0e062c3b492068902822c89e0e851363191a705bda6620dcf84e1f84003cb898b5d363e8d05a501607e8e18146990c52fd840680d0817b06aa375b2a625c5b0f13cb549d984c05ceb351fa81488b6749b16c63906225614a7a928ee55a5a6830c868133c640917c502bc649a1a42331260cb43ccc7c994d84d9ba5e0087a7d9e0e61daa27c4713e7fac8b5269f053400a862a910d399d8272fd34d1b34da04af8d63586082a99232fa985966d947230c155102e21030021c0102c1006e84160f21985839079081b1e4547e2442d132286b2347c97aa4b01195e86434ba1c0a5875f308c9031288aa808d15a1c752dc4801264942300c0842c9cae2f455392768f1d83ac4ab01243998c602890318b80b03994353acc06a255192b23c3f4b1b46d22007291d24b248227ead11251912343f4de6607c1f4724ead05066199e893238ac053a49853945444e91e0a2514e15ae8740996a020f5629f2cc651429e8b4a87255b116d6e864195512ca33208b3f1aa710781a1b990005780045 (by decide +kernel)
  · exact packed 222 0x131a190a343cfc4c8954c4793014551808e2b1433817263631a63f869585ca4aae21cee5f19c17081dc574e0dca4201485c27490074eca924ca9162a2bf1285a66248a22c16a3a3f482981ec485e1e6741cc16a01fc4721210c10ccf44991c56029d24c29ca2a22748f05128a70ad743a04cb50107ab163966728a0766d8c21c1e81e961491e44232da3507e75958ca4a96a600706a759387d0caa8af46d2c51214b3340221d26896660b8d22433ac6304226a35cd04208020008a02384844009a2464548aae22d14682188c0d0888a9e0bc159f09c01080279707c108ca0e2c0e64d8d8d81e9f25e43d36971948c3330cc828c64a62ec79151f8910b44c8a1ac8d1f25ea92c04657a190d2e8702961d7cc2325344a2eaa05e0eab8310c76e1fa6f3303e7ea391e56a023c398e246378420401616344f2b6294e911244c73f4d87596c9840a4e6a2782e2db314c5a9ba1e60d2e843640d5517e2f32006c0b08fd62a808d1e070332c08d2503207420862ba29595ea00334053490b3452139666420c2a9013d8741070d15cda42d8c4305084e5a05812158104d06a6869524c401b2d7a559322466d9e4721d845b1cc184bd9c3c9b4b63087a0c3ccaa8c125554f0e2b7431064b8197c44b68a8691a8d3b614a4c9d6b43d4fa020dcf5391cc3b544f88e27cff5916a4d3e0a62c151815200e390e9babe358d61820aa648cbea61659b65090c34ed440506c004c000d5 (by decide +kernel)
  · exact packed 223 0x6411044202b48445864e237844462b6d016c8a9f22c3d1416ab31d16215808940991eba5114e53828e94e8ac5124c9819815082388e7a5018239908f33f8900b4c0e87eaf0b53d94441330742516151491522d5497e0e8b13a49a9076521209c2e0ee4002e6e2f8ae438412533ab0771fd5cc62e4b90d286d3470c68a1c044561b26819c128f1c4fd1e198ad3f51c6387d7037af0dc5d5889a1d5845030e940e19286af8af149605d4bd0c4688d145485a3e3f0d63c8994c488b22a6c576d6285b46c2f8d425d508622471032aa834616e79a783d2496c551e41897984e636b08ce23830cdad89943af4cf0b4484caacea5e8d812408902696934659ea62154d20f1f4290a03a011482a90991011395ccd56134680215860004c8494cc760352569326df13856d0ad01d4ca08d12448c5792cee1b95a5c555b6520c4d1410fa331c09e278b810108781c0c00830080c62801616344f2b6294e911244c73f4d87596c9840a4e6a2782e2db314c5a9ba1e60d2e843640d5517e2f32006c0b08fd62a808d02070ad2c0054521e8f3204a099f97a5188e343a1aea2b18a708aa8851f52c75abc1c0c96a4e3286a75980d44aa32564787e963687a4412a5201c1e1e10cd72514c0710d386c1cc7307200650f46c6c26cdd2f0043d3ecf0730ed513e2389f3fd645a934f8298b05460548038e43a6eaf8d63586082a99232fa985966d942430d3b510141b3ed309cb54000e80072 (by decide +kernel)
  · exact packed 224 0x704088190f4241e0ac230d0101103712032010802a628b8ec06a4ad264dbe270ada15a03a99411a248918af259dc372b4b8aab6ca4189a28235c661313d75622687561140c3a503864a1abe2bc52581752f4311a2345152168f8fc358f226531222c8a9b15db58a16d1b0be3509754218891c40caaa0d185b9e69e0f4925b154790625e61398dac2338d60c1d0b6569088b0c9c46f0888c56da02d9153e4587a282d5663a2c42b011281323d74a229ca7051d29d158a2499303302a104711cf4a030473211e67f12016981d0fd5e16a7b28882660e84a2c2a2922a45aa92fc1d1627493520eca4241385c1dc8005cdc5f15c870824a67560ee3fab98c5c9da1a4d9a67e9c04d31a94794102ced380bd63102cf118122a850f53ea6869594c45d32c7f6e0ec113a0246832128600ec084e4e47d8740a6aa769812036cda894c61a46ca414b26b17d7c530743001dacc0b74581c9f0a42d4a87f94d1c26aa2b23993e7d9f0741d8e878040082c8707f109b03d3e4bc13a6cd8328860e298e66ba703c0380e4a254863d03d2c2923c88465b46a0fceb2b194952d4c00e0d4eb270fa195515ebfa593d42a90d7304cc8f1c4fd1e198ad3f51c4487d12378263432146879f80512ab48f02114a02c0fd1c3028d3218a5fb080d01a102f60d546eb654c4b8b61e2796a93b30980b9d66a3f5029116ce9362d8c709c4404a95445e8c63648d0e7609c334d210cd380800a94000558005a (by decide +kernel)
  · exact packed 225 0x272723ec3a053553b4c0901b66d44a630d236520a59358bebe2983a1800ed6605ba2c0e4f85216a543fca68e13551591cc9f3ecf8010ecdd3c1b03d3e4bc13a6cd8328860e298e66ba703c0380e4a254863d03d2c2923c88465b46a0fceb2b194952d4c00e0d4eb270fa195515e53a5945429d01111d8cbd35c131a190a343cfc028955a478108a501607e8e18146990c52fd840680d0817b06aa375b2a625c5b0f13cb549d984c05ceb351fa81488b6749b16c6384e225054ac92f55833010c81b980628b8ec06a4ad264dbe270ada15a03a99411a248918af259dc372b4b8aab6ca418906822086658870fa27832e00644e0600430020c020318a010859603c9fe9a5e99e018914955a68cb1dcc42e1a43c0400014514c8259f50e708d85a31890588488e43b08b63983097b38793696c610f418799551824aaa9e1c56e8620c97032f8896d150d6351b16c0b2a1531763c8a8fc4885a26450d6468f92f54960232bd0c869743814b0ebe611929a25175502f0755c18863b70fd379981f3f51c8f2b4671e1b271110128a1a11c56286702e4c6c634c7f0d2b0b94955c439dcbe3382e103b8ae9c1b94840290b84e9200e9d952499522c5457e250b4cc49144582d4747e905303d890bc3cce83982d403f88e4242182199e893238ac053a49853945444e91e0a2514e15ae8740996a020f5629f2cc5b142b68b1108ae234116462b4de110646421064200f6440302a6a8d80010800cd (by decide +kernel)
  · exact packed 226 0x18b688a0af4552c4a85d403f88e4242182199e893238ac053a49853945444e91e0a2514e15ae8740996a020f5629f2cc5b142b68b1108ae23411646314de390648e2b1433817263631a63f869585ca4aae21cee5f19c17081dc574e0dca4201485c27490074eca924ca9162a2bf0e05a16a48d8328860e298e66ba706c039264a309ba6c9704910a907d2849cb2b2cc4189229a2bc961e06508321b8403e1485a950ff29a384d545647327cfb3e0043b374f06c0f53b2f3489b7319034371756611a2345152168f8fc358f226531222c8a9b15db58a16d1b0be3509754218891c40caaa0d185b9e69e0f4925b154790625e61398dac23386e0c0b2b656db6620dcaf4321a5d0e052c3af98464a68945d540131d4d7621a24f3a06641a094c5a9ba1e60d2e843640d5517e2f32006c0b08fd62a808d02070ad2c0054521e8f3204a099f91251912343f4de6607cfd4723cad30478a41c44f33344d7320c4943007604272723ec3a053553b4c0901b66d44a630d236520a59358bebe298da181bed6080125a8e8fd20ac07b02178c9ad125159d8df1c5a4218347a07a5852479108cb68d41f87e563d52a3a0d4d4300a814260e8021404412070042304060a1020089da46264725a2f4571b06427194380c02cbd2d1ecab1f02477160eb351fa81488b6749b16c639a22202d4aa51e5040b3b4e060d8c88b3cca438ca443dc865c0541571048cd22c5c3380512349ce685e93237920007080085 (by decide +kernel)
  · exact packed 227 0x34ab0544c8ca121d816b4a301f40828cb35c9c4201d344a2eaa0098ea6bb10d1279d03320d04a62d4dd0f30697421b206aa8bf1799003605847eb154046810385696002a290f479902504cfc8928c891a1fa6f3303e7ea391e569823c520e29e9997f6baa88562d2cc3abdcc688b09c6d1c023910e567a7c8b0f4505aacc7458856022502647ae9445394e0a3a53a2b1449326066054208e239e9406092a4239cfe1105c673411669090020a8b8b8669eee207c2a2e10cc1151d019465b46a0fc3f2b1ea951d06a7a180560a3389a56198a2340182e28a7430c46d23853d2d1c4bb6116c730612f670f26d2d8c21e830f32aa30495553c38add0c4192e065f112da2a1ac6a21ed842d42390dcdc350ec084e4e47d8740a6aa769812036cda894c61a46ca414b26b17d7c531b430335ac268243818946621b44251104cc1d0945854524548b5525f83a2c4e926a41d94848270b83b9000b9b8be2b90e10494ceac1dc7f57318b93b4349b34cfd3827e63210f2d037030201f2c04bd0e2c0e4f85216a543fca68e13551591cc9f3ecf8010ecdd3c1b03d3e4bc13a6cd83292e0e13ce6c42ac471901edd601b6468d96c5294a224cd8e2516ce93605a110c8facab203025b2ac6580f6042f1935a24a2b3b1be38b4825068e00f3bc2c1c3250d5f15e29500ba9aa19747196e523f1221689914359ce3e3b9525a990ce22a38466191010b78f95e83827270a0300902c240781c0e0085208000420004a (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
private theorem cases_228 (n : ℕ) (lo : 228 ≤ n) (hi : n ≤ 239) :
    ∃ a : ℕ → ℤ, Set.BijOn a (Set.Icc 0 (2*n)) (Set.Icc (-(n:ℤ)) n) ∧
      ∀ i : ℕ, 0 < i → i < 2*n → IsSquare (a i^2 - 4*a (i-1)*a (i+1)) := by
  interval_cases n
  · exact packed 228 0x621582bb70544c832120ec160a01c1f272d2cb08102662306012058480f0381c0102c1006e84160f21285871079d80d495a4c9b7c0815ac0b465578181ed95630644b0b590749f44a08a666c294b6b631c8d11300a503c6c23b6d886e89e3225d566c1cc27071f265361366e978021e9f67839876a89f11c4f9feb22d49a7c14c582a25ea43e4721821d0060100403e4a01089d865ea38de339105a918ee229ce6445152168f8fc3596e265d1229a949407195e86434ba1c0a5875f308c94d128baa80263a9aec43449e740cc8341298b53743cc1a5d086c81aaa2fc5e6400d81611fac55011a040e15a5800a8a43d1e64094133f224a3224687e9bccc0f9fa8e4795a608f14838a7a665fdaeaa2158b4b30eaf731a22c271b47008e443959e9f22c3d1416ab31d16215808940991eba5114e53828e94e8ac5124c9819815082388e7a501824a908e73f8441719cd0459a4240082a2e2e19a7bb881f0a8b8433045474065196d1a83f0fcac7aa54741a98860074289b18ced38318d31fc34ac2e5255710e772f8ce0b840ee2ba706e52100a42e13a4803a7654926548b1515f8942d33124511606d1d146410e04226988cd189b4095f1ac6b0c105532465f530b2cdb284861a76a2028367da61396a8ec1d370e4390210b3521e376b142da3617c6a12ea843112388195541a30b73cd3c1e924b62a8f20c4bcc2731b584671c4184f56cd22ecc32d28ae106046a21d1582e338d048998bf2680025000e4 (by decide +kernel)
  · exact packed 229 0x20099671b844070bc600baa418416760352569326df02056b02d0fd5e20e7b0088242a10f3219d019465b46a0fc3f2b1ea951d06a76180400a08090571a0421109446072080604e018d81d07800011a41c2a0c5794d0f2553d1b614988761c8160404c7acb385146719c882d48c77114e732228a90b47c7e1acb7132e8914d4a4a038caf4321a5d0e052c3af98464a68945d540131d4d7621a24f3a06641a094c5a9ba1e60d2e843640d5517e2f32006c0b08fd62a808d02070ad2c029452808f23c44892c47f281ae612802a0a9d93e459a628461665c9391732a384d545647327c033e1ca3b3b00edab792e729429c40c928c085d7713b4cf4118ca53804d0b1fa794d8c6769c18c698fe1a5617292ab8873b97c6705c207715d38372d08066d70712ed545b0ac185553c38add0c4192e065f112da2a0046a2f2d80cc6e7a284b5351d84b0d0805fab0e9349902504cfc8928c891a1fa6f3303e7ea391e569823c520e29e9997f6baa8850dd2c982bc251715281340a6388a8e93e894114ccd88696d3463a1e5a424dac82ac3d2f354dd54cf001af460528902404c185608cf109298d14f1906e1500c3a1ce682542ea01fc4721210c10ccf44991c56029d24c29ca2a22748f05128a70ad742504c4c011fc4829494b433423191609b4e4e47d8740a6aa769812036cda894c61a46ca414b26b17d7c531b43037dac07024cc1d0945854524548b5525f84a2c2cd269a1cd04102aacc6e19618170007200087 (by decide +kernel)
  · exact packed 230 0x4b4211abd04072168582100860174811859af0ed2a9c82166d44a630d236520a59358bebe2989a180c6d6180e616010740a1ea600fc6a6a255192b1d03f3cdb43a864b021a385c530a878b20ac688fe12224462833c90561161c2dc3ac02945d1b0dcdb5516c2b061554f0e2b7431064b8197c44b68a86b1a887b610b509ec37030d40b380dd3b11e0f0a8cec2a90131eb2ce14519c67220b5231dc4539cc88a2a42d1f1f86b2dc4cba2453529280e32bd0c869743814b0ebe611929a251755004c7535d886893ce819906825316a6e879834ba10d9035545f8bcc801b02c23f58aa0234081c2b4b00a514a023c8f11224b1304a08c985182ba70b8449001c9b9113d9801b5fd2c9ea15486b98266478e27e8f0cc569fa8e2243e891bc131a190a3244fc5d8949413bd6e20e97677b90a2209983a128b0a8a48a916aa4bf354584fa4c84438d00c4104011b3165658003144d347e9e536319da70631a63f869585ca3eae230ee7a988440a8a8981b1b81e11053041d80d495a4c9b7c4e15a8eb414932799d07305a807f11c8484304333d126471580a74930a728a889d23c144a29c2b5d09413130047f120a5252d0cd17c64c0a6ca025ae2e6114b69f22cd314230b32e49c8b9951c26aa2b23993e019f0e51d9d8076d5bc97395674e0bc492518c951a0b9072aad54d18e879690936b20ab0f4bc08375303c1c0104c180b034100201de904c15e128b8a9409a0531c454749f460089b06c1bc486d9a4000480072 (by decide +kernel)
  · exact packed 231 0x788494c68a38c82c0a83a970f3219d019465b46a0fc3f2b1ea951d06a621801d0a26c633b4e0c634c7f0d2b0b94955c879dc4a338fa842403a28070895623ecf1c0467a988440a8a8981b1b81e11053041d80d495a4c9b7c4e15a8eb414932799d07305a807f11c8484304333d126471580a74930a728a889d23c144a29c2b5d09413130047f1205b25250cd0d4e41416c080607204334028232d346616620094e6a924ca9162a2bf1285a66248a22c1de3a0e882f5b90945d976e22444e64094133f224a3224687e9bccc0f9fa8e4795a608f14838a7a665fdae60215114b0721b448f69c1b91840232b8304ae891848f28280b10a444ad23c0845280b03f470c0a34c86297ec203406840bd83551bad95312e41878e85a9a28235c661313d75622687561140c3a503864a1abe2bc52a017535432e8e32dca47e2442d132286b4947cdeaa42673af8d63586082a99232fa985966d947230d2f510a0213c1189d991182ab02e617c968226c23192066900062aaa68213cb00a51746c3736d545b0ac185553c38add0c4192e065f112da2a1ac6a21ed842d427b0dc0c3502ce019cec1003c4f0b004094508ccb220136730ae13287a97a90f91c950874c180080403d3c320dd424bc87aad3436aaa5a2e58e9535494070bc6859d8c97125b54e1d8e5395bc0181ce61daa27c4713e8bac8b926a306534c9c9f2cc5b142b68b2808ab034100201de904c15e128b8a9409a0531c454749f46008a406c17448432f4005e00017 (by decide +kernel)
  · exact packed 232 0x1419e642b0010e16a393403a7a231346616620094e6a924ca9162a2bf1285a66248a22c1de3a0e882f5b90945d976e22444e64094133f224a3224687e9bccc0f9fa8e4795a608f14838a7a665fdaeaa214374b260af3bc5c13205cb6e1405b605cc2f92d684d94a322719a63928be0ba068459596000c5134d1fa794d8c6769c18c698fe1a561728fab88c3b9ea622002a242604e28056022502647ae9445394e0a3a53a2b1449326066054208e239e940608e6423ccfe2402c2c3a208bc1cc905e14c050b0aa69370fa3a050f53007e353512a8c958e81f9e6da1d4325810d1c2e298543c59056344010911e232002268240242002a441341a37004e839390e03c010013a0dd3b11e0f0a8cec2a90131eb2ce14519c67220d1230b6454f916698a118599724e45cca8e13551591cc9f00cf8728ecec03b6ade4b9cab3a705e24928c64a8d05c839556aa68c743cb4849b5905587a5e6a9ba469e11d5e80821054d480154d008338c0020c866340483607e24144122406d9b51298c348d9482964d62faf8a609860deb592573a28a90b47c7e1acb7132e8914d4a4a038caf4321a5d0e052c3af98464a68945d540131d4d7621a24f3a06641a094c5a9ba1e60d2e843640d5517e2f32006c0b08fd62a808d02070ad2c029452808f314445aac4981b9362a464c28c15d385c22480444dc379ec30438b00c2a4087ca8580528ba361b9b6aa2d8560c2aa9e1c56e8620c97032f8896d150d2351a76c09c9964d68928ac006f800d2 (by decide +kernel)
  · exact packed 233 0x2222e591d2889b86f3d9bc8722c185016d81730be4b41136208c91e348a02250180da38047221cacf4f916698a118599724e45cca8e13551591cc9f00cf8728ecec03b6ade4b9cab3a705e24928c64a8d05c839556aa68c743cb4849b590559f25e115ba4408c880210a8427c8604064b02e20254060821c2e06e400ce120c02e90230b35e1da5539042cda894c61a46ca414b26b17d7c531f4304b5ac6095d3430a98501a9c8aa2d8560c2aa9e1c56e8620c97032f8896d150d63510f6c216a13806e469a947589801b5fd2c9ea15486b98266478e27e8f0cc569fa8e2243e891bc131a190a304cfc26094050103e27051768cb68d41f87e563d52a3a0d45c300da142cc2aad23c0845280b03f470c0a34c86297ec203406840bd83551bad95312e41878e85a9a28235c661313d75622687561140c3a503864a1abe2bc52a017535432e8e32dca47e2442d132286b39c7c772a4b53219c454508ccb220136730ae10a87a47a90dd338040f010ece93a0ec39288dc0dc20ac1dc7f57318b92e434a1b4c5631a66703b01a92b49936f89c2b51d6829264f33a0e60b500fe2390908608667a24c8e2b014e92614e515113a478289453b3eba41c26a039d606820040645200d2bd7c711e44808534791e44c0b16c78134c4358c40e049983a128b0a8a48a916aa4bf0945859a4d34398f82032d9828b341e009be0812da2902f460121d26c1c422681f4a91519653531027892997658383939190482b08b0e16e1d6014a3d8d8006d80098 (by decide +kernel)
  · exact packed 234 0x1976f9d0270e170372006709060174811859af0ed2a9c82166d44a630d236520a59358bebe298fa1825ad6304ae9a1854c280d4e45516c2b061554f0e2b7431064b8197c44b68a86b1a887b610b509c037234d4a3ac4c00dafe964f50aa435d4933010711c5d4781e471012b0771fd5cc62e4b90d286d3158c6999c0e806ba6d2051768cb68d41f87e563d52a3a0d51c301521412da2902f460121d26c1c422681f4a91519653531027892997658383939190482b08b0e16e1d6014a7c8d9756d99c415f1340d1219171200af58120a0101076833ee72502647ae9445394e0a3a53a2b1449326066054208e239e940608e6423ccfe2902d473a09c9921568200ac430b0f4150805c88260b63c09a621ac6207024cc1d0945854524548b5525f84a2c2cd269a1cc7c10196cc1459a0a00464040105427cb842864882191084114087c88d906ea125e43d569a1b5552d172c74a9aa4a0385e342cec64b892daa70ec729cade00c0e730ed513e2389f45d645c93518329a64e4f966728a04745b68cf50088283811e6008222410d22f8c9814d9404b22dcc6f16c6f0622287590f6539b996749fa3c3315a7ea38890fa246f04c686428d0f3f00a255691e0422940581fa386051a64314bf61062033305e76041d26e00872009d06e9d88f078546761548098f59670a28ce339105a918ee229ce6445152168f8fc3596e265d1229a949407195e86434ba1c0a5875f308c94d128baa80263a9aec43449e740cc8341298b53743cc1a5c006c800aa (by decide +kernel)
  · exact packed 235 0xbaa14083ca92ea520e260999426b898162d8f0269886b1881c09330742516151491522d5497e128b0b349a68731f04065b3051668280119010041509f2e10a19220864421045021f223641ba849790f55a686d554b45cb1d2a6a9280e178d0b3b192e24b6a9c3b1ca72b7803039cc3b544f88e27d17591724d460ca699393e599ca2811d16da33d40220a0e0479802088904348be32605365012c8b731bc5b1bc1888a1d643d94e6e659d27e8f0cc569fa8e2243e891bc131a190a343cfc028955a478108a501607e8e18146990c52fd840680d0817b06aa375b2a625c830f1d0b5345046b8cc2627aeac44d0eac2281874a070c94357c578a5402ea6a865d1c65b948fc4885a26450d6738f8ee5496a643388a8a1199644026ce615c2150f48f521ba670081e021d9d2741d872511b81b841583b8feae6317276869366983a70310c63a050f53007e353512a8c958141f83eda015764d09c940109c9851d2c4686ce058a166a43c6ed6285b46c2f8d425d508622471032aa831596eaa2786a0c298b64d1c8609411930a30570e170372006709060174811859af0ed2a9c82166d44a630d236520a59358bebe2981a18182d6345d610054c5171d80d495a4c9b7c4e15a8eb414932799d07305a807f11c8484304333d126471580a74930a728a889d23c144a29d9f5d20e13501ceb03410020322900695ebe388ce242ea9a3e482c036cb71b116a52403a720701c5632ec83c472a632ccb2515281340a6388a8e93e8c011480d825890005e800d1 (by decide +kernel)
  · exact packed 236 0x30976039704a1388a043e446c8375092f21eab4d0daaa968b963a54d52501c2f1a1676325c496d53876394e56f0060739876a89f11c4fa2eb22e49a8c194d32727cb33945023a2db467a8044401c08030034101cc541d844be2681a24322e24015eb0241402020ed067dce4a04c8f5d288a729c1474a7456289264c0cc0a8411c473d280c11cc84799fc5205a8e7413932c9ad125159d8df4cda42b035433817263631a63f869585c8e2ae3c0ee38808083ca92ea520e29e9997f6b9808551d2c4686ce058a166a43c6ed6285b46c2f8d425d508622471032aa831596eaa2786a0c298b64d1c8609411930a30570e170372006709060174811859af0ed2a9c82166d44a630d236520a59358bebe2981a18182d6345d63d0542017220982d8f08f9891e18846cc5a19a2f8c9814d9404b22dcc6f16c6f0622287590f6539b996749fa3c3315a7ea38890fa246f04c686428d0f3f00a255691e0422940581fa386051a64314bf6101a034205ec1aa8dd6ca989720c3c742d4d1411ae330989ebab11343ab08a061d281c3250d5f15e29500ba9aa19747196e523f1221689914359ce3e3b9525a990ce22a28466591009b3985708543d23d486e99c020780876749d0761c9c86e1c810499d8660e84a2c2a2922a45aa92fc251602293110e606858110482401004100110485421e6433a0328cb68d41f87e563d52a3a0d51c301521412da2902f460121d26c1c422681f4a91519653531027892997658383939190482b08b0e16e1d6014a4f8d8006d80069 (by decide +kernel)
  · exact packed 237 0x90c04c9b01c8d8d8348a8243e0d8020817946098995a1a8861018d4a298c348d9482964d62faf8a63e86096b58c12ba6861530a035391545b0ac185553c38add0c4193606525128036cb5371783d40c849d9fd08608667a24c8e2b014e92614e515113a478289453b3eba41c265339d8f6816e116a97e458b1c675a9ecc6195e7e99197658383939190482b08b0e0861d6294a9cb110d58a34554a4b894b446e3c94e581dc127f13d856e1963345152168f8fc3596e265d1229a949407195e86434ba1c0a5ad5f1aac93797a3c8307120b74d91f508b43345f193029b28096a0b98332d9c8672fc2c839f5c0769721a50da68518d2d3816c935f1346d0414975290714f4ccbfb5cc042a22962dc36261ec0d5517e2f32006c0b08fd62a808d02070ad2c0b3452668f3582ad7a902c709f6ce2905a58928c23b9783a1589044a086410842223cc8674065196d1a83f0fcac7aa54741a9486007428749140818810bc64d68928acec6faa2d218c1a2421cb151074272c05c4c020e85422ca039854021d95a740e27239ce63b0055d3a23e75659d27e8f0cc569fa8e2243e891bc131a190a304cfc49094940116490449241c04908400e4b83748c6202d67570acb90c5101703c45021f223641ba849790f55a686d554b45cb1d2a6a9280e178d0b3b192e24b6a9c3b1ca72b7803039cc3b544f88e27d17591724d460ca699393e599ca2811d16da33d2422182e0465023e05d844c0505445dd885a84c21ba986a1a8f09ab8908299a6625316a09878004b800bb (by decide +kernel)
  · exact packed 238 0x1392ab14b110d8845a94900e9c81c07158cbb20651ca1ccb335106390c64228d2822303254050cc600726c1484e02810e61580872399d08b1d8bc15234a02c474521dcfb250582d6bd9c6b3853352166155691e0422940581fa386051a64314bf6101a034205ec1aa8dd6ca989734c3c842d4d3311d853070c073a30e7189405b605cc2f92d684d8aa322699a702b8400404c4810c440c804aa10aba7447ceacb3a4fd1e198ad3f51c4487d12378263432146099f89212928022c920892483809030801bd70559048205a86702e4c6e034d070d17eed390fa28858fc339862e3512a8c958141fba6da3a176a8b486306af4871b14499360b11b23869424bc87aad3436aaa5a2e58e9535494070bc6859d8c97125b54e1d8e5395bc0181ce61daa27c4713e8bac8b926a306534c9c9f2cce51408e8b6219e2e111345a252584a4f244345082e1aa0c6b57a1c3250d5f15e29500ba9aa19747196e523f1221689914359963e615527f0cc776e12a4f040123291919408f81761130141511776216a13086ea61a9763c052e2659724e891126ea36a832c6a1a1cce8421682053cc8e32bc8b66354eb2dc58c7afca608a0ed067dce4a04c8f5d288a729c14c5a74f828b9aee3dc1e8137d555e056231d932be268da08292ea520e29e9997f6b980854452c6186c743dad0d443080c6a514c61a46ca414b26b17d7c531f4304b5ac6095d3430a98501a9c8aa2d8560c2aa9e1c56e8620c9b0329289401b65a9b8bc1ea06424ecfe84304333d126470900a9a130007000093 (by decide +kernel)
  · exact packed 239 0x1aa60f32d9200906d44aaa6502119eebc735be7c03d8b7714e515113a478289453b3eba41c265339d8f6816e116a97e458b1c675a9ecc6195e01990db659f86730c5c6a255192b1d03f3cdb410864ea21918222a9909a2588a042ae9e3b97269a10851a9a84f3c46c4aa158e5d99a18701a683868bf76a207d0742cb024d60762ba7447ceacb3a4fd1e198ad3f51c4487d12378263432146879f80512ab48f02114a02c0fd1c3028d3218a5fb080d01a102f60d546eb654c4b9a61e4216a9a9886a29a98e2038f0759a8c10ba48816d1c023910e567a7c8b34c508c2ccb92722e654709aa8ac8e64f8067c394767601db56f25ce559d382f1249463254682e41caab553463a1e5a424da8e2acc72f080691409819810090a84887691b00e150006210070190200e09125442d47b21104d13a07123188b73ec943a0b42d6714ea10403a458a88c069ae72500fe239090860a4e7a4d88e6faa1d3779a80b701c89028198601ec486fda43c0e54d7521ab1468aa94971296890879310b02c0513f3620831605cc2f92d684d8aa324019a98ab87f15a188326c0ca4a25006d9566e2d07a558e92f3b830410e17089200b209128922c92011808691b8b4e100d681b86c26008761c0d14ab43510c2031a945318691b29052c9ac5f4714c4d0c11f3b1963345152168f8fc3596e265d1229a949407195e86434ba1c0a5ad5f1aac92717a2c030cc100b08c61d583b09d4b6e32edd0b08a93ad9483896a665e5ae53084fb520d005400c075140fb4d25a61130ae9cb58003980063 (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
private theorem cases_240 (n : ℕ) (lo : 240 ≤ n) (hi : n ≤ 251) :
    ∃ a : ℕ → ℤ, Set.BijOn a (Set.Icc 0 (2*n)) (Set.Icc (-(n:ℤ)) n) ∧
      ∀ i : ℕ, 0 < i → i < 2*n → IsSquare (a i^2 - 4*a (i-1)*a (i+1)) := by
  interval_cases n
  · exact packed 240 0x10124a0803b0e068a55a1a8861018d4a298c348d9482964d62faf8a63e86096b58c12ba6861070a0e03912050330c052890cab4995708d8874ed441606d5c4c388c433510e03b4cd0d31cd32543078aecd44290a3634c9e770d55742114b94d13c550208c4b1d4c8084447990ce80ca32da3507e61958fc4a9b62e00ccec332d4f3238caf22d98d53acb71631ebf2982283b419f739281323d74a229ca7053169d3e0a2e6bb8f707a04df555781588c984c8de9a0400230050bd12270630e168bca90b510a90d749ccc161c5975b296451d9bac3b70da139caac534e63c0e54d7521ab1468aa94971296885879130b0020302508026051402a20010c72623869424bc87aad3436aaa5a2e58e9535494070bc6859d8c97125b54e1d8e5395bc0181ce61daa27c4713e8bac8b926a306534c9c9f2cce51408e8b6d19e92110c1701d6810382ea61a86a3c26ae2420a6699894c5a9ba1e60d2e843640d5517e2f32006c0b08fd62a808d02070ad2c0054521e8f3204a099f91251912343f4de6607cfd4732cad47c78aeba5603aac074075d88824c5f0b2267d1189673a30e71890c5b721cc24181d46c0c06c261e0759c06105ad47b21104d13a07123188b73ec943a0b42d6714ea10403a458a88c069ae72500fe239090860a4e7a4d88ea8aa18a778aa545a1362a8c90066a62ae1fc568620c9b0329289401b6559b8b41e9563a4bcee0c104385c224802c8244a248b24807e020d06e8f9d8cb19a28a90b47c7e1acb7132e8914d4a4a038caf4321a5d0e052d6af80064800bd (by decide +kernel)
  · exact packed 241 0xf66c0994a308705600916543b0aa760906f5030ed1040621c2d1795216a21521ae939982c38b2eb60948aef37421562f4e12dc90aaa6502119eebc735be7c03d8b7714e515113a478289453b3eba41c265339d8f6816e116a97e458b1c675a9ecc6195e01990db659f86730c5c6a255192b1d03f3cdb410864ea21918222a9909a2588a042ae9e3b97269a10851a9a84f3c46c4aa158e5d99a18701a666869c476ab8880b1889da60b40daeea23d072b43510c2031a945318691b29052c9ac5f5f14c7d0c12d6b18257448c288940db589088729c541687474509f6ce3105a38929a25b908465a9d030a08eb3d9040b3f4e09f98c423cb96dc280b6c0b985f25ad09b154648033531570fe2b431064d8194944a00db09cdc778f4f402b9eea4d9de93aa1082388e7a501826b909703f9fa72755e26b0350f7225e77060821c2e112401641225124592403f010683747cec658cd145485a3e3f0d65b8997448a6a52501c657a190d2e870296b57c6ab24f05e8d00c31c988e1a5092f21eab4d0daaa968b963a54d52501c2f1a1676325c496d53876394e56f0060739876a89f11c4fa2eb22e49a8c194d32727cb33945023a2db467a4844305c075a040e0ba986a1a8f09ab8908299a6625316a6e879834ba10d9035545f8bcc801b02c23f58aa0234081c2b4b00151487a3cc8128267e44946448d0fd379981f3f51ccb2b51f1e2bae9580eab01d01d76098931942c448244c399829a3284e700e880780e02004020821816d4630c7d721a4a836118600a858160b805810000a80014 (by decide +kernel)
  · exact packed 242 0xbc781f05c02c380b295b8792a05872180c33616d692087d041183818010081382035418d6af43864a1abe2bc52a017535432e8e32dca47e2442d132286b32c7c8faa4341987e762c86e4a008b248224920e0240c2012f5c21e41358eeeab90fd06ae0f135ce4a01fc4721210c149cf49b11dcf541e8ef3bdd413815001ea926e26db6862247f0326283400562aab968668be32605365012dcb730845b4fdb87e9e482319d67018416b51ec8441344e81c48c622dcfb250e82d0b59c53a84840e8122a0490e019b0290a810010402845950ec2a9d8241bd40c3b441018870b45e5485a885486ba4e660b0e2cbad82522bbcdd08558bd384b7242aa99408467baf1cd6f9f00f62ddc53945444e91e0a2514ecfae9070994ce763da05b845aa5f9162c719d6a7b3186578066436d967e19cc3171a895464ac740fcf36d042193a88646088aa642689622810aba78ee5c9a6842146a6a13cf11b12a856397666861c06999a1a711daae2202c62276982d036bba88f41cad0d443080c6a514c61a46ca414b26b17d7c531f4304b5ac6095d12308e2502c162608e84c139129a194e6260241d0b2c093581d8ae9d11f3ab2ce93f478662b4fd471121f448de098d0c851a1e7e0144aad23c0845280b03f470c0a34c86297ec203406840bd83551bad95312e69879085aa6a621a8a6a63880e3c1d66a3042e92205b47008e443959e9f22cd314230b32e49c8b9951c26aa2b23993e019f0e51d9d8076d5bc97395674e0bc492518c951a0b9072aad54d18e879690936a38ab31cbc201a4002600004 (by decide +kernel)
  · exact packed 243 0x120402c0203014510c0829b0b77990c152304455321344b1140855d3c772e4d34210a353509e788d89542b1cbb33430e034ccd0d388ed57110163113b4c1681b5dd447a0e5686a2184063528a630d236520a59358bebe298fa1825ad6304ae8918511281b6b12110e538a82d0e8e8a13ed9c620b47125344b72108cb53a061411d67b208167e9c13f318847972db85016d81730be4b5a1362a8c90066a62ae1fc568620c9b0329289401b6139b8ef1e9e80573dd49b3bd27542104711cf4a0304d7212e07f3f4e4eabc4d606a1ee44bcee0c104385c224802c8244a248b24807e020d06e8f9d8cb19a28a90b47c7e1acb7132e8914d4a4a038caf4321a5d0e052d6af8d5649e0bd1a018639311c34a125e43d569a1b5552d172c74a9aa4a0385e342cec64b892daa70ec729cade00c0e730ed513e2389f45d645c93518329a64e4f966728a04745b68cf4908860b80eb4081c17530d4351e135712105334cc4a62d4dd0f30697421b206aa8bf1799003605847eb154046810385696002a290f479902504cfc8928c891a1fa6f3303e7ea399656a3e3c575d2b01d5603a03aec1312632858890489873305346509ce01d2e0f00f040b6a31863eb90d2541b0dc300162c016f20994a308705600916543b0aa760906f5030ed1040621c2d1795216a21521ae939982c38b2eb60948aef37421562f4e12dc90aaa6502119eebc735be7c03d8b7714e515113a478289453b3eba41c265339d8f6816e116a97e458b1c675a9ecc6195e01990db659f86730c5c6a255192b1d03f3cdb43a86400218005c (by decide +kernel)
  · exact packed 244 0x783646258ea64042223cc8674065196d1a83f30cac7e254db170066761996a7991c657916cc6a9d65b8b18f5f94c1141da0cfb9c940991eba5114e538298b4e9f051735dc7b83d026faaabc2dc46bd26421243bce109558cbb742c22a4eb6520e25a999796b8702104148c3ad06f189d8d1631405e891b079872a238d4a49094c72623869424bc87aad3436aaa5a2e58e9535494070bc6859d8c97125b54e1d8e5395bc0181ce61daa27c4713e8bac8b926a306534c9c9f2cc45142e28b280b6c0b985f25ad09b154648033531570fe2b431064d8194944a00db09cdc778f4f402b9eea4d9de93aa1082388e7a501826b909703f9fa72755e26b034df7222a773a04eaba79385cae8845d0d902bc0845d842f22c86e4a008b248224920e0244c2015b5c12a1544946448d0fd379981f3f51ccb2b51f1e2bae9580eab01d01d76220932fc2c839f5c0769da1a4d9a67e9c11331ac07907d34da33d2422182e03ad020705d4c350d4784d5c48414cd331298b53743cc1a5d086c81aaa2fc5e6400d81611fac55011a040e15a5821e8a0211e3818010081382035418d6af43864a1abe2bc52a017535432e8e32dca47e2442d132286b32c7c8faa49a19a38763586082a99232fa9859635948630d684a1e8400c5a8398e440009be3a6896e421196a7424a82590f65e221d06e1a818541e87a260b02e21e540608216b38a7509081d36c5488a1d1258982504b4c22615c636b0c073060080e8504f058e009541187ab10d44290a3641c9e6b0d51069050081a0b085300d32503055534fc660b4006c0001c (by decide +kernel)
  · exact packed 245 0x1f6ce1f05a099284f1b8a4090ec381a295686a2184063528a630d236520a59358be8e2989a1823e7632c668a2a42d1f1f86b2dc4cba2453529280e32bd0c869743814b5abe355926f2f4790602241111b2382d0801012410544fc73955c069a0e1a2fdda881f41d0b2c093581d8ae9d11f3ab2ce93f478662b4fd471121f448de4a8d15b51930150e17089200b209128922492018808a712814812cc982982d1c34a125e43d569a1b5552d172c74a9aa4a0385e342cec64b892daa70ec729cade00c0e730ed513e2389f45d645c93518329a64e4f966228a171459405b26dcc1412c600a0c604130e696b58c12ba246123ca0a02c4e7112948f371e46f160f31503687511e6841b13c302828c539a2a61a86a3c26ae2420a6699894c5a9a21e2012ebfab8a40b8ced264d7689074856c372f515062743116c500a6245199a20bd0731c8800137c74d12dc84232d4e808504889ec1e0d8c89652990298c8d44290a3634c9e770d557421d0b94553c6f89cd63bbaae43f41ab83c4d7392807f11c8484305273d26c4773d507a3bcef7504e054007aa49b89b6da18891cc0c3120d795216a21521ae939982c38b2eb60948aef37421562f4e12dc90aaa6502119eebc735be7c03d8b7714e515113a478289453b3eba41c265339d8f6816e116a97e458b1c675a9ecc6195e01990db659f86730c5c6a255192b1d03f3cdb429864f421978184c1b81a220b02a03808200b8743c10b380222b599360422940581fa386051a64314bf6101a030485ec42a9a04c280c06d1c00f9116067a269a4a4f29618c0051000a1 (by decide +kernel)
  · exact packed 246 0xec5009a24284aa3402524262b08c561b0bb200e23b170f61f82818088305c344e837c8c202dc731d0820122072203d03d5a0e01d1c008879b0e91b990a343cfc2789408479c0602b8205aa09b7689d0154ddcc2982d1c34a125e43d569a1b5552d172c74a9aa040381034370c0058b0d6bc9b05299ea2735e674065196d1a83f30cac7e254db170066761996a7991c657916cc6a9d65b8b18f5f94c1141da0cfb9c940991eba5114e538298b4e9f051735dc7b83d026faaabc2dc46bd26421243bce109558cbb742c22a4eb6520e25a999796b8c4211cd488620c9b0329289401b6139b8ef1e9e80573dd49b3bd27542104711cf4a0304d7212e07f3f4e4eabc4d6069bee4454ee7409d574f1dcb934d08778d45227bfef063d423f3d52c4d13408375247112d2425074985bda47b90d664d8108a501607e8e18146990c52fd840680d0817b06aa375b2a625cd30f210b54d4c43514d4c7101c783acd46085d2440b68e011c8872b3d3e459a628461665c9391732a384d545647327c033e1ca3b3b00edab792e7292e9c1d892018704e168d012160405e220c82a112343f4de6607cfd4732cad47c78aeba5603aac074075d88824cbf0b20e7d701da7686936699fa704fcc64d1e5856e1963345152168f8fc3596e265d1229a949407195e86434ba1c0a5ad5f1aac94217a34031172e0b2314019a6cab86b159804136c5488a1d1258982504b4c27d15d7c6b1ac304154c9197d4c2cb1aca43186b42507420186d4444f60f06c644b03cc8318646400986621f8c646920788d89542a0cbb22c309496c0039800ce (by decide +kernel)
  · exact packed 247 0x1a31029480581701c043b8547018ab08c1dc48d8b450066a62ae1fc568620c9b0329289401b6139b8ef1e9e80573dd49b3bd27542104711cf4a0304d7212e07f3f4e4eabc4d6069bee44dcee1609d6464328f4020a84e280b5260161d518d2161785e7426e8a31c16e32bc8b66354eb2dc58c7afca608a0ed067dce4a04c8f5d288a729c14c5a74f828b9aee3dc1e8137d555e0c2232b132741905c1028c843e08c64300de2c1b62a4450e892c4c12825a613e8aebe358d61820aa648cbea61658d65218c35a1283a100c36a2227b0c0368fa59af5d8a44f7fde0c7a847e7aa589a2681023a48952589c0149094b5260e36921e8f3204a099f91251912343f4de6607cfd4732cad47c78aeba5603aac0746edd805a4cee5c9783a1589030a0894109981041948da398aa0c21ece3f51a671054c350d4784d5c48414cd331298b53743cc1a5d086c81aaa2fc5e6400c0361378c54a464313dd2944168094ed446f2aca1360f6372886a598e13436aaa5a2e58e953549407284681058ca7a6c6e0c81ab4005964a0e450022c06068960aabc88052a105c35418d6af43864a1abe2bc52a017535432e8e32dca47e2442d132286b32c7cc2aa49a19a7edc3f4f29b18ced38380d341c345fbb4e43e8a2163f0ce618b8d44aa32560887e7e3687e5c1702238828bb3d9583b07080495b07c954182dafe9e4dc86ef384255632edd0b08a93ad94838a7a660bdae7c21407090ba734e16e7f8d92440b68e011c8872b3d3e459a628461665c9391732a384d545647327c033e1ca3b3b00edab792e7292e9c1d892558700016800f3 (by decide +kernel)
  · exact packed 248 0x5e90e829b12f798081514cbc4b9a46205a08365993087b38fd4699c41530d4351e135712105334cc4a62d4dd0f30697421b206aa8bf179900300d84de3152919318f701110ac23107121e2d1431625a0814f3238caf22d98d53acb71631ebf2982283b419f739281323d74a229ca7053169d3e0a2e6bb8f707a04df555781c88d5c4cb3890661482c3e0b25010612164628033531570fe2b431064d8194944a00db09cdc778f4f402b9eea4d9de93aa1082388e7a501826b909703f9fa72755e26b034df7226e771c04ebc3215a5800a8a43d1e64094133f224a3224687e9bccc0f9fa8e6595a8f8f15d74ac075580e8ddbb00b499dcb92807488120fe2c20ee61f0426e928c425aba92034729432d885a08e443959e9f22cd314230b32e49c8b9951c26aa2b23993e019f0e51d9d8076d5bc97395674e0bc492518c951a0b9072aad54d18e59968a236956383806a5b9d94d559740968145003a0d65c170f62182885089dc692a0c44c1c020141103016010191802f1700401064181cc8c118641c16868080e00826951ff7a8a4a16bde08f93c305da229630c363a1ed686a2184063528a630d236520a59358bebe298fa1825ad626cae4c184d1152683702de413294390e01e013503aa8a68085ba0e822c82ebaa105c4da32da3507e61958fc4a8a22e390ce5f859073eb80ed3b4349b34cfd3827e63268f2c2b70cb19a28a90b47c7e1acb7132e8914d4a4a038caf4321a5d0e052d6af8d5649e0bd04018729316739acc81775e89ea15486ba4e660b0e2cbad82522bbcdd4dd58bfb8418219f29e494b61c154006c00080 (by decide +kernel)
  · exact packed 249 0x1a046381009818150283b8e04298843348b8111ac14801ecd02e0ba7429aa22dc12702acab3b144352cc709a1b5552d172c74a9aa4a0385e342cec64b892daa70ec729cade00c0e730ed513e2389f45d645c93518329a64e4f966728a04745b10cf4a08806ad15d6598839375245812c0b2505855070300e010230419a2d3483288398a02c1dc4802c74ddae56049ac0ec574e88f9d596749fa3c3315a7ea38890fa246f04c686428d0f3f00a255691ebc228705826ec837c4e6b1ddd5721fa0d5c1e26b9c9403f88e4242182939e93623b9ea83d1de77ba82702a003d524dc4db6d0c448fe064c506800ac5957106cd2c8622c0499850338f8571481ca41554ca04233dd78e6b7cf807b16ee29ca2a22748f05128a767d748384ca673b1ed02dc22d52fc8b1638ceb53d98be2bc08322f8c0524b883ac55868808246311894a21bc7b806323218a5fb080d01a102f60d546eb654c4b9a61e4216a9a9886a29a98e2338f07e9a90f20acc8d4119c31260971b0a60b010d297979050aaf4f30fcd801a1c2e108000214020620804d2a3fef514942d7bc11f27860bb4452c6186c743dad0d443080c6a514c61a46ca414b26b17d7c531f4304b5ac4d95c98309a22a4d06e05bc826528721c03c026a075514d010b741d045905d75420b89b465b46a0fcc32b1f8951445c7219cbf0b20e7d701da7686936699fa704fcc64d1e5856e1963345152168f8fc3596e265d1229a949407195e86434ba1c0a5ad5f1aac93c17a08030e5262ce7359902eebd13d42a90d749ccc161c5975b04a45779ba9bab17f708304365d3cbb96c007c800d8 (by decide +kernel)
  · exact packed 250 0x390e800013803818b10c7348380b47cbc042dd0741164175d5082e26d196d1a83f30cac7e25451171c8672fc2c839f5c0769da1a4d9a67e9c1133198c792913445080db152228744962609412d309f4575f1ac6b0c105532465f530b2c6b290c61ad0941d08061b51113d8601b47d2cd7aec5227bfef013542a83d43c2a2106c0a0302d2811d7d16055374946212d5d4901a394a196c42d047221cacf4f916698a118599724e45cca8e13551591cc9f00cf8728ecec03b6ade4b9cab3a705e24928c64a8d05c839556aa68c72ccb4511b4ab1c1c0352dceca6aacba04b40a2801d06b2e0b87b0bc141b044391808109234215ddb0cbbe4182dafe9e4dc86ef384255632edd0b08a93ad94838a7a66775aeb3215677a1ca81040e678130d50635abd0e19286af8af14a805d4d50cba38cb7291f8910b44c8a1accb1f30aa90d0666c370dc7002c044106cb32610f671fa8d33882a61a86a3c26ae2420a6699894c5a9ba1e60d2e843640d5517e2f3200601b09bc62a5232631ee0222158460ee246c5a28033531570fe2b431064d8194944a00db09cdc778f4f402b9eea4d9de93aa1082388e7a501826b909703f9fa72755e26b034df7226e771c04ebc3215a5800a8a43d1e64094133f224a3224687e9bccc0f9fa8e6595a8f8f15d74ac075580e8ddbb00b499dcb92807488120d22c1fee6000322d918071888815084049a0de0579338a5671f0ae29039482aa99408467baf1cd6f9f00f62ddc53945444e91e0a2514ecfae9070994ce763da05b845aa5f9162c719d6a7b317c5781064671809717098691308018c10768b4007980010 (by decide +kernel)
  · exact packed 251 0x491a15d7d26c633b4e0e034d070d17eed440fa0e8596049ac0ec574e88f9d59674a363c2255aac34404123188c4a510de3dc0319190c52fd840680d0817b06aa375b2a625cd30f210b54d4c43514d4c7119c783f4d487904aa46b68ce2c83032b995c6e9e62a06d0ea23cd14362b6606bd36983ec23630d835084049a0dc63792b8a52ac2499adce61daa27c4713e8bac8b926a306534c9cc72cc5b14058db6b1f038111575a25c496d53876395796f144074a5404585d0c448fe064c506800adb557188cd37dac34025011d34ccf00cc86db2cfc339862e3512a8c9586a1fa48da119204a92847009344b4b1243f0218f4d3fef514942d7bc11f27860bb4452c6186c743dad0d443080c6a514c61a46ca414b26b17d1c531343047cec658cd145485a3e3f0d65b8997448a6a52501c657a190d2e870296b57c6ab25085e8200c0ecb8622aca1230fc3148ca8990b6007b340b8629d096a88a845a2e6e3a43ae32bc8b66354eb2dc58c7afca608a0ed067dce4a04c8f5d288a729c14c5a74f828b9aee3dc1e8137d555e16e235e932589217f708304365d3cb096d527c956ac2a0aa58080d028118c01a42850064d9411ac5739498b39cd6640bbaf44f50aa435d273321c714516c5b160192f1e2452e81612349326c1ce365b0d2c43110470040840f07018010a80808e8058572650e415521de3d3d00ae7ba93677a4ea84208e239e940609ae425c0fe7e9c9d5789ac0d37dc89b9dc7013af0c85696002a290f479902504cfc8928c611a1a06f22c1c69984985895a223743e55354790e1a2213c8f2d1b70b30aa68c73ecb4931b4004700098 (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
private theorem cases_252 (n : ℕ) (lo : 252 ≤ n) (hi : n ≤ 258) :
    ∃ a : ℕ → ℤ, Set.BijOn a (Set.Icc 0 (2*n)) (Set.Icc (-(n:ℤ)) n) ∧
      ∀ i : ℕ, 0 < i → i < 2*n → IsSquare (a i^2 - 4*a (i-1)*a (i+1)) := by
  interval_cases n
  · exact packed 252 0x1d8d03c8391e109b8f26796082848487992e7e0ac16580b4a0022c2ac65df20c16d7f4f162435e9c25b921554ca04233dd78e6b7cf807b16ee29ca2a22748f05128a767d748384ca673b1ed02dc22d52fc8b16214eb545980707d34452cc980d50499adce61daa27c4713e8bac8b926a306534c9cc72cc5b14058db6b1f038111575a25c496d53876395796f144074a5404585d0c448fe064c506800adb557188cd37dac34025011d34ccf00cc86db2cfc339862e3512a8c9586a1fa48da119204a92847009344b4b1243f0218f4d3fef514942d7bc11f27860bb4452c2b86c983d9ee4647c4ae63544b7d1feaf020328e170a42a26ec837c4e6b1ddd5721fa0d5c1e26b9c9403f88e4242182939e81a23aa2a8574c25b26caf7e16c310ec381a295686a2184063528a630d236520a59358be8e2983a1807e761b06e11809301aaaec66c5f616115275b290714f4cceeb5d6642acef439502081ccf0261aa0c6b57a1c3250d5f15e29500ba9aa19747196e523f1221689914359963e615524d0cd3f6e1fa794d8c6769c1c069a0e1a2fdda881f41d0b2c093581d8ae9d11f3ab2ce946c7844ab55868808246311894a21bc7b806323218a5fb080d01a102f60d546eb654c4b9a61e4216a9a9886a29a98e2338f07e9a90f209548d6d19c590616773282dd3c0ae721b13c422225036d624221c8b151501d4b4dcc522da051400e8359705c3d8860a21422771a4e0311e070090c04c9b0588d91c34a125e43d569a1b4592d26cc72bcb0891bc951a262a31102a15a39615c9943905548778f4f402b6aea53dde0423c70300c010180406c200001c00055 (by decide +kernel)
  · exact packed 253 0x334c03e8349236946481864a3fd5e040651c2e148544dd906f89cd63bbaae43f41ab83c4d7392807f11c8484305273d26c4773d507a3bcef7502a053287ab0a902b1c888b94c51c4a855125195e344d8de2c9613463a1e5a424dac82ac7f2f282dd3c0ae661b154420ca381fdaaa22748f05128a767d748384ca673b1ed02dc22d52fc8b16214eb545981807c03452d68747842b03c958582366062936b8249706c2cc980d50499adce61daa27c4713e8bac8b926a306534c9cc72cc5b14058db6b1f016111ac5a01a702fdda881f41d0b2c093581d8ae9d11f3ab2ce946c7844ab55868808246311894a21bc7b806323218a5fb080d01a102f60d546eb654c4b9a61e4216a9a9886a29a98e2308f0199a8151b80c01090043f0218f4d3fef514942d7bc11f27860bb4452c6186c743dad0d443080c6a514c61a46ca414b26b17d1c5304c302acec74905301aaaec66c5f616115275b290714f4cceeb5d6642acef439502081ccf0261aa0c6b57a1c3250d5f15e29500ba9aa19747196e523f1221689914359963e615524d0cd3f6e042792d0c62e848bf289501d4b4dcc522da051060e81f9705c0890a0a190f6561005b0607273378ce3c840e6bb8f707a04df555785b88d7a4c962485fdc20c10d974f2c25b281f2582b003020c02d59cfc84895d07e96a2a581a66891981468a0553adf45b2943f0e150312741cc1a3c6625ae2fc3e962849a12e24b6a9c3b1cabcb78a203a52a022c2e862247f032628340056daab8c4669bed61a012808e9a6678066436d967e19c67171d6951107e5b9580d05ae8611d5a4a23cce71b2d8695418848380002800010 (by decide +kernel)
  · exact packed 254 0x1b17d8584549d6ca41c53d333bad75990ab3bd08f40aa07340c1cfc3d5053f318f32cc2476a84c42a8704c4d0c06b052007b340b8629d096a88a8459166e2103a6d8a91143a78b1390a0ba2103036310f05c5001e23d35712105334cc4a62d4dd0f30697421b206aa8bf179900300d84de3152919318f701110ac2308912236d16595a8f8f15d74ac075580e80ebb1104997e1641cfae03b4ed0d26cd33f4e09f98c9a3cb0adc32c668a2a42d1f1f86b2dc4cba2453529280e32bd0c869743814b5abe355924e2f464060f620735765b26caf7e16c3102c389a29421790d83708c04710d5c4630e438459fcda398aa0c21ece3f51a5c10551352205746df451884a227a589a2681023a48952588c014909435241196d1a83f30cac7e254db1700667699968099068679be3a31012dab590066a62ae1fc568620c8b03252892882ebca80ec03b6ade4b9caaba707024b58b40b0882dbe18e6d9a628461665c9391732a384d545647327d333e06a3b5996e9a2080e4c2a28a4283e45b31aa7596e2c63d7e53045076833ee72502647ae9445394e0a62d3a7c145cd771ee0f409beaaaf0b711af4992c490bfb841821b2e9e584b6503e4b0560560413c5a3102c5011380c0771c0e73102469264d82dc6c201a4e034020100f4f0c8375092f21eab4d0da2c969366395e58448de4a8d13151888150ad1cb0ae4ca1c82aa43bc7a7a015cf7526cef49d508411c473d280c135c84b81fcfd393aaf13581a6fb91373b948274719004150ff2e0fa190f15e88a58570d9307b3dc8c45895cc6aa58b05a1a8861018d4a298c348d9482964d62fa38a63e860439d8007e80061 (by decide +kernel)
  · exact packed 255 0xceb50b305870c94357c578a5402ea6a865d1c65b948fc4898a26088d6abad12e24b6a9c3b1cabcb78b003900a0501804e081564204836739b0ee34950623c0e02a8a07abe9493496c31575f8a8a6c1a30a4ea84208e239e940609ae425c0fe7e9c9d5789ac0d37dc89b9dd1613bfec837dded43fcc80801ab01e91a478704d0c910b14fdfc521053c300584416df0c736cd314230b32e49c8b9951c26aa2b23993e999f0351daccb74d1040726151452141f22d98d53acb71631ebf2982283b419f739281323d74a229c7f050ca9d159aa3a8e015029943d4bd482e8e574439362a431fae6bb8f707a04df555785b88d7a4c962485fdc20c10d974f2c25b549f281ab11f2a90057621b8aa9713452842f21b06e138090b1a8f4a15f1ac6b0c105532465f530b2c6b290c619d0943d0809e9510066a62ae1fc568620c9d0325e896c1ea408e9275d9a04f020d888990b70ba40b9120100b1c15b732c075580e80ebb1104997e1641cfae03b5010d1aed36699e628101865a229609c36b71ed443f01cf0444bc5a024096334ebd2705ac9ba85b549b08f174245f944a80ea5a6e62916d028830740fcb82e044710502e7b1c07612818a61a86a3c26ae2420a6699894c5a9ba1e60d2e843640d5517e2f3200601b09bc62a5232631ee0222158461122446da2cb2b5071e328e90bc7c87aad34368b25a4d98e57961123792a344c546140556b47250dd11d244a92c4600a484a1a9208cb68d41f986563f12a118b901339b8332ed345d9e404109e6464604abbb394d799f063140d02c2006a0c11e0e59ce6b3205dd7a27a85521ae939982c38b62b63348ad53ec0026000af (by decide +kernel)
  · exact packed 256 0x89708cb68d41f986563f12a118b901339b83355534949e40652ad07e34030b440112741ba4a4a096b5a48286ea628e2542a8928caf1a26c6f164b09a31d0f2d05e6d65156838f99674a363c2255aac34404123188c4a510de3dc0319190c52fd840680d0817b06aa375b2a625cd30f210b54d4c43514d4c7118478284d45d0dc001b1b0904fcc0441044d7f11eb11e83206870c846b50b037c20ffbfd1677a6ec837c4e6b1ddd5721fa0d5c1e26b9c9403f88e4242182939e81a23aa2a8574c25b26d497e1ea312a8d2f03e950283b8e057988be3494032100a0501801e081204222e6c3910e0fa28751e8ac05194703fb55444e91e0a2514ecfae9070994ce763da05b845aa5f9162c719d674b3117579501d4b4dc3a22d5b5116e17481722402016382b6e6580eab01d01d76220932fc2c839f5c076a021a35da6cd33cc502030cb4452c6186c743dad0d443080c6a514c61a46ca414b26b17d7c530f43042dacb4a85301aaaec66c5f616115275b290714f4cceeb5d6642acef439502081ccf0261aa0c6b57a1c3250d5f15e29500ba9aa19747196e523f12262898f8358e0b41f4883b82d1c1ca98f82f0a8849a12e24b6a9c3b1ca90b7834039f65e639b6698a118599724e45cca8e13551591cc9f4ccf81a8ed665b9a882089301b8a8000093212000a2c9ba9ad548588f7bde4bb98d18799e6ce0104a0b91840108660223c3e8033531570fe2b431064e8192f44b60f520474d7aec4c278e8f02594803038b8111c4145d9ecac1d908400c6d82045a40024802e23edc40caea9155615632ef9060b6bfa78b121af4e12dc90aaa6502119eebc735be8603c0077000fd (by decide +kernel)
  · exact packed 257 0x3690134c9cc72cc5b14058db6b1f07c110c55a1f86b2dc4cba2453529280e32bd0c869743814b5abe355926f2f429061d2414c06aabb19b17da2c450c16cb0280e0102b0c0450d0c62312944378f700c6464314bf6101a034205ec1aa8dd6ca989734c3c842d535310d453531c4611e033350b237050028c091dc701dcc41f1a42f0400b092cc8559de847a04d83986a0e538ca93a11947485e3e43d569a1b4592d26cc72bcb0891bc951a262a30a02ab5a39286e9ba9244896b4128d07423100230309c1302448180fc49cd85f06537641be27358eeeab90fd06ae0f135ce4a01fc4721210c149cf49b11d5154314ef4cca8aea6d7068a8a7e64d1e002a58375012515e932589217f708304365d3cb096d527ca06ac14caa1c15c15010c6094205aac36176401c4762e1ec3f050fc11044b8465b46a0fcc32b1f89508c5c8099cdc199769a1e4f23a084100e220604a0a037ac147588301b3152ccd32cd702202cf701a683868bf76a207d0742cb024d60762b674058ea24399203816e0856d723a05d2d511508b22cdc420745d1525e87328720aa90751e8ac05194703fb55444e91e0a2514ecfae9070994ce763da05b845aa5f9162c429d6a8b300e0fa688a599308fa081c5b98e5e254165c1a5477f1ec49134c88f2b4c11e29071604cc5a35db37d204233dd78e6b7d0c07b9aee579fabfa701a30a2adc260f6799191812aeece7bde6b018d5579194a545cb82c8c50066a62ae1fc568620c9d0325e896c1ea408e9af5d8a44f785e03d2857c6b1ac304154c9197d4c2cb1aca43186b42514c202d2d46c5fe8e13551591cc9f00cf8728ecec03886de651ca068d800578008d (by decide +kernel)
  · exact packed 258 0x5147b350139cd0bd264b1242fee106086cba79612daa4f940d588f954682ba98dc1a0d81e1c03402176085814af7bc97731a30f33cd9c02094bb2317621370f287a68fb1981c737bde80c205b9752d8695418898380b0281586007c886f104d50635abd0e19286af8af14a805d4d50cba38cb7291f8913144c111ad575a25c496d53876395216f068073ecbcc736cd314230b32e49c8b9951c26aa2b23993e999f0351daccb74d1040726151452141f22d98d53acb71631ebf2982283b419f739d0137ad74863f5cd771ee0f409bed9af0b411b02fa521ae939982c38b62b655c8a983ed6963216351e942be358d61820aa648cbea61658d65218c35a12896101846a01ab04d91a23871d254a38d23ba0036848a71bac07b2047435bd58e5d99a18701a683868bf76a207d0742cb024d60762ba7447ceacb3a51b1e112ad561a2020913046008885010840080d060252a022c2e862247f0326283400562cab9cb66a9c31431fcdf3c0c10734ccf00cc86db2cfc339862e3512a8c9586a1fa48da119204a9284700a504b5ad2414375314712a1544946578d136378b2584d18e879682f368c8ab0d47c30824ec058c3026f1ee018c8c86297ec203406840bd83551bad95312e69879085aa6a621a8a6a6389123c2b26a4950ad43bc831b08ab92809e2b8082428a9a7e4205aac36176401c4762e1ec3f0503011340b8629d096a88a8459166e2103a2e8a965438e0393b5cca3ac43c0d8fa965dd5e5f06537641be27358eeeab90fd06ae0f135ce4a01fc4721210c149cf40d11d51542ba61201364a3f0a826138104c0b8ce3e0502a02aa41d47a2b014651c0fed55113a428280053800ff (by decide +kernel)

/-- Checked without either of the large-radius hypotheses. -/
theorem finite_cases (n : ℕ) (hn : n ≤ 258) :
    ∃ a : ℕ → ℤ, Set.BijOn a (Set.Icc 0 (2*n)) (Set.Icc (-(n:ℤ)) n) ∧
      ∀ i : ℕ, 0 < i → i < 2*n → IsSquare (a i^2 - 4*a (i-1)*a (i+1)) := by
  by_cases h132 : n < 132
  · by_cases h60 : n < 60
    · by_cases h24 : n < 24
      · by_cases h12 : n < 12
        · exact cases_0 n (by omega) (by omega)
        · exact cases_12 n (by omega) (by omega)
      · by_cases h36 : n < 36
        · exact cases_24 n (by omega) (by omega)
        · by_cases h48 : n < 48
          · exact cases_36 n (by omega) (by omega)
          · exact cases_48 n (by omega) (by omega)
    · by_cases h96 : n < 96
      · by_cases h72 : n < 72
        · exact cases_60 n (by omega) (by omega)
        · by_cases h84 : n < 84
          · exact cases_72 n (by omega) (by omega)
          · exact cases_84 n (by omega) (by omega)
      · by_cases h108 : n < 108
        · exact cases_96 n (by omega) (by omega)
        · by_cases h120 : n < 120
          · exact cases_108 n (by omega) (by omega)
          · exact cases_120 n (by omega) (by omega)
  · by_cases h192 : n < 192
    · by_cases h156 : n < 156
      · by_cases h144 : n < 144
        · exact cases_132 n (by omega) (by omega)
        · exact cases_144 n (by omega) (by omega)
      · by_cases h168 : n < 168
        · exact cases_156 n (by omega) (by omega)
        · by_cases h180 : n < 180
          · exact cases_168 n (by omega) (by omega)
          · exact cases_180 n (by omega) (by omega)
    · by_cases h228 : n < 228
      · by_cases h204 : n < 204
        · exact cases_192 n (by omega) (by omega)
        · by_cases h216 : n < 216
          · exact cases_204 n (by omega) (by omega)
          · exact cases_216 n (by omega) (by omega)
      · by_cases h240 : n < 240
        · exact cases_228 n (by omega) (by omega)
        · by_cases h252 : n < 252
          · exact cases_240 n (by omega) (by omega)
          · exact cases_252 n (by omega) (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_mo_514678.main := by
  intro h1 h2 n
  by_cases hn : n ≤ 258
  · exact finite_cases n hn
  · exact consecutive h1 h2 ((n+1)/2) n (by omega) (by omega)

end OMA.R_mo_514678_R3
