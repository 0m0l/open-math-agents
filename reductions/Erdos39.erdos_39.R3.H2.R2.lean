import OMAReductions.R_Erdos39_erdos_39_R3

/-!
# Quadratic tables with sparse exceptions for dense infinite Sidon sets

H1 is the open construction. At each finite horizon use a box with 2^(2i+1)
choices at digit i, cyclic output registers, and biadditive forms. Cover every
vanishing polar parallelogram by an edge of a graph whose closed degree costs
o(n²) bits on each prefix. The graph can depend on the entire horizon. Output
capacity also allows o(n²) extra bits. The loss function alone must be uniform.

H2 is simultaneous thinning on a nested chain. The argument is to extend an
independent set maximally at each level. No penalty for the number of levels
is necessary.

Encode both the input and the diagonal of the forms using two guard bits per
level. Two equal pair sums give a vanishing polar parallelogram, so thinning
gives uniqueness. Pass to a common Boolean profile and interpolate adjacent
prefix bounds. The interpolation does not require monotone losses.

The two mixed radix lemmas are from Event142. The diagonal argument and local
definitions adapt @tharunekam's DenseSidon proof and finite window reduction.
-/

-- Credit: @NotAnonymous33
namespace OMA.R_Erdos39_erdos_39_R3_H2_R2

open Finset
open scoped Classical

def H1 : Prop :=
  ∃ g : ℕ → ℕ, (∀ l : ℕ, ∃ m, ∀ n ≥ m, l * g n ≤ n^2) ∧
    ∀ M : ℕ, ∃ (q : ℕ → ℕ) (U : ℕ → Finset (ℕ → ℤ))
      (B : (i : ℕ) → (ℕ → ℤ) →+ (ℕ → ℤ) →+ ZMod (q i))
      (R : (ℕ → ℤ) → (ℕ → ℤ) → Prop),
      Monotone U ∧ (∀ i, 0 < q i) ∧ (∀ x, R x x) ∧ (∀ x y, R x y → R y x) ∧
      (∀ n ≤ M, (∏ i ∈ range n, q i) ≤ 2^(n^2+g n) ∧ 2^(n^2) ≤ (U n).card ∧
        (∀ x ∈ U n, ((U n).filter (fun y => R y x)).card ≤ 2^(g n)) ∧
        (∀ x ∈ U n, ∀ i, 0 ≤ x i ∧ (x i).toNat < 2^(2*i+1) ∧
          (n ≤ i → x i = 0 ∧ B i x x = 0))) ∧
      ∀ a ∈ U M, ∀ b ∈ U M, ∀ c ∈ U M, ∀ d ∈ U M,
        a+c = b+d → (∀ i < M, B i (a-b) (a-d) + B i (a-d) (a-b) = 0) →
        R a b ∨ R a d ∨ R c b ∨ R c d

def H2 : Prop :=
  ∀ (V : Type) (U : ℕ → Finset V) (R : V → V → Prop) (d : ℕ → ℕ) (M : ℕ),
    Monotone U → (∀ x, R x x) → (∀ x y, R x y → R y x) →
    (∀ n ≤ M, ∀ y ∈ U n, ((U n).filter (fun x => R x y)).card ≤ d n) →
    ∃ S : Finset V, S ⊆ U M ∧ (∀ x ∈ S, ∀ y ∈ S, R x y → x = y) ∧
      ∀ n ≤ M, (U n).card ≤ (S ∩ U n).card * d n

/-- The additive second difference of the diagonal. No symmetry
or invertibility of two is required. -/
theorem polarization {V W : Type} [AddCommGroup V] [AddCommGroup W]
    (B : V →+ V →+ W) {a b c d : V} (add : a+c = b+d)
    (diag : B a a + B c c = B b b + B d d) :
    B (a-b) (a-d) + B (a-d) (a-b) = 0 := by
  have hc : c = b+d-a := by rw [← add]; abel
  calc
    _ = B a a + B c c - (B b b + B d d) := by
      rw [hc]
      simp only [map_add,map_sub,AddMonoidHom.add_apply,AddMonoidHom.sub_apply]
      abel
    _ = 0 := sub_eq_zero.mpr diag

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.lean#L359-L369 (via LTS Wiki)
theorem mixed_radix_prefix (b v : ℕ→ℕ) (d : ℕ) (h : ∀ i<d, v i<b i) :
    (∑ i ∈ range d, (∏ j ∈ range i, b j)*v i) < ∏ j ∈ range d,b j := by
  induction d with
  | zero => simp
  | succ d ih =>
    have p := ih (fun i hi => h i (by omega))
    have hl := h d (by omega)
    rw [sum_range_succ,prod_range_succ]
    have t := Nat.mul_le_mul_left (∏ j ∈ range d,b j) (show v d+1≤b d by omega)
    rw [Nat.mul_succ] at t
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.lean#L371-L394 (via LTS Wiki)
theorem mixed_radix_injective (b u v : ℕ→ℕ) (d : ℕ)
    (hu : ∀ i<d, u i<b i) (hv : ∀ i<d, v i<b i)
    (eq : (∑ i ∈ range d, (∏ j ∈ range i,b j)*u i) =
          ∑ i ∈ range d, (∏ j ∈ range i,b j)*v i) :
    ∀ i<d, u i=v i := by
  induction d with
  | zero => omega
  | succ d ih =>
    let W := ∏ j ∈ range d,b j
    let a := ∑ i ∈ range d, (∏ j ∈ range i,b j)*u i
    let z := ∑ i ∈ range d, (∏ j ∈ range i,b j)*v i
    have pu : a<W := mixed_radix_prefix b u d (fun i hi => hu i (by omega))
    have pv : z<W := mixed_radix_prefix b v d (fun i hi => hv i (by omega))
    rw [sum_range_succ,sum_range_succ] at eq
    change a+W*u d=z+W*v d at eq
    have az : a=z := by
      simpa [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt pu,Nat.mod_eq_of_lt pv] using congrArg (·%W) eq
    have uv : u d=v d := by
      rw [az] at eq
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0<W) (Nat.add_left_cancel eq)
    intro i hi
    obtain h|h : i<d ∨ i=d := by omega
    · exact ih (fun k hk => hu k (by omega)) (fun k hk => hv k (by omega)) az i h
    · simpa [h] using uv

/-- Interleave input and output digits, padding each of them with a guard
bit. Equal pair sums identify both streams of digit sums separately. -/
theorem interleave_digits (q : ℕ → ℕ) (M : ℕ) {V : Type} (U : ℕ → Finset V)
    (x y : V → ℕ → ℕ)
    (bound : ∀ n ≤ M, ∀ a ∈ U n, ∀ i, x a i < 2^(2*i+1) ∧ y a i < q i ∧
      (n ≤ i → x a i = 0 ∧ y a i = 0)) :
    ∃ F : V → ℕ,
      (∀ n ≤ M, ∀ a ∈ U n, F a ∈ Set.Icc 1 (2^(n^2+2*n)*(∏ j ∈ range n, q j))) ∧
      ∀ a ∈ U M, ∀ b ∈ U M, ∀ c ∈ U M, ∀ d ∈ U M, F a + F c = F b + F d →
        ∀ i, x a i + x c i = x b i + x d i ∧ y a i + y c i = y b i + y d i := by
  let L (i : ℕ) : ℕ := 2^(2*i+1)
  let r (i : ℕ) := 4*L i*q i
  let t (a : V) (i : ℕ) := x a i + 2*L i*y a i
  let w (i : ℕ) := ∏ j ∈ range i, r j
  let f (n : ℕ) (a : V) := ∑ i ∈ range n, w i*t a i
  have limit (n : ℕ) (hn : n ≤ M) (a : V) (ha : a ∈ U n) (i : ℕ) :
      2*t a i < r i := by
    obtain ⟨(hx : x a i < L i),hy,_⟩ := bound n hn a ha i
    have u := Nat.mul_le_mul_left (L i) (show y a i + 1 ≤ q i from hy)
    dsimp only [t,r]
    nlinarith only [u,hx]
  have capacity (n : ℕ) : w n = 2^(n^2+2*n) * ∏ j ∈ range n, q j := by
    induction n with
    | zero => simp [w]
    | succ n ih =>
      rw [show w (n+1) = w n * r n from prod_range_succ _ _,ih,prod_range_succ]
      rw [show (n+1)^2+2*(n+1) = n^2+2*n+(2*n+1)+2 by ring, pow_add, pow_add]
      dsimp only [r,L]
      ring
  refine ⟨fun a => f M a + 1,?_,?_⟩
  · intro n hn a ha
    have tail : f n a = f M a := by
      apply sum_subset (range_mono hn)
      intro i _ hi
      obtain ⟨ex,ey⟩ := (bound n hn a ha i).2.2 (by simpa using hi)
      simp [t,ex,ey]
    have p : f n a < w n := mixed_radix_prefix r (t a) n
      (fun i _ => by have := limit n hn a ha i; omega)
    exact ⟨Nat.succ_pos _, by change f M a + 1 ≤ _; rw [← capacity,← tail]; exact p⟩
  intro a ha b hb c hc d hd h
  change f M a + 1 + (f M c + 1) = f M b + 1 + (f M d + 1) at h
  have hsum : f M a + f M c = f M b + f M d := by omega
  have p (u : V) (hu : u ∈ U M) (v : V) (hv : v ∈ U M) (i : ℕ) (_ : i < M) :
      t u i + t v i < r i := by
    have := limit M le_rfl u hu i
    have := limit M le_rfl v hv i
    omega
  have eq := mixed_radix_injective r (fun i => t a i+t c i) (fun i => t b i+t d i)
    M (p a ha c hc) (p b hb d hd) (by simpa only [mul_add,sum_add_distrib] using hsum)
  intro i
  by_cases hi : i < M
  · have low (u : V) (hu : u ∈ U M) : x u i < L i := (bound M le_rfl u hu i).1
    have lhs : x a i+x c i < 2*L i := by have := low a ha; have := low c hc; omega
    have rhs : x b i+x d i < 2*L i := by have := low b hb; have := low d hd; omega
    have e : (x a i+x c i) + 2*L i*(y a i+y c i) =
        (x b i+x d i) + 2*L i*(y b i+y d i) := by
      simpa only [t,mul_add,add_assoc,add_comm,add_left_comm] using eq i hi
    have h1 : x a i+x c i = x b i+x d i := by
      simpa [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lhs,Nat.mod_eq_of_lt rhs]
        using congrArg (· % (2*L i)) e
    rw [h1] at e
    exact ⟨h1,Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2*L i) (Nat.add_left_cancel e)⟩
  · have z (u : V) (hu : u ∈ U M) := (bound M le_rfl u hu i).2.2 (le_of_not_gt hi)
    simp [(z a ha).1,(z b hb).1,(z c hc).1,(z d hd).1,
      (z a ha).2,(z b hb).2,(z c hc).2,(z d hd).2]

theorem finite_windows (tables : H1) (thin : H2) :
    ∃ g : ℕ → ℕ, (∀ l : ℕ, ∃ m, ∀ n ≥ m, l * g n ≤ n^2) ∧
    ∀ M : ℕ, ∃ A : Set ℕ, IsSidon A ∧ ∀ n ≤ M,
      2^(n^2) ≤ (Set.Icc 1 (2^(2*n^2+2*n+g n)) ∩ A).ncard * 2^(g n) := by
  obtain ⟨g,small,sol⟩ := tables
  refine ⟨g,small,?_⟩
  intro M
  obtain ⟨q,U,B,R,inc,pos,refl,sym,h,cross⟩ := sol M
  obtain ⟨S,sub,ind,dense⟩ := thin _ U R (fun n => 2^(g n)) M inc refl sym
    (fun n hn => (h n hn).2.2.1)
  have (i : ℕ) : NeZero (q i) := ⟨(pos i).ne'⟩
  obtain ⟨F,size,decode⟩ := interleave_digits q M U (fun a i => (a i).toNat)
    (fun a i => (B i a a).val) (by
      intro n hn a ha i
      obtain ⟨_,limit,z⟩ := (h n hn).2.2.2 a ha i
      refine ⟨limit,ZMod.val_lt _,fun hi => ?_⟩
      simp [(z hi).1,(z hi).2])
  have nn (x : ℕ → ℤ) (hx : x ∈ S) (i : ℕ) : 0 ≤ x i :=
    ((h M le_rfl).2.2.2 x (sub hx) i).1
  have recover (a) (ha : a ∈ S) (b) (hb : b ∈ S) (c) (hc : c ∈ S)
      (d) (hd : d ∈ S) (eq : F a + F c = F b + F d) :
      a+c = b+d ∧ (∀ i < M, B i (a-b) (a-d) + B i (a-d) (a-b) = 0) := by
    have dig := decode _ (sub ha) _ (sub hb) _ (sub hc) _ (sub hd) eq
    have add : a+c = b+d := by
      funext i
      change a i+c i = b i+d i
      have hx := (dig i).1
      have := nn _ ha i
      have := nn _ hb i
      have := nn _ hc i
      have := nn _ hd i
      omega
    refine ⟨add,fun i _ => polarization (B i) add ?_⟩
    simpa only [Nat.cast_add,ZMod.natCast_zmod_val] using
      congrArg (fun k : ℕ => (k : ZMod (q i))) (dig i).2
  refine ⟨↑(S.image F),?_,?_⟩
  · intro a ha b hb c hc d hd eq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hd
    obtain ⟨add,vanish⟩ := recover _ hx _ hy _ hz _ hw eq
    rcases cross _ (sub hx) _ (sub hy) _ (sub hz) _ (sub hw) add vanish with e|e|e|e
    · rw [ind _ hx _ hy e] at eq ⊢
      omega
    · rw [ind _ hx _ hw e] at eq ⊢
      omega
    · rw [ind _ hz _ hy e] at eq ⊢
      omega
    · rw [ind _ hz _ hw e] at eq ⊢
      omega
  intro n hn
  have inj : Set.InjOn F ↑(S ∩ U n) := by
    intro a ha b hb eq
    have hu := (mem_inter.mp ha).1
    have hv := (mem_inter.mp hb).1
    have e := (recover _ hu _ hv _ hu _ hv (by rw [eq])).1
    funext i
    have ei : a i + a i = b i + b i := congrFun e i
    omega
  let C := (S ∩ U n).image F
  have map : (C : Set ℕ) ⊆ Set.Icc 1 (2^(2*n^2+2*n+g n)) ∩ (S.image F : Set ℕ) := by
    intro k hk
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hk
    obtain ⟨hs,hu⟩ := mem_inter.mp ha
    have sz := size n hn a hu
    refine ⟨⟨sz.1,sz.2.trans ?_⟩,mem_image_of_mem F hs⟩
    refine (Nat.mul_le_mul_left _ (h n hn).1).trans ?_
    rw [← pow_add,show n^2+2*n+(n^2+g n) = 2*n^2+2*n+g n by ring]
  have hcard := Set.ncard_le_ncard map ((Set.finite_Icc _ _).inter_of_left _)
  rw [Set.ncard_coe_finset,show C.card = (S ∩ U n).card from card_image_of_injOn inj] at hcard
  exact ((h n hn).2.1.trans (dense n hn)).trans (Nat.mul_le_mul_right _ hcard)

/-- A subquadratic loss in the exponent of both the volume and the
input count is harmless, even when the loss oscillates. -/
theorem interpolate (g C : ℕ → ℕ) (mono : Monotone C)
    (small : ∀ l : ℕ, ∃ m, ∀ n ≥ m, l * g n ≤ n^2)
    (many : ∀ n : ℕ, 2^(n^2) ≤ C (2^(2*n^2+2*n+g n)) * 2^(g n))
    (k : ℕ) (hk : 2 < k) :
    ∃ T, ∀ N ≥ T, N^(k-2) ≤ (C N)^(2*k) := by
  obtain ⟨m,hm⟩ := small (8*k)
  let J := m + 20*k
  let L (n : ℕ) := 2*n^2+2*n+g n
  refine ⟨2^(L J),?_⟩
  intro N hn
  have ex : ∃ j, J ≤ j ∧ N < 2^(L j) := by
    have hi : N ≤ L (N+J) := by dsimp [L]; omega
    exact ⟨N+J, by omega, hi.trans_lt (Nat.lt_two_pow_self)⟩
  have edge := Nat.find_spec ex
  have gt : J < Nat.find ex := by
    rcases edge.1.eq_or_lt with eq | lt
    · rw [← eq] at edge
      omega
    exact lt
  let n := Nat.find ex - 1
  have hnJ : J ≤ n := by omega
  have hbot : 2^(L n) ≤ N := le_of_not_gt fun h =>
    Nat.find_min ex (show n < Nat.find ex by omega) ⟨hnJ,h⟩
  have htop : N < 2^(L (n+1)) := by rw [show n+1 = Nat.find ex by omega]; exact edge.2
  have hcnt : 2^(n^2) ≤ C N * 2^(g n) := (many n).trans (Nat.mul_le_mul_right _ (mono hbot))
  have big : 20*k ≤ n := by unfold J at hnJ; omega
  have bot := hm n (by unfold J at hnJ; omega)
  have top := hm (n+1) (by unfold J at hnJ; omega)
  have cost : L (n+1)*(k-2) + g n*(2*k) ≤ n^2*(2*k) := by
    unfold L
    have eq : k = k-2+2 := by omega
    have t := congrArg (fun z => (2*(n+1)^2+2*(n+1)+g (n+1))*z) eq
    nlinarith only [t,top,bot,big,Nat.mul_le_mul_right n big,show 0 ≤ g (n+1) by omega]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2^(g n) : ℕ)^(2*k))
  calc
    _ ≤ (2^(L (n+1)))^(k-2)*(2^(g n))^(2*k) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left htop.le _)
    _ ≤ (2^(n^2))^(2*k) := by
      rw [← pow_mul,← pow_mul,← pow_add,← pow_mul]
      exact Nat.pow_le_pow_right (by decide) cost
    _ ≤ _ := by simpa only [mul_pow] using Nat.pow_le_pow_left hcnt (2*k)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos39.erdos_39.R3.H2.R1.H1.lean#L40-L57 (via LTS Wiki)
theorem cofinal_prefix_limit (f : Nat → Nat → Bool) :
    ∃ a : Nat → Bool, ∀ width cutoff, ∃ m, cutoff ≤ m ∧
      ∀ j, j < width → f m j = a j := by
  classical
  let Cofinal (P : ℕ → Prop) := ∀ n : ℕ, ∃ m, n ≤ m ∧ P m
  let chosenBit (P : ℕ → Prop) (v : ℕ → Bool) :=
    if Cofinal (fun m => P m ∧ v m = true) then true else false
  have cofinal_chosen (P : ℕ → Prop) (v : ℕ → Bool) (hp : Cofinal P) :
      Cofinal (fun m => P m ∧ v m = chosenBit P v) := by
    by_cases h : Cofinal (fun m => P m ∧ v m = true)
    · simpa only [chosenBit,if_pos h] using h
    obtain ⟨k,hk⟩ := Classical.not_forall.mp h
    intro n
    obtain ⟨m,hm,hP⟩ := hp (max n k)
    refine ⟨m,(le_max_left _ _).trans hm,hP,?_⟩
    cases e : v m with
    | false => simp [chosenBit,h]
    | true => exact (hk ⟨m,(le_max_right _ _).trans hm,hP,e⟩).elim
  let bucket (f : ℕ → ℕ → Bool) : ℕ → ℕ → Prop :=
    Nat.rec (fun _ => True) (fun k P m => P m ∧ f m k = chosenBit P (fun i => f i k))
  have bucket_cofinal (f : ℕ → ℕ → Bool) (n : ℕ) : Cofinal (bucket f n) := by
    induction n with
    | zero => exact fun n => ⟨n, le_rfl, trivial⟩
    | succ k ih => exact cofinal_chosen (bucket f k) (fun i => f i k) ih
  let a := fun j => chosenBit (bucket f j) (fun i => f i j)
  refine ⟨a, ?_⟩
  have agreement : ∀ w m, bucket f w m → ∀ j, j < w → f m j = a j := by
    intro w
    induction w with
    | zero => intro m _ j hj; exact False.elim (Nat.not_lt_zero _ hj)
    | succ k ih =>
      intro m hm j hj
      change bucket f k m ∧ f m k = a k at hm
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
      | inl h => exact ih m hm.1 j h
      | inr h => cases h; exact hm.2
  intro w n
  obtain ⟨m, hm, hi⟩ := bucket_cofinal f w n
  exact ⟨m, hm, agreement w m hi⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/Erdos39.erdos_39.R3.H2.R1.lean#L25-L70 (via LTS Wiki)
-- Adapt the cofinal agreement argument to prefix bounds at sparse scales.
theorem extract (tables : H1) (thin : H2) :
    ∃ A : Set ℕ, A.Infinite ∧ IsSidon A ∧ ∀ k : ℕ, 2 < k → ∃ C N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      N ^ (k - 2) ≤ C ^ (2 * k) * ((Set.Icc 1 N) ∩ A).ncard ^ (2 * k) := by
  classical
  obtain ⟨g,small,finite⟩ := finite_windows tables thin
  let sets := fun m => Classical.choose (finite m)
  let f := fun (m t : ℕ) => decide (t ∈ sets m)
  obtain ⟨pattern, agree⟩ := cofinal_prefix_limit f
  let A : Set ℕ := {t | pattern t = true}
  have same (m t : ℕ) (h : f m t = pattern t) : t ∈ sets m ↔ t ∈ A := by
    change t ∈ sets m ↔ pattern t = true
    rw [← h]
    change t ∈ sets m ↔ decide (t ∈ sets m) = true
    simp
  have hs : IsSidon A := by
    intro a ha b hb c hc d hd eq
    let W := a+b+c+d+1
    obtain ⟨m, _, hm⟩ := agree W 0
    exact (Classical.choose_spec (finite m)).1 _ ((same m a (hm a (by dsimp [W]; omega))).2 ha)
      _ ((same m b (hm b (by dsimp [W]; omega))).2 hb)
      _ ((same m c (hm c (by dsimp [W]; omega))).2 hc)
      _ ((same m d (hm d (by dsimp [W]; omega))).2 hd) eq
  let C (N : ℕ) := ((Set.Icc 1 N) ∩ A).ncard
  have mono : Monotone C := by
    intro x y le
    exact Set.ncard_le_ncard (Set.inter_subset_inter (Set.Icc_subset_Icc le_rfl le)
      (Set.Subset.rfl)) ((Set.finite_Icc _ _).inter_of_left _)
  have many (n : ℕ) : 2^(n^2) ≤ C (2^(2*n^2+2*n+g n)) * 2^(g n) := by
    let N := 2^(2*n^2+2*n+g n)
    obtain ⟨m,hm,ha⟩ := agree (N+1) n
    have eqs : (Set.Icc 1 N) ∩ A = (Set.Icc 1 N) ∩ sets m := by
      ext t
      constructor
      · rintro ⟨hi, ht⟩
        exact ⟨hi,(same m t (ha t (by have := hi.2; omega))).2 ht⟩
      · rintro ⟨hi, ht⟩
        exact ⟨hi,(same m t (ha t (by have := hi.2; omega))).1 ht⟩
    change 2^(n^2) ≤ (Set.Icc 1 N ∩ A).ncard * 2^(g n)
    rw [eqs]
    exact (Classical.choose_spec (finite m)).2 n hm
  have bounds := interpolate g C mono small many
  refine ⟨A,?_,hs,fun k hk => ?_⟩
  · intro hfin
    obtain ⟨T,hT⟩ := bounds 3 (by decide)
    let N := T+A.ncard^6+1
    have hcard : C N ≤ A.ncard := Set.ncard_le_ncard Set.inter_subset_right hfin
    have hc : C N ^ 6 ≤ A.ncard ^ 6 := Nat.pow_le_pow_left hcard 6
    have hn : N ≤ C N ^ 6 := by simpa using hT N (by dsimp [N]; omega)
    omega
  · obtain ⟨T,hT⟩ := bounds k hk
    exact ⟨1,T,fun N hn => by simpa [C] using hT N hn⟩

theorem main : H1 → H2 → OMA.R_Erdos39_erdos_39_R3.H2 :=
  extract

end OMA.R_Erdos39_erdos_39_R3_H2_R2
