import OMAStatements.S_oeis_a271026
/-!
OEIS A271026, Z.-W. Sun. Collisions with equal and unequal power sums.
On the shifted scale 24n+1, multiplicity propagates under
84th-power dilation. For a listed singleton only one new shift
is needed. Primitive inputs reduce to factoring six times a
difference of power sums. Both hypotheses are necessary.
Bitset convolution follows our A262827/A270533 two-channel sieve.
-/
namespace OMA.R_oeis_a271026_R1
open OMA.S_oeis_a271026

def H1 : Prop := ∀ n : ℕ, 4000000 < n →
    ¬(∃ m k : ℕ, m<n ∧ 0 < k ∧
        24*(n:ℤ)+1=(k:ℤ)^84*(24*(m:ℤ)+1)) →
    ¬(∃ x y k : ℕ, 0 < k ∧ 24*(n:ℤ)+1=24*((x:ℤ)^7+(y:ℤ)^4)+25*(k:ℤ)^6) →
    let E := fun (t : ℕ × ℕ × ℕ) => (t.1:ℤ)^7+(t.2.1:ℤ)^4+(t.2.2:ℤ)^3
    ¬(∃ u v, u ≠ v ∧ E u=E v ∧ IsSquare (24*(n:ℤ)+1-24*E u)) →
    ∃ u v, ∃ d t : ℤ, 0 < d ∧ d < t ∧
      d*t=6*(E v-E u) ∧ 24*(n:ℤ)+1=24*E u+(d+t)^2

def H2 : Prop := ∀ n m k : ℕ, 4000000 < n → m ∈ ({0,47,61,62,112,175,448,573,714,1073,1175,1839,2167,8043,13844} : Finset ℕ) →
    0 < k → 24*(n:ℤ)+1=(k:ℤ)^84*(24*(m:ℤ)+1) →
    let E := fun (t : ℕ × ℕ × ℕ) => (t.1:ℤ)^7+(t.2.1:ℤ)^4+(t.2.2:ℤ)^3
    ∀ u, IsSquare (24*(m:ℤ)+1-24*E u) →
      ∃ v, v ≠ (k^12*u.1,k^21*u.2.1,k^28*u.2.2) ∧ IsSquare (24*(n:ℤ)+1-24*E v)

lemma shape (w : ℤ) : 24*(w*(3*w+1)/2)+1=(6*w+1)^2 := by
  have ev : w*(3*w+1)%2=0 := by
    rw [Int.mul_emod]
    by_cases h : w%2=0
    · rw [h];simp
    · have t : (3*w+1)%2=0 := by omega
      rw [t];simp
  have h : 2*(w*(3*w+1)/2)=w*(3*w+1) := by omega
  linear_combination 12*h

lemma undo (n : ℕ) (m r : ℤ) (h : 24*(n:ℤ)+1=24*m+r^2) :
    ∃ w : ℤ, m+w*(3*w+1)/2=n := by
  have t : r^2%6=1 := by omega
  rw [pow_two,Int.mul_emod] at t
  have l : 0 ≤ r%6 := by omega
  have u : r%6 < 6 := by omega
  have k : r%6=1 ∨ r%6=5 := by interval_cases r%6 <;> norm_num at *
  obtain ⟨w,g⟩ : ∃ w : ℤ, (6*w+1)^2=r^2 := by
    rcases k with k|k
    · exact ⟨(r-1)/6,by rw [show 6*((r-1)/6)+1=r by omega]⟩
    · exact ⟨(-r-1)/6,by rw [show 6*((-r-1)/6)+1= -r by omega,neg_sq]⟩
  have := shape w
  exact ⟨w,by omega⟩

lemma unique_w {a b : ℤ} (h : a*(3*a+1)/2=b*(3*b+1)/2) : a=b := by
  have e : (6*a+1)^2=(6*b+1)^2 := by rw [←shape,←shape,h]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with e|e <;> omega

lemma bound (n : ℕ) : {v : ℕ × ℕ × ℕ × ℤ | (v.1:ℤ)^7+(v.2.1:ℤ)^4+(v.2.2.1:ℤ)^3+v.2.2.2*(3*v.2.2.2+1)/2=(n:ℤ)}.Finite := by
  let b := Set.finite_Iic n
  refine (b.prod (b.prod (b.prod (Set.finite_Icc (-(n:ℤ)) (n:ℤ))))).subset ?_
  rintro ⟨x,y,z,w⟩ h
  change (x:ℤ)^7+(y:ℤ)^4+(z:ℤ)^3+w*(3*w+1)/2=(n:ℤ) at h
  change x ≤ n ∧ y ≤ n ∧ z ≤ n ∧ -(n:ℤ) ≤ w ∧ w ≤ n
  have a (u k : ℕ) (hk : k ≠ 0) : (u:ℤ) ≤ (u:ℤ)^k := by
    exact_mod_cast Nat.le_self_pow hk u
  have := a x 7 (by decide)
  have := a y 4 (by decide)
  have := a z 3 (by decide)
  have l : 2*w ≤ w*(3*w+1) ∧ -2*w ≤ w*(3*w+1) := by
    rcases lt_trichotomy w 0 with h|h|h <;> constructor <;> nlinarith only [h]
  omega

lemma twins (n : ℕ) :
    let E := fun (t : ℕ × ℕ × ℕ) => (t.1:ℤ)^7+(t.2.1:ℤ)^4+(t.2.2:ℤ)^3
    1 < a n ↔ ∃ u v, ∃ r s : ℤ, u ≠ v ∧
      24*(n:ℤ)+1=24*E u+r^2 ∧ 24*(n:ℤ)+1=24*E v+s^2 := by
  intro E
  rw [a,Set.one_lt_ncard (bound n)]
  constructor
  · rintro ⟨⟨x,y,z,w⟩,p,⟨i,j,k,l⟩,q,h⟩
    change E (x,y,z)+w*(3*w+1)/2=(n:ℤ) at p
    change E (i,j,k)+l*(3*l+1)/2=(n:ℤ) at q
    refine ⟨(x,y,z),(i,j,k),6*w+1,6*l+1,?_,by rw [←shape];omega,by rw [←shape];omega⟩
    intro eq
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    have e : w=l := unique_w (by omega)
    exact h (by rw [e])
  · rintro ⟨⟨x,y,z⟩,⟨i,j,k⟩,r,s,ne,h,g⟩
    obtain ⟨w,hw⟩ := undo n _ _ h
    obtain ⟨l,hl⟩ := undo n _ _ g
    refine ⟨(x,y,z,w),hw,(i,j,k,l),hl,?_⟩
    intro e
    apply ne
    simp only [Prod.mk.injEq] at e ⊢
    tauto

lemma split (n : ℕ) (a b r s : ℤ) (ha : a<b)
    (h : 24*(n:ℤ)+1=24*a+r^2) (k : 24*(n:ℤ)+1=24*b+s^2) :
    ∃ d t : ℤ, 0 < d ∧ d < t ∧ d*t=6*(b-a) ∧ 24*(n:ℤ)+1=24*a+(d+t)^2 := by
  let R := |r|
  let S := |s|
  have hp : 24*(n:ℤ)+1=24*a+R^2 := by simpa [R] using h
  have hq : 24*(n:ℤ)+1=24*b+S^2 := by simpa [S] using k
  have odd (x : ℤ) (hm : x^2%2=1) : x%2=1 := by
    rw [pow_two,Int.mul_emod] at hm
    by_contra bad
    have t : x%2=0 := by omega
    simp [t] at hm
  have u := odd R (by omega)
  have v := odd S (by omega)
  have hr : 0 ≤ R := abs_nonneg r
  have hs : 0 ≤ S := abs_nonneg s
  have lt : S < R := by nlinarith only [hp,hq,ha,hr,hs]
  obtain ⟨d,t,ed,et⟩ : ∃ d t : ℤ, R=d+t ∧ S=t-d :=
    ⟨(R-S)/2,(R+S)/2,by omega,by omega⟩
  rw [ed] at hp
  rw [et] at hq
  exact ⟨d,t,by omega,by omega,by nlinarith only [hp,hq],hp⟩

theorem collisions (n : ℕ) :
    let E := fun (t : ℕ × ℕ × ℕ) => (t.1:ℤ)^7+(t.2.1:ℤ)^4+(t.2.2:ℤ)^3
    1 < a n ↔ (∃ u v, u ≠ v ∧ E u=E v ∧ IsSquare (24*(n:ℤ)+1-24*E u)) ∨
    (∃ u v, ∃ d t : ℤ, 0 < d ∧ d < t ∧
      d*t=6*(E v-E u) ∧ 24*(n:ℤ)+1=24*E u+(d+t)^2) := by
  intro E
  have eq : 1 < a n ↔ ∃ u v, ∃ r s : ℤ, u ≠ v ∧
      24*(n:ℤ)+1=24*E u+r^2 ∧ 24*(n:ℤ)+1=24*E v+s^2 := twins n
  rw [eq]
  constructor
  · rintro ⟨u,v,r,s,ne,h,k⟩
    rcases lt_trichotomy (E u) (E v) with l|l|l
    · exact Or.inr ⟨u,v,split _ _ _ _ _ l h k⟩
    · exact Or.inl ⟨u,v,ne,l,r,by rw [←pow_two];omega⟩
    · exact Or.inr ⟨v,u,split _ _ _ _ _ l k h⟩
  · rintro (⟨u,v,ne,h,r,k⟩|⟨u,v,d,t,l,f,h,k⟩)
    · rw [←pow_two] at k
      exact ⟨u,v,r,r,ne,by omega,by omega⟩
    have ne : u ≠ v := by
      intro eq
      rw [eq,sub_self,mul_zero] at h
      have := mul_pos l (lt_trans l f)
      omega
    exact ⟨u,v,d+t,t-d,ne,k,by linear_combination k+4*h⟩

lemma single (L : List ℕ) (n : ℕ)
    (h : (L.foldr (fun i r => r ||| ((1:ℕ) <<< i)) 0).testBit n) : n ∈ L := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    simp only [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact List.mem_cons_of_mem _ (ih h)
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    have t := h.2
    rw [show (1:ℕ)=2^0 by rfl,Nat.testBit_two_pow,decide_eq_true_eq] at t
    exact List.mem_cons.mpr (Or.inl (by omega))

-- Two parallel channels count up to saturation at two. A cross term
-- is sound because the leading indices of different shifts are distinct.
lemma mix {α : Type} (f : ℕ → ℕ) (v : ℕ × ℕ) (L : List ℕ)
    (R : ℕ → α → Prop) (W : ℕ → ℕ × α → Prop)
    (one : ∀ m, v.1.testBit m → ∃ b, R m b)
    (two : ∀ m, v.2.testBit m → ∃ b c, R m b ∧ R m c ∧ b ≠ c)
    (lift : ∀ i m b, R m b → W (f i + m) (i,b)) (hn : L.Nodup) (n : ℕ) :
    let M := fun (f : ℕ → ℕ) (v : ℕ × ℕ) (L : List ℕ) =>
      L.foldr (fun i (r : ℕ × ℕ) =>
        let t := v.1 <<< f i
        (r.1 ||| t, (r.2 ||| (v.2 <<< f i)) ||| (r.1 &&& t))) (0,0)
    ((M f v L).1.testBit n → ∃ b, W n b ∧ b.1 ∈ L) ∧
    ((M f v L).2.testBit n → ∃ b c, W n b ∧ W n c ∧ b ≠ c) := by
  let M := fun (f : ℕ → ℕ) (v : ℕ × ℕ) (L : List ℕ) =>
      L.foldr (fun i (r : ℕ × ℕ) =>
        let t := v.1 <<< f i
        (r.1 ||| t, (r.2 ||| (v.2 <<< f i)) ||| (r.1 &&& t))) (0,0)
  change ((M f v L).1.testBit n → _) ∧ ((M f v L).2.testBit n → _)
  induction L with
  | nil => simp [M]
  | cons i L ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp hn
    obtain ⟨left,right⟩ := ih nd
    let t := v.1 <<< f i
    let r := M f v L
    have hit (h : t.testBit n) : ∃ b, W n (i,b) := by
      simp only [t,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨b,g⟩ := one _ h.2
      exact ⟨b,by simpa only [show f i+(n-f i)=n by omega] using lift i _ b g⟩
    constructor
    · intro h
      change (r.1 ||| t).testBit n = true at h
      rw [Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h|h
      · obtain ⟨b,g,j⟩ := left h
        exact ⟨b,g,List.mem_cons_of_mem _ j⟩
      obtain ⟨b,g⟩ := hit h
      exact ⟨(i,b),g,by simp⟩
    · intro h
      change ((r.2 ||| (v.2 <<< f i)) ||| (r.1 &&& t)).testBit n = true at h
      simp only [Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true] at h
      rcases h with (h|h)|⟨a,b⟩
      · exact right h
      · simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
        obtain ⟨b,c,g,G,ne⟩ := two _ h.2
        have e : f i + (n-f i)=n := by omega
        exact ⟨(i,b),(i,c),by simpa only [e] using lift i _ b g,
          by simpa only [e] using lift i _ c G,fun h => ne (congrArg Prod.snd h)⟩
      · obtain ⟨z,g,j⟩ := left a
        obtain ⟨u,k⟩ := hit b
        exact ⟨z,(i,u),g,k,fun e => no (by simpa [e] using j)⟩

lemma getbit (b n m : ℕ) (h : n < m) (e : b % 2^m = 2^m-1) : b.testBit n := by
  have t := congrArg (fun k : ℕ => k.testBit n) e
  simpa [Nat.testBit_mod_two_pow,h] using t


lemma step {α : Type} (f : ℕ → ℕ) (v : ℕ × ℕ) (k : ℕ)
    (R : ℕ → α → Prop) (W : ℕ → ℕ × α → Prop)
    (hits : ∀ m, (v.1.testBit m → ∃ b, R m b) ∧
      (v.2.testBit m → ∃ b c, R m b ∧ R m c ∧ b ≠ c))
    (lift : ∀ i m b, R m b → W (f i + m) (i,b)) :
    let M := fun (f : ℕ → ℕ) (v : ℕ × ℕ) (L : List ℕ) =>
      L.foldr (fun i (r : ℕ × ℕ) =>
        let t := v.1 <<< f i
        (r.1 ||| t, (r.2 ||| (v.2 <<< f i)) ||| (r.1 &&& t))) (0,0)
    let u := M f v (List.range k)
    ∀ n, (u.1.testBit n → ∃ b, W n b) ∧ (u.2.testBit n → ∃ b c, W n b ∧ W n c ∧ b ≠ c) := by
  intro M u n
  have h := mix f v (List.range k) R W (fun m => (hits m).1) (fun m => (hits m).2)
    lift List.nodup_range n
  exact ⟨fun p => let ⟨b,t,_⟩ := h.1 p; ⟨b,t⟩,h.2⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma finite_masks :
    let M := fun (f : ℕ → ℕ) (v : ℕ × ℕ) (L : List ℕ) =>
      L.foldr (fun i (r : ℕ × ℕ) =>
        let t := v.1 <<< f i
        (r.1 ||| t, (r.2 ||| (v.2 <<< f i)) ||| (r.1 &&& t))) (0,0)
    let pent := fun (z : ℤ) => (z*(3*z+1)/2).toNat
    let L := (List.range 1635).map (fun (j : ℕ) => pent j) ++
      (List.range 1635).map (fun (j : ℕ) => pent (- (j:ℤ)))
    let sh := fun (I : List ℕ) => I.foldr (fun i r => r ||| ((1:ℕ) <<< i)) 0
    let z := M (fun j => j^3) (sh L,0) (List.range 159)
    let y := M (fun j => j^4) z (List.range 45)
    let u := M (fun j => j^7) y (List.range 6)
    let ex := sh [0,47,61,62,112,175,448,573,714,1073,1175,1839,2167,8043,13844]
    u.1 % 2^4000001 = 2^4000001-1 ∧ (u.2 ||| ex) % 2^4000001 = 2^4000001-1 := by
  decide +kernel

set_option maxRecDepth 8000 in
theorem finite_range (n : ℕ) (hn : n ≤ 4000000) :
    0 < a n ∧ (a n = 1 → n ∈ ({0,47,61,62,112,175,448,573,714,1073,1175,1839,2167,8043,13844} : Finset ℕ)) := by
  let M := fun (f : ℕ → ℕ) (v : ℕ × ℕ) (L : List ℕ) =>
    L.foldr (fun i (r : ℕ × ℕ) =>
      let t := v.1 <<< f i
      (r.1 ||| t, (r.2 ||| (v.2 <<< f i)) ||| (r.1 &&& t))) (0,0)
  let pent := fun (z : ℤ) => (z*(3*z+1)/2).toNat
  let L := (List.range 1635).map (fun (j : ℕ) => pent j) ++
    (List.range 1635).map (fun (j : ℕ) => pent (- (j:ℤ)))
  let sh := fun (I : List ℕ) => I.foldr (fun i r => r ||| ((1:ℕ) <<< i)) 0
  let z := M (fun j => j^3) (sh L,0) (List.range 159)
  let y := M (fun j => j^4) z (List.range 45)
  let u := M (fun j => j^7) y (List.range 6)
  let ex := sh [0,47,61,62,112,175,448,573,714,1073,1175,1839,2167,8043,13844]
  let R := fun (j : ℕ) (w : ℤ) => w*(3*w+1)/2=(j:ℤ)
  let S := fun (j : ℕ) (b : ℕ × ℤ) => (b.1:ℤ)^3+b.2*(3*b.2+1)/2=(j:ℤ)
  let T := fun (j : ℕ) (b : ℕ × ℕ × ℤ) => (b.1:ℤ)^4+(b.2.1:ℤ)^3+b.2.2*(3*b.2.2+1)/2=(j:ℤ)
  let Q := fun (n : ℕ) (v : ℕ × ℕ × ℕ × ℤ) => v ∈ {v : ℕ × ℕ × ℕ × ℤ | (v.1:ℤ)^7+(v.2.1:ℤ)^4+(v.2.2.1:ℤ)^3+v.2.2.2*(3*v.2.2.2+1)/2=(n:ℤ)}
  have hS := step (fun i => i^3) (sh L,0) 159 R S (by
    intro m
    constructor
    · intro t
      dsimp only [sh] at t
      have h := single L m t
      have hp (w : ℤ) : R (pent w) w := by
        have t := shape w
        have := sq_nonneg (6*w+1)
        dsimp [R,pent]
        omega
      rcases List.mem_append.mp h with h|h
      · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
        exact ⟨_,hp j⟩
      · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
        exact ⟨_,hp (- (j:ℤ))⟩
    · simp) (by intro i m b h;dsimp [S,R] at h ⊢; omega)
  have hT := step (fun i => i^4) z 45 S T hS (by intro i m b h; dsimp [T,S] at h ⊢; omega)
  have hQ := step (fun i => i^7) y 6 T Q hT (by
    rintro i m ⟨j,k,l⟩ h
    change (i:ℤ)^7+(j:ℤ)^4+(k:ℤ)^3+l*(3*l+1)/2=↑(i^7+m)
    push_cast
    dsimp [T] at h
    omega)
  have masks : u.1 % 2^4000001 = 2^4000001-1 ∧ (u.2 ||| ex) % 2^4000001 = 2^4000001-1 := finite_masks
  have hit := getbit _ n _ (by omega) masks.1
  obtain ⟨b,h⟩ := (hQ n).1 hit
  refine ⟨(Set.ncard_pos (bound n)).mpr ⟨b,h⟩,?_⟩
  intro eq
  have hh := getbit _ n _ (by omega) masks.2
  rw [Nat.testBit_or,Bool.or_eq_true] at hh
  rcases hh with h|h
  · obtain ⟨b,c,g,k,ne⟩ := (hQ n).2 h
    have t : 1 < a n := (Set.one_lt_ncard (bound n)).mpr ⟨b,g,c,k,ne⟩
    omega
  · have t := single [0,47,61,62,112,175,448,573,714,1073,1175,1839,2167,8043,13844] n h
    simpa using t

set_option maxRecDepth 4000 in
lemma audit :
    ∃ L : List (ℕ × ℕ × ℕ × ℕ), L.map Prod.fst = [0,47,61,62,112,175,448,573,714,1073,1175,1839,2167,8043,13844] ∧
      ∀ t ∈ L, ∀ x : Fin 4, ∀ y : Fin 11, ∀ z : Fin 25,
        let k := x.val^7 + y.val^4 + z.val^3
        let u := 24*(t.1-k)+1
        k ≤ t.1 → u.sqrt^2=u → (x.val,y.val,z.val)=t.2 := by
  refine ⟨[(0,0,0,0),(47,1,2,2),(61,1,1,2),(62,0,0,3),(112,1,3,2),(175,1,3,1),(448,2,4,4),(573,1,4,6),(714,2,4,0),(1073,0,2,10),(1175,0,5,5),(1839,1,4,5),(2167,1,5,11),(8043,1,2,20),(13844,3,2,21)],rfl,?_⟩
  decide +kernel

lemma size {n : ℕ} (hn : n ∈ ({0,47,61,62,112,175,448,573,714,1073,1175,1839,2167,8043,13844} : Finset ℕ)) : n ≤ 13844 := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hn;omega

theorem listed_singletons (n : ℕ) (hn : n ∈ ({0,47,61,62,112,175,448,573,714,1073,1175,1839,2167,8043,13844} : Finset ℕ)) : a n=1 := by
  have hi := size hn
  have pos := (finite_range n (by omega)).1
  obtain ⟨L,e,h⟩ := audit
  have m : n ∈ L.map Prod.fst := by rw [e];simpa using hn
  obtain ⟨⟨i,t⟩,mem,im⟩ := List.mem_map.mp m
  change i=n at im
  subst i
  have same (x y z : ℕ) (w : ℤ) (p : (x:ℤ)^7+(y:ℤ)^4+(z:ℤ)^3+w*(3*w+1)/2=(n:ℤ)) : (x,y,z)=t := by
    have he := shape w
    have le : x^7+y^4+z^3 ≤ n := by
      have h' : (x:ℤ)^7+(y:ℤ)^4+(z:ℤ)^3 ≤ n := by have := sq_nonneg (6*w+1);omega
      exact_mod_cast h'
    have lx : x < 4 := by
      by_contra bad
      have := Nat.pow_le_pow_left (by omega : 4 ≤ x) 7
      omega
    have ly : y < 11 := by
      by_contra bad
      have := Nat.pow_le_pow_left (by omega : 11 ≤ y) 4
      omega
    have lz : z < 25 := by
      by_contra bad
      have := Nat.pow_le_pow_left (by omega : 25 ≤ z) 3
      omega
    apply h (n,t) mem ⟨x,lx⟩ ⟨y,ly⟩ ⟨z,lz⟩ le
    have id : 24*(n-(x^7+y^4+z^3))+1 = (6*w+1).natAbs^2 := by
      apply Int.ofNat_inj.mp
      rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub le,pow_two (6*w+1).natAbs,Int.natAbs_mul_self]
      push_cast
      linear_combination he-24*p
    change (24*(n-(x^7+y^4+z^3))+1).sqrt^2=24*(n-(x^7+y^4+z^3))+1
    rw [id,Nat.sqrt_eq']
  have up : a n ≤ 1 := by
    apply (Set.ncard_le_one (bound n)).mpr
    rintro ⟨x,y,z,w⟩ p ⟨X,Y,Z,W⟩ q
    have eq := (same x y z w p).trans (same X Y Z W q).symm
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    change (x:ℤ)^7+(y:ℤ)^4+(z:ℤ)^3+w*(3*w+1)/2=(n:ℤ) at p
    change (x:ℤ)^7+(y:ℤ)^4+(z:ℤ)^3+W*(3*W+1)/2=(n:ℤ) at q
    have e : w=W := unique_w (by omega)
    rw [e]
  omega

theorem grow (n m k : ℕ) (hk : 0 < k)
    (he : 24*(n:ℤ)+1=(k:ℤ)^84*(24*(m:ℤ)+1)) (h : 1 < a m) : 1 < a n := by
  let E := fun (t : ℕ × ℕ × ℕ) => (t.1:ℤ)^7+(t.2.1:ℤ)^4+(t.2.2:ℤ)^3
  let f := fun (u : ℕ × ℕ × ℕ) => (k^12*u.1,k^21*u.2.1,k^28*u.2.2)
  have hf : Function.Injective f := by
    intro i j e
    simpa [f,Prod.ext_iff,ne_of_gt hk] using e
  have pow (u) : E (f u)=(k:ℤ)^84*E u := by dsimp [f,E];ring
  obtain ⟨u,v,r,s,ne,p,q⟩ := (twins m).mp h
  change 24*(m:ℤ)+1=24*E u+r^2 at p
  change 24*(m:ℤ)+1=24*E v+s^2 at q
  apply (twins n).mpr
  refine ⟨f u,f v,(k:ℤ)^42*r,(k:ℤ)^42*s,fun e => ne (hf e),?_,?_⟩
  · change 24*(n:ℤ)+1=24*E (f u)+((k:ℤ)^42*r)^2
    rw [he,p,pow];ring
  · change 24*(n:ℤ)+1=24*E (f v)+((k:ℤ)^42*s)^2
    rw [he,q,pow];ring

theorem sixthPower (n x y k : ℕ) (hk : 0 < k)
    (he : 24*(n:ℤ)+1=24*((x:ℤ)^7+(y:ℤ)^4)+25*(k:ℤ)^6) : 1 < a n := by
  apply (twins n).mpr
  refine ⟨(x,y,k^2),(x,y,0),(k:ℤ)^3,5*(k:ℤ)^3,by simp [ne_of_gt hk],?_,?_⟩ <;>
    rw [he] <;> dsimp only <;> simp only [Nat.cast_pow,Nat.cast_zero] <;> ring

theorem necessary (sol : type_of% @OMA.S_oeis_a271026.main) : H1 ∧ H2 := by
  have two (n : ℕ) (big : 4000000 < n) : 1 < a n := by
    obtain ⟨pos,exc⟩ := sol n
    by_contra bad
    have := size (exc (by omega))
    omega
  constructor
  · intro n big _ _ E ne
    exact ((collisions n).mp (two n big)).resolve_left ne
  · intro n m k big _ _ _ E u _
    obtain ⟨v,w,r,s,ne,h,g⟩ := (twins n).mp (two n big)
    change 24*(n:ℤ)+1=24*E v+r^2 at h
    change 24*(n:ℤ)+1=24*E w+s^2 at g
    by_cases t : v=(k^12*u.1,k^21*u.2.1,k^28*u.2.2)
    · exact ⟨w,fun a => ne (t.trans a.symm),s,by rw [←pow_two];omega⟩
    · exact ⟨v,t,r,by rw [←pow_two];omega⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a271026.main := by
  intro h h₂ n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 4000000
    · exact finite_range n small
    have big : 1 < a n := by
      by_cases sc : ∃ m k : ℕ, m<n ∧ 0 < k ∧
        24*(n:ℤ)+1=(k:ℤ)^84*(24*(m:ℤ)+1)
      · obtain ⟨m,k,lt,hk,e⟩ := sc
        obtain ⟨pos,f⟩ := ih m lt
        by_cases exc : m ∈ ({0,47,61,62,112,175,448,573,714,1073,1175,1839,2167,8043,13844} : Finset ℕ)
        · let E := fun (t : ℕ × ℕ × ℕ) => (t.1:ℤ)^7+(t.2.1:ℤ)^4+(t.2.2:ℤ)^3
          obtain ⟨⟨x,y,z,w⟩,t⟩ := (Set.ncard_pos (bound m)).mp pos
          change E (x,y,z)+w*(3*w+1)/2=(m:ℤ) at t
          have r : 24*(m:ℤ)+1=24*E (x,y,z)+(6*w+1)^2 := by rw [←shape];omega
          have rr : IsSquare (24*(m:ℤ)+1-24*E (x,y,z)) :=
            ⟨6*w+1,by rw [←pow_two];omega⟩
          obtain ⟨v,ne,s,g⟩ := h₂ n m k (by omega) exc hk e (x,y,z) rr
          change 24*(n:ℤ)+1-24*E v=s*s at g
          apply (twins n).mpr
          refine ⟨v,(k^12*x,k^21*y,k^28*z),s,(k:ℤ)^42*(6*w+1),ne,?_,?_⟩
          · change 24*(n:ℤ)+1=24*E v+s^2
            rw [←pow_two] at g
            omega
          · rw [e,r]
            dsimp [E]
            ring
        have : a m ≠ 1 := fun g => exc (f g)
        exact grow n m k hk e (by omega)
      by_cases sp : ∃ x y k : ℕ, 0 < k ∧ 24*(n:ℤ)+1=24*((x:ℤ)^7+(y:ℤ)^4)+25*(k:ℤ)^6
      · obtain ⟨x,y,k,hk,e⟩ := sp
        exact sixthPower n x y k hk e
      let E := fun (t : ℕ × ℕ × ℕ) => (t.1:ℤ)^7+(t.2.1:ℤ)^4+(t.2.2:ℤ)^3
      apply (collisions n).mpr
      by_cases eq : ∃ u v, u ≠ v ∧ E u=E v ∧ IsSquare (24*(n:ℤ)+1-24*E u)
      · exact Or.inl eq
      exact Or.inr (h n (by omega) sc sp eq)
    exact ⟨by omega,fun eq => by omega⟩

end OMA.R_oeis_a271026_R1
