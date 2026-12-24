import OMAStatements.S_oeis_a133604

-- Reduction oeis-a133604.R2 of A133604: Elements of A005282 that are also the sum of a pair of not necessarily distinct elements of A005282.
-- Credit: @minimumnz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a133604_R2

open OMA.S_oeis_a133604

lemma admissible {L : List ℕ} {u : ℕ} (h : SumsDistinct L)
    (top : ∀ x ∈ L, x < u)
    (ok : ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L, x < y → y ≤ z → u+x ≠ y+z) :
    SumsDistinct (u :: L) := by
  intro x hx y hy z hz w hw hxy hzw eq
  simp only [List.mem_cons] at hx hy hz hw
  have xb : x ≤ u := hx.elim (fun e => e.le) (fun t => (top _ t).le)
  have zb : z ≤ u := hz.elim (fun e => e.le) (fun t => (top _ t).le)
  rcases hy with rfl|hy <;> rcases hw with rfl|hw
  · omega
  · have wb := top _ hw
    have z' := hz.resolve_left (by omega)
    have x' := hx.resolve_left (by omega)
    exact False.elim (ok _ x' _ z' _ hw (by omega) hzw (by omega))
  · have yb := top _ hy
    have x' := hx.resolve_left (by omega)
    have z' := hz.resolve_left (by omega)
    exact False.elim (ok _ z' _ x' _ hy (by omega) hxy (by omega))
  · exact h _ (hx.resolve_left (by have := top _ hy;omega)) _ hy
      _ (hz.resolve_left (by have := top _ hw;omega)) _ hw hxy hzw eq

lemma advance (L : List ℕ) (h : SumsDistinct L)
    (hm : ∀ x ∈ L, x ≤ L.headD 0) :
    L.headD 0 < «next» L ∧ SumsDistinct («next» L :: L) := by
  have ex : {m | L.headD 0 < m ∧ SumsDistinct (m :: L)}.Nonempty := by
    refine ⟨2*L.headD 0+1,by omega,admissible h (fun x hx => by have := hm _ hx;omega) ?_⟩
    intro x hx y hy z hz _ _
    have hy' := hm _ hy
    have hz' := hm _ hz
    omega
  exact Nat.sInf_mem ex

lemma state (k : ℕ) : SumsDistinct (terms k) ∧ (terms k).headD 0 ∈ terms k ∧
    k < (terms k).headD 0 ∧ ∀ x ∈ terms k, 0 < x ∧ x ≤ (terms k).headD 0 := by
  induction k with
  | zero => simp [terms,SumsDistinct]
  | succ k ih =>
    obtain ⟨lt,hd⟩ := advance (terms k) ih.1 (fun x hx => (ih.2.2.2 x hx).2)
    rw [terms]
    simp only [List.headD_cons,List.mem_cons]
    refine ⟨hd,Or.inl trivial,by have := ih.2.2.1;omega,?_⟩
    rintro x (rfl|hx)
    · exact ⟨by omega,le_rfl⟩
    exact ⟨(ih.2.2.2 x hx).1,(ih.2.2.2 x hx).2.trans lt.le⟩

lemma persist {x i j : ℕ} (h : x ∈ terms i) (le : i ≤ j) : x ∈ terms j := by
  induction j,le using Nat.le_induction with
  | base => exact h
  | succ j _ ih => rw [terms];exact List.mem_cons_of_mem _ ih

lemma sidon {x y z w : ℕ} (hx : InMC x) (hy : InMC y) (hz : InMC z) (hw : InMC w)
    (hxy : x ≤ y) (hzw : z ≤ w) (eq : x+y=z+w) : x=z ∧ y=w := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  obtain ⟨k,hk⟩ := hz
  obtain ⟨l,hl⟩ := hw
  exact (state (i+j+k+l)).1 _ (persist hi (by omega)) _ (persist hj (by omega))
    _ (persist hk (by omega)) _ (persist hl (by omega)) hxy hzw eq

lemma greedy (n : ℕ) (hn : 0 < n) :
    InMC n ↔ ¬ ∃ x y z : ℕ, InMC x ∧ InMC y ∧ InMC z ∧ x < y ∧ y ≤ z ∧ z < n ∧ n+x=y+z := by
  constructor
  · rintro h ⟨x,y,z,hx,hy,hz,lt,le,lt',eq⟩
    exact lt.ne (sidon hx h hy hz (by omega) le (by omega)).1
  intro ok
  have go (k : ℕ) (hu : n ≤ (terms k).headD 0) : n ∈ terms k := by
    induction k with
    | zero => simp [terms] at hu ⊢;omega
    | succ k ih =>
      by_cases le : n ≤ (terms k).headD 0
      · exact persist (ih le) (Nat.le_succ _)
      have top (x : ℕ) (hx : x ∈ terms k) : x < n :=
        lt_of_le_of_lt ((state k).2.2.2 x hx).2 (by omega)
      have good : SumsDistinct (n :: terms k) := by
        apply admissible (state k).1 top
        intro x hx y hy z hz hxy hyz eq
        exact ok ⟨x,y,z,⟨k,hx⟩,⟨k,hy⟩,⟨k,hz⟩,hxy,hyz,top _ hz,eq⟩
      have small : «next» (terms k) ≤ n := Nat.sInf_le
        (show n ∈ {m | (terms k).headD 0 < m ∧ SumsDistinct (m :: terms k)} from ⟨by omega,good⟩)
      rw [terms] at hu ⊢
      exact List.mem_cons.mpr (.inl (le_antisymm hu small))
  exact ⟨n,go n (state n).2.2.1.le⟩

open OMA.S_oeis_a133604 Finset

lemma positive {n : ℕ} (h : InMC n) : 0 < n := by
  obtain ⟨k,h⟩ := h
  exact ((state k).2.2.2 _ h).1

/-- A descending, greedily saturated Sidon set in [0,N) is the reflection
of the original sequence through the map x ↦ N−x. -/
lemma identify {N : ℕ} {S : Finset ℕ} (bd : S ⊆ range N)
    (unique : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      a ≤ b → c ≤ d → a+b=c+d → a=c)
    (cover : ∀ u ∈ range N, u ∉ S →
      ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, u < x ∧ x ≤ y ∧ y < z ∧ u+z=x+y)
    (n : ℕ) (hn : 0 < n) (hu : n ≤ N) : N-n ∈ S ↔ InMC n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    constructor
    · intro hm
      rw [greedy _ hn]
      rintro ⟨x,y,z,hx,hy,hz,lt,le,lt',eq⟩
      have rx := (ih x (by omega) (positive hx) (by omega)).mpr hx
      have ry := (ih y (by omega) (positive hy) (by omega)).mpr hy
      have rz := (ih z (by omega) (positive hz) (by omega)).mpr hz
      have := unique _ hm _ rx _ rz _ ry (by omega) (by omega) (by omega)
      omega
    intro h
    by_contra miss
    obtain ⟨x,hx,y,hy,z,hz,lt,le,lt',eq⟩ := cover (N-n) (mem_range.mpr (by omega)) miss
    have zN := mem_range.mp (bd hz)
    have get (a : ℕ) (ha : a ∈ S) (h₁ : N-n < a) (h₂ : a < N) : InMC (N-a) :=
      (ih _ (by omega : N-a<n) (by omega) (by omega)).mp
        (by rw [show N-(N-a)=a by omega];exact ha)
    exact (greedy n hn).mp h ⟨N-z,N-y,N-x,get z hz (by omega) zN,
      get y hy (by omega) (by omega),get x hx lt (by omega),
      by omega,by omega,by omega,by omega⟩

lemma build (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ range N ∧
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
        a ≤ b → c ≤ d → a+b=c+d → a=c) ∧
      (∀ u ∈ range N, u ∉ S →
        ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, u < x ∧ x ≤ y ∧ y < z ∧ u+z=x+y) := by
  classical
  let S := (range N).filter fun x => InMC (N-x)
  have mem (x : ℕ) : x ∈ S ↔ x<N ∧ InMC (N-x) := by simp [S]
  refine ⟨S,filter_subset _ _,?_,?_⟩
  · intro a ha b hb c hc d hd hab hcd eq
    obtain ⟨al,a'⟩ := (mem _).mp ha
    obtain ⟨bl,b'⟩ := (mem _).mp hb
    obtain ⟨cl,c'⟩ := (mem _).mp hc
    obtain ⟨dl,d'⟩ := (mem _).mp hd
    have := sidon b' a' d' c' (by omega) (by omega) (by omega)
    omega
  · intro u hu h
    have lt := mem_range.mp hu
    have miss : ¬InMC (N-u) := fun hh => h ((mem _).mpr ⟨lt,hh⟩)
    rw [greedy (N-u) (by omega),not_not] at miss
    obtain ⟨x,y,z,hx,hy,hz,hxy,hyz,hzu,eq⟩ := miss
    have get (a : ℕ) (ha : InMC a) (le : a ≤ N) : N-a ∈ S := by
      have pos := positive ha
      exact (mem _).mpr ⟨by omega,by rwa [show N-(N-a)=a by omega]⟩
    exact ⟨N-z,get z hz (by omega),N-y,get y hy (by omega),N-x,get x hx (by omega),
      by omega,by omega,by omega,by omega⟩

open Finset

lemma packing {N : ℕ} {S : Finset ℕ} (bd : S ⊆ range N)
    (unique : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      a ≤ b → c ≤ d → a+b=c+d → a=c) :
    S.card*S.card-S.card ≤ 2*(N-1) := by
  have le : S.offDiag.card ≤ ((Ico 1 (2*N)).erase N).card := by
    apply card_le_card_of_injOn (fun p : ℕ × ℕ => N+p.1-p.2)
    · rintro ⟨x,y⟩ h
      obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp h
      have := mem_range.mp (bd hx)
      have := mem_range.mp (bd hy)
      simp only [Finset.mem_coe,mem_erase,mem_Ico]
      omega
    rintro ⟨x,y⟩ hxy ⟨z,w⟩ hzw eq
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp hxy
    obtain ⟨hz,hw,_⟩ := mem_offDiag.mp hzw
    have h1 := mem_range.mp (bd hy)
    have h2 := mem_range.mp (bd hw)
    change N+x-y=N+z-w at eq
    change x≠y at ne
    simp only [Prod.mk.injEq]
    rcases le_total x w with l|l <;> rcases le_total z y with r|r
    · have := unique _ hx _ hw _ hz _ hy l r (by omega);omega
    · have := unique _ hx _ hw _ hy _ hz l r (by omega);omega
    · have := unique _ hw _ hx _ hz _ hy l r (by omega);omega
    · have := unique _ hw _ hx _ hy _ hz l r (by omega);omega
  rw [offDiag_card] at le
  by_cases h : N=0
  · simpa [h] using le
  rw [card_erase_of_mem (mem_Ico.mpr (by omega : 1 ≤ N ∧ N < 2*N)),Nat.card_Ico] at le
  omega

/-- Each skipped point is encoded by two or three distinct larger points.
The same certificate works for every suffix. -/
lemma capacity {N : ℕ} {S : Finset ℕ}
    (cover : ∀ u ∈ range N, u ∉ S →
      ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, u < x ∧ x ≤ y ∧ y < z ∧ u+z=x+y)
    (v : ℕ) :
    let k := (S.filter (v ≤ ·)).card
    N-v ≤ k + k.choose 2 + k.choose 3 := by
  let T := S.filter (v ≤ ·)
  let f (B : Finset ℕ) :=
    if B.card=2 then 2*(∑ i ∈ B, i)-3*B.sup id else (∑ i ∈ B, i)-2*B.sup id
  have sub : Ico v N ⊆ T ∪ ((T.powersetCard 2).image f ∪ (T.powersetCard 3).image f) := by
    intro u hu
    obtain ⟨lo,hi⟩ := mem_Ico.mp hu
    by_cases h : u ∈ S
    · exact mem_union_left _ (mem_filter.mpr ⟨h,lo⟩)
    obtain ⟨x,hx,y,hy,z,hz,hux,hxy,hyz,eq⟩ := cover u (mem_range.mpr hi) h
    have tx : x ∈ T := mem_filter.mpr ⟨hx,by omega⟩
    have ty : y ∈ T := mem_filter.mpr ⟨hy,by omega⟩
    have tz : z ∈ T := mem_filter.mpr ⟨hz,by omega⟩
    apply mem_union_right
    rcases hxy.eq_or_lt with rfl|lt
    · apply mem_union_left
      refine mem_image.mpr ⟨{x,z},mem_powersetCard.mpr ⟨by intro t ht;simp at ht;rcases ht with rfl|rfl <;> assumption,by simp [hyz.ne]⟩,?_⟩
      simp [f,hyz.ne,Finset.sup_insert,max_eq_right hyz.le]
      <;> omega
    · have ne := (lt.trans hyz).ne
      apply mem_union_right
      refine mem_image.mpr ⟨{x,y,z},mem_powersetCard.mpr ⟨by intro t ht;simp at ht;rcases ht with rfl|rfl|rfl <;> assumption,
        by simp [ne,lt.ne,hyz.ne]⟩,?_⟩
      simp [f,ne,lt.ne,hyz.ne,Finset.sup_insert,max_eq_right hyz.le,
        max_eq_right (lt.trans hyz).le]
      <;> omega
  have h := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) _))
  rw [Nat.card_Ico,card_powersetCard,card_powersetCard,←add_assoc] at h
  exact h

open OMA.S_oeis_a133604 Finset

lemma sum_obstruction {N : ℕ} (hn : 0 < N) {S : Finset ℕ}
    (unique : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      a ≤ b → c ≤ d → a+b=c+d → a=c)
    (cover : ∀ u ∈ range N, u ∉ S →
      ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, u < x ∧ x ≤ y ∧ y < z ∧ u+z=x+y) :
    0 ∉ S ↔ ∃ x ∈ S, ∃ y ∈ S, 0 < x ∧ x ≤ y ∧ x+y ∈ S := by
  constructor
  · intro h
    obtain ⟨x,hx,y,hy,z,hz,lt,le,_,eq⟩ := cover 0 (mem_range.mpr hn) h
    exact ⟨x,hx,y,hy,lt,le,by rwa [←eq,zero_add]⟩
  rintro ⟨x,hx,y,hy,lt,le,hz⟩ h
  exact lt.ne (unique _ h _ hz _ hx _ hy (Nat.zero_le _) le (zero_add _))

lemma not_three : ¬ InMC 3 := by
  have one : InMC 1 := ⟨0,by simp [terms]⟩
  have two : InMC 2 := by
    rw [greedy 2 (by decide)]
    rintro ⟨x,y,z,hx,_,_,lt,le,l,_⟩
    have := positive hx
    omega
  rw [greedy 3 (by decide)]
  exact fun h => h ⟨1,2,2,one,two,two,by decide,le_rfl,by decide,rfl⟩

def H1 : Prop := ∀ m : ℕ, 4 < m → Even m → ∀ S : Finset ℕ, S ⊆ range (2*m) →
    m ∈ S → S.card*S.card-S.card ≤ 2*(2*m-1) →
    (∀ v ≤ 2*m, let k := (S.filter (v ≤ ·)).card
      2*m-v ≤ k+k.choose 2+k.choose 3) →
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a ≤ b → c ≤ d → a+b=c+d → a=c) →
    (∀ u ∈ range (2*m), u ∉ S →
      ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, u < x ∧ x ≤ y ∧ y < z ∧ u+z=x+y) →
    ∃ x ∈ S, ∃ y ∈ S, 0 < x ∧ x ≤ y ∧ x+y ∈ S

def H2 : Prop := ∀ m : ℕ, 4 < m → Odd m → ∀ S : Finset ℕ, S ⊆ range (2*m) →
    m ∈ S → S.card*S.card-S.card ≤ 2*(2*m-1) →
    (∀ v ≤ 2*m, let k := (S.filter (v ≤ ·)).card
      2*m-v ≤ k+k.choose 2+k.choose 3) →
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a ≤ b → c ≤ d → a+b=c+d → a=c) →
    (∀ u ∈ range (2*m), u ∉ S →
      ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, u < x ∧ x ≤ y ∧ y < z ∧ u+z=x+y) →
    ∃ x ∈ S, ∃ y ∈ S, 0 < x ∧ x ≤ y ∧ x+y ∈ S

lemma necessary (h : type_of% @OMA.S_oeis_a133604.main) : H1 ∧ H2 := by
  constructor <;> intro m hm _ S bd mid _ _ uni cover
  all_goals
    apply (sum_obstruction (by omega : 0 < 2*m) uni cover).mp
    intro zero
    have mc := identify bd uni cover
    have hm' := (mc m (by omega) (by omega)).mp (by rwa [show 2*m-m=m by omega])
    have hd := (mc (2*m) (by omega) le_rfl).mp (by rwa [Nat.sub_self])
    have hh := h (2*m) ⟨hd,m,m,hm',hm',by omega⟩ ⟨m,hm',rfl⟩
    simp at hh
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a133604.main := by
  rintro a b _ ⟨hd,_⟩ ⟨m,hm,rfl⟩
  have pos := positive hm
  by_cases small : m ≤ 4
  · have ne : m ≠ 3 := fun h => not_three (h ▸ hm)
    simp
    omega
  obtain ⟨S,bd,uni,cover⟩ := build (2*m)
  have mc := identify bd uni cover
  have mid := (mc m pos (by omega)).mpr hm
  have zero := (mc (2*m) (by omega) le_rfl).mpr hd
  rw [show 2*m-m=m by omega] at mid
  rw [Nat.sub_self] at zero
  exfalso
  apply (sum_obstruction (by omega : 0 < 2*m) uni cover).mpr _ zero
  rcases Nat.even_or_odd m with e|o
  · exact a m (by omega) e S bd mid (packing bd uni) (fun v _ => capacity cover v) uni cover
  · exact b m (by omega) o S bd mid (packing bd uni) (fun v _ => capacity cover v) uni cover

end OMA.R_oeis_a133604_R2
