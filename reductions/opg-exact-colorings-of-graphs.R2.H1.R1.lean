import OMAReductions.R_opg_exact_colorings_of_graphs_R2
import Mathlib

/-!
For Erickson's exact-edge-coloring problem with m<c≤2m, build a finite
marked complete graph from a complete bipartite graph. All cross edges have
different colors. On each side, marked edges can either give separate colors
to chosen vertices or give one shared color to every vertex. The previous
step identifies marked patterns with colorings of the countable complete
graph (see its lemma avoid_iff_finite).

The two sides give an arithmetic exclusion test. In particular, writing
d=c-m, any a≥2 that does not divide d and satisfies a(d+1)≤c-1 gives a
counterexample to P(c,m). The remaining c for fixed d satisfy c≤(d+1)^2.
See Ranđelović, arXiv:2512.04233, Theorem 2, for the use of bipartite
rainbow graphs. @ordinarybob's parent-desk note #1154903 describes finite
searches with homogeneous classes and shared or private marked edges.
-/

open scoped Sym2
open Finset
open OMA.S_opg_exact_colorings_of_graphs
open OMA.R_opg_exact_colorings_of_graphs_R2
namespace OMA.R_opg_exact_colorings_of_graphs_R2_H1_R1

lemma pal_mem {V C : Type*} [DecidableEq V] [DecidableEq C] (edge : V → V → C)
    (d k : C) (U : Finset V) :
    k ∈ insert d (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => edge p.1 p.2) ↔
      k=d ∨ ∃ u∈U, ∃ v∈U, u≠v ∧ edge u v=k := by
  simp only [mem_insert,mem_image,mem_filter,mem_product,Prod.exists]
  aesop

lemma transfer {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    {c m : ℕ} (hn : Fintype.card V ≤ 2*c) (hc : Fintype.card C=c)
    (edge : Option V → Option V → C) (sym : ∀ i j, edge i j=edge j i)
    (valid :
      let pal := fun U : Finset (Option V) =>
        insert (edge none none) (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => edge p.1 p.2)
      pal univ=univ ∧ ∀ U, none∈U → (pal U).card≠m) :
    ∃ n ≤ 2*c, ∃ code : Sym2 (Option (Fin n)) → Fin c,
      let color := fun U : Finset (Option (Fin n)) => insert (code s(none,none))
        (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => code s(p.1,p.2))
      color univ=univ ∧ ∀ U, none∈U → (color U).card≠m := by
  classical
  let t := (Fintype.equivFin V).symm.optionCongr
  let f := Fintype.equivFinOfCardEq hc
  let code := Sym2.lift ⟨fun i j => f (edge (t i) (t j)), fun i j => congrArg f (sym _ _)⟩
  let pal := fun U : Finset (Option V) => insert (edge none none)
    (((U ×ˢ U).filter fun p => p.1≠p.2).image fun p => edge p.1 p.2)
  let pal' := fun U : Finset (Option (Fin (Fintype.card V))) => insert (code s(none,none))
    (((U ×ˢ U).filter fun p => p.1≠p.2).image fun p => code s(p.1,p.2))
  have tt : t none=none := rfl
  have co (U) : pal' U = (pal (U.image t)).image f := by
    ext k
    change k∈insert _ _ ↔ k∈(pal _).image f
    rw [pal_mem (fun u v => code s(u,v)),mem_image]
    simp only [pal,pal_mem,mem_image]
    change (k=f (edge none none) ∨ ∃ u∈U, ∃ v∈U, u≠v ∧ f (edge (t u) (t v))=k) ↔ _
    constructor
    · rintro (rfl|⟨u,hu,v,hv,hn,hk⟩)
      · exact ⟨_,Or.inl rfl,rfl⟩
      · exact ⟨_,Or.inr ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,t.injective.ne hn,rfl⟩,hk⟩
    · rintro ⟨k',h,rfl⟩
      rcases h with rfl|⟨u,⟨i,hi,rfl⟩,v,⟨j,hj,rfl⟩,hne,hk⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨i,hi,j,hj,fun e => hne (congrArg t e),congrArg f hk⟩
  change pal univ=univ ∧ ∀ U, none∈U → (pal U).card≠m at valid
  refine ⟨Fintype.card V,hn,code,?_,?_⟩
  · change pal' univ=univ
    rw [co,Finset.image_univ_equiv,valid.1,Finset.image_univ_equiv]
  · intro U hU
    change (pal' U).card ≠ m
    rw [co,card_image_of_injective _ f.injective]
    apply valid.2
    exact tt ▸ mem_image_of_mem t hU

theorem twoSides {a b r s c m : ℕ} (hn : a+b≤2*c) (hc : c=a*b+(r+s)+1)
    (left : Fin a → Option (Fin r)) (right : Fin b → Option (Fin s))
    (lf : (univ.image left).eraseNone=univ) (rf : (univ.image right).eraseNone=univ)
    (ok : ∀ (S : Finset (Fin a)) (T : Finset (Fin b)),
      S.card*T.card+((S.image left).eraseNone.card+(T.image right).eraseNone.card)+1 ≠ m) :
    ∃ n ≤ 2*c, ∃ code : Sym2 (Option (Fin n)) → Fin c,
      let color := fun U : Finset (Option (Fin n)) => insert (code s(none,none))
        (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => code s(p.1,p.2))
      color univ=univ ∧ ∀ U, none∈U → (color U).card≠m := by
  classical
  let leftColor (i : Fin a) : Option ((Fin a × Fin b) ⊕ (Fin r ⊕ Fin s)) :=
    (left i).map (fun z => .inr (.inl z))
  let rightColor (j : Fin b) : Option ((Fin a × Fin b) ⊕ (Fin r ⊕ Fin s)) :=
    (right j).map (fun z => .inr (.inr z))
  let edge : Option (Fin a ⊕ Fin b) → Option (Fin a ⊕ Fin b) →
      Option ((Fin a × Fin b) ⊕ (Fin r ⊕ Fin s))
    | some (.inl i),some (.inr j) => some (.inl (i,j))
    | some (.inr j),some (.inl i) => some (.inl (i,j))
    | none,some (.inl i) | some (.inl i),none => leftColor i
    | none,some (.inr j) | some (.inr j),none => rightColor j
    | _,_ => none
  have sym (i j) : edge i j=edge j i := by
    rcases i with _|(i|i) <;> rcases j with _|(j|j) <;> rfl
  apply transfer (V:=Fin a ⊕ Fin b) (by simpa using hn) (by simpa using hc.symm) edge sym
  let pal := fun U : Finset (Option (Fin a ⊕ Fin b)) =>
    insert (edge none none) (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => edge p.1 p.2)
  let L := fun U : Finset (Option (Fin a ⊕ Fin b)) => univ.filter fun i : Fin a => some (.inl i)∈U
  let R := fun U : Finset (Option (Fin a ⊕ Fin b)) => univ.filter fun j : Fin b => some (.inr j)∈U
  let G := fun U : Finset (Option (Fin a ⊕ Fin b)) => ((L U ×ˢ R U).disjSum
    (((L U).image left).eraseNone.disjSum (((R U).image right).eraseNone))).insertNone
  have colors (U : Finset (Option (Fin a ⊕ Fin b))) (hU : none∈U) : pal U = G U := by
    ext k
    change k∈insert _ _ ↔ k∈G U
    rw [pal_mem edge]
    constructor
    · rintro (rfl|⟨u,hu,v,hv,_,rfl⟩)
      · exact none_mem_insertNone
      · have sl (i : Fin a) (hi : some (.inl i : Fin a ⊕ Fin b)∈U) : leftColor i∈G U := by
          cases h : left i with
          | none => simpa only [leftColor,h,Option.map_none] using (none_mem_insertNone (s:=_))
          | some z =>
            simp only [leftColor,h,Option.map_some,G,some_mem_insertNone,inr_mem_disjSum,
              inl_mem_disjSum,mem_eraseNone,mem_image]
            exact ⟨i,by simpa [L] using hi,h⟩
        have sr (j : Fin b) (hj : some (.inr j : Fin a ⊕ Fin b)∈U) : rightColor j∈G U := by
          cases h : right j with
          | none => simpa only [rightColor,h,Option.map_none] using (none_mem_insertNone (s:=_))
          | some z =>
            simp only [rightColor,h,Option.map_some,G,some_mem_insertNone,inr_mem_disjSum,mem_eraseNone,mem_image]
            exact ⟨j,by simpa [R] using hj,h⟩
        have cross (i : Fin a) (j : Fin b) (hi : some (.inl i : Fin a ⊕ Fin b)∈U) (hj : some (.inr j : Fin a ⊕ Fin b)∈U) :
            some (Sum.inl (i,j))∈G U := by simp [G,L,R,hi,hj]
        rcases u with _|(i|j) <;> rcases v with _|(i'|j') <;>
          first | exact none_mem_insertNone | exact sl _ hu | exact sl _ hv | exact sr _ hu | exact sr _ hv
                | exact cross _ _ hu hv | exact cross _ _ hv hu
    · intro h
      rcases k with _|(⟨i,j⟩|(q|q))
      · exact Or.inl rfl
      · obtain ⟨hi,hj⟩ : some (.inl i : Fin a ⊕ Fin b)∈U ∧ some (.inr j : Fin a ⊕ Fin b)∈U := by
          simpa only [G,some_mem_insertNone,inl_mem_disjSum,mem_product,L,R,mem_filter,mem_univ,true_and] using h
        exact Or.inr ⟨_,hi,_,hj,by simp,rfl⟩
      · simp only [G,some_mem_insertNone,inr_mem_disjSum,inl_mem_disjSum,mem_eraseNone,
          mem_image,L,mem_filter,mem_univ,true_and] at h
        obtain ⟨i,hi,e⟩ := h
        exact Or.inr ⟨none,hU,_,hi,by simp,by simp [edge,leftColor,e]⟩
      · simp only [G,some_mem_insertNone,inr_mem_disjSum,mem_eraseNone,
          mem_image,R,mem_filter,mem_univ,true_and] at h
        obtain ⟨j,hj,e⟩ := h
        exact Or.inr ⟨none,hU,_,hj,by simp,by simp [edge,rightColor,e]⟩
  change pal univ=univ ∧ ∀ U, none∈U → (pal U).card≠m
  constructor
  · rw [colors _ (mem_univ _)]
    have l : L univ=univ := by simp [L]
    have rr : R univ=univ := by simp [R]
    change (((L univ ×ˢ R univ).disjSum _).insertNone)=univ
    simp [l,rr,lf,rf]
    ext v; rcases v with _|v <;> simp
  · intro U hU
    rw [colors U hU]
    simp only [G,card_insertNone,card_disjSum,card_product]
    exact ok _ _

/-- The extra colors on one side can be private to selected vertices, or a single
color shared by every vertex. Counts for the private case are hypergeometric bounds. -/
theorem sideLabels {d r : ℕ} (hr : r ≤ d) (all : Bool) (single : all=true → r=1) :
    ∃ f : Fin d → Option (Fin r),
      (univ.image f).eraseNone=univ ∧ ∀ S : Finset (Fin d),
        let i := S.card
        let u := (S.image f).eraseNone.card
        if all then u=(if i=0 then 0 else 1)
        else u ≤ i ∧ u ≤ r ∧ i+r ≤ d+u := by
  classical
  cases all with
  | true =>
    obtain rfl := single rfl
    let nz : NeZero d := ⟨by omega⟩
    refine ⟨fun _ => some 0,?_,?_⟩
    · ext j; simp only [mem_eraseNone,mem_image,mem_univ,true_and,iff_true]
      exact ⟨0,congrArg some (Subsingleton.elim _ _)⟩
    · intro S
      by_cases e : S=∅
      · subst S; simp
      · have h := Finset.nonempty_iff_ne_empty.mpr e
        have hi : (S.image fun _ => some (0:Fin 1))={some 0} := Finset.image_const h _
        have only : ({some (0:Fin 1)} : Finset (Option (Fin 1))).eraseNone={0} := by
          ext v; simp [mem_eraseNone]
        simp [hi,only,e]
  | false =>
    let f (j : Fin d) : Option (Fin r) := if h:j.val < r then some ⟨j.val,h⟩ else none
    have ee (S : Finset (Fin d)) : (S.image f).eraseNone=univ.filter (fun j : Fin r => Fin.castLE hr j ∈ S) := by
      ext j
      simp only [mem_eraseNone,mem_image,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨i,hi,e⟩
        by_cases h : i.val < r
        · simp only [f,dif_pos h,Option.some.injEq] at e
          have ci : Fin.castLE hr j=i := Fin.ext (congrArg Fin.val e).symm
          exact ci ▸ hi
        · simp [f,h] at e
      · intro hj
        refine ⟨Fin.castLE hr j,hj,?_⟩
        simp [f,j.isLt]
    have emb (A : Finset (Fin r)) (B : Finset (Fin d))
        (incl : ∀ j∈A, Fin.castLE hr j∈B) : A.card ≤ B.card := by
      have inj : Function.Injective (Fin.castLE hr) := fun i j h => Fin.ext (congrArg (fun t : Fin d => t.val) h)
      rw [← Finset.card_image_of_injective A inj]
      apply card_le_card
      rintro z hz; obtain ⟨v,hv,rfl⟩ := mem_image.mp hz; exact incl _ hv
    refine ⟨f,?_,?_⟩
    · rw [ee]; simp
    · intro S
      simp only [Bool.false_eq_true,if_false]
      let K := (S.image f).eraseNone
      have keep : K.card ≤ S.card := by
        apply emb; intro z h; simpa [K,ee] using h
      have drop : Kᶜ.card ≤ Sᶜ.card := by
        apply emb; intro z h; simpa [K,ee] using h
      have kr : K.card ≤ r := by simpa using K.card_le_univ
      have ktotal := Finset.card_add_card_compl K
      have stotal := Finset.card_add_card_compl S
      simp only [Fintype.card_fin] at ktotal stotal
      exact ⟨keep,kr,by dsimp only [K] at *; omega⟩

theorem required {c m : ℕ} (hp : P c m) :
  let possible := fun (q : Bool) (n k i u : ℕ) =>
    if q then u = (if i=0 then 0 else 1) else u ≤ i ∧ u ≤ k ∧ i+k ≤ n+u
  ∀ (a b r s : ℕ) (qa qb : Bool), 0 < a → 0 < b → r ≤ a → s ≤ b →
    c = a*b+(r+s)+1 → (qa=true → r=1) → (qb=true → s=1) →
    ∃ i ≤ a, ∃ j ≤ b, ∃ u v : ℕ, possible qa a r i u ∧ possible qb b s j v ∧
      i*j+(u+v)+1=m := by
  classical
  intro possible a b r s qa qb ha hb hra hsb hc sa sb
  obtain ⟨f,hf,of⟩ := sideLabels hra qa sa
  obtain ⟨g,hg,og⟩ := sideLabels hsb qb sb
  by_contra miss
  apply (avoid_iff_finite.mpr (twoSides (a:=a) (b:=b) (r:=r) (s:=s) ?_ hc f g hf hg ?_)) hp
  · have h1 := Nat.mul_le_mul_left a hb
    have h2 := Nat.mul_le_mul_right b ha
    simp only [Nat.mul_one,Nat.one_mul] at h1 h2
    omega
  · intro S T eqm
    apply miss
    refine ⟨S.card,by simpa using S.card_le_univ,T.card,by simpa using T.card_le_univ,
      _,_,of S,og T,eqm⟩

/-- A forced divisibility condition on any remaining pair. -/
theorem gap_divides {c m a : ℕ} (hp : P c m) (lt : m<c) (ha : 2 ≤ a)
    (fits : a*(c-m+1) ≤ c-1) : a ∣ c-m := by
  let b := (c-1)/a
  let r := (c-1)%a
  have apos : 0 < a := by omega
  have bg : c-m < b := by
    change c-m+1 ≤ (c-1)/a
    apply (Nat.le_div_iff_mul_le apos).mpr
    simpa [mul_comm] using fits
  have rs : r < a := Nat.mod_lt _ apos
  have size : c=a*b+(r+0)+1 := by
    have h := Nat.mod_add_div (c-1) a
    dsimp only [b,r]; omega
  obtain ⟨i,ia,j,jb,u,v,uh,vh,hit⟩ :=
    required hp a b r 0 false false apos (by omega) rs.le (by omega) size (by simp) (by simp)
  simp only [Bool.false_eq_true,if_false] at uh vh
  have uv : v=0 := by omega
  have full : i=a := by
    by_contra ne
    have x := Nat.mul_le_mul_right b (show i+1 ≤ a by omega)
    rw [Nat.add_mul,Nat.one_mul] at x
    have y := Nat.mul_le_mul_left i jb
    omega
  subst i
  have ur : u=r := by omega
  refine ⟨b-j,?_⟩
  rw [Nat.mul_sub]; omega

theorem square_bound {c m : ℕ} (hp : P c m) (hm : m<c) :
    c ≤ (c-m+1)^2 := by
  by_contra! large
  have test := gap_divides (a:=c-m+1) hp hm (by omega) (by rw [←pow_two]; omega)
  have := Nat.le_of_dvd (show 0 < c-m by omega) test
  omega

/-- Three boundary lines, after eliminating every marked bipartite coloring tested below. -/
def H1 : Prop := ∀ c m : ℕ, 10 < c → 3 ≤ m → m < c → c ≤ 2*m → 2*m ≤ c+2 →
  (let possible := fun (q : Bool) (n k i u : ℕ) =>
    if q then u = (if i=0 then 0 else 1) else u ≤ i ∧ u ≤ k ∧ i+k ≤ n+u
   ∀ (a b r s : ℕ) (qa qb : Bool), 0 < a → 0 < b → r ≤ a → s ≤ b →
    c = a*b+(r+s)+1 → (qa=true → r=1) → (qb=true → s=1) →
    ∃ i ≤ a, ∃ j ≤ b, ∃ u v : ℕ, possible qa a r i u ∧ possible qb b s j v ∧
      i*j+(u+v)+1=m) → ¬ OMA.S_opg_exact_colorings_of_graphs.P c m

/-- Interior pairs have even gap, are bounded for each fixed gap, and that gap
is divisible by every a whose a by (gap+1) rectangle fits in c-1 colors.
Only pairs surviving all the two-side arithmetic tests enter this step. -/
def H2 : Prop := ∀ c m : ℕ, 10 < c → 3 ≤ m → m < c → c+2 < 2*m →
  2 ∣ (c-m) → c ≤ (c-m+1)^2 →
  (∀ a : ℕ, 2 ≤ a → a*(c-m+1) ≤ c-1 → a ∣ (c-m)) →
  (let possible := fun (q : Bool) (n k i u : ℕ) =>
    if q then u = (if i=0 then 0 else 1) else u ≤ i ∧ u ≤ k ∧ i+k ≤ n+u
   ∀ (a b r s : ℕ) (qa qb : Bool), 0 < a → 0 < b → r ≤ a → s ≤ b →
    c = a*b+(r+s)+1 → (qa=true → r=1) → (qb=true → s=1) →
    ∃ i ≤ a, ∃ j ≤ b, ∃ u v : ℕ, possible qa a r i u ∧ possible qb b s j v ∧
      i*j+(u+v)+1=m) → ¬ OMA.S_opg_exact_colorings_of_graphs.P c m

theorem main : H1 → H2 → OMA.R_opg_exact_colorings_of_graphs_R2.H1 := by
  intro boundary interior c m hc hm lt near
  apply OMA.R_opg_exact_colorings_of_graphs_R2.avoid_iff_finite.mp
  intro hp
  have numeric := required hp
  by_cases mid : 2*m ≤ c+2
  · exact boundary c m hc hm lt near mid numeric hp
  · have even : 2 ∣ c-m := gap_divides hp lt (by decide) (by omega)
    exact interior c m hc hm lt (by omega) even (square_bound hp lt)
      (fun _ ka fits => gap_divides hp lt ka fits) numeric hp

end OMA.R_opg_exact_colorings_of_graphs_R2_H1_R1
