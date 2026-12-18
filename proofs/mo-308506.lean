import OMAStatements.S_mo_308506
import Mathlib
namespace OMA.S_mo_308506
private lemma posT (t : Tree) : 0 < t.size := by cases t <;> simp [Tree.size]
private lemma posF (f : Forest) : 0 < f.size := by cases f <;> simp [Forest.size] <;> first | apply posT | have := posT ‹Tree›; omega
private lemma joinMem {X} {xs ys} {mk : Forest → Tree → X} {m z} : z ∈ joinShapes xs ys mk m ↔ ∃ i ≤ m, ∃ f ∈ xs i, ∃ t ∈ ys (m-i), mk f t = z := by simp [joinShapes]
private lemma cacheOk (n : ℕ) : ∀ j, (∀ t, t ∈ (shapeBucket (shapeCache n) j).1 ↔ t.size = j ∧ j ≤ n) ∧ (∀ f, f ∈ (shapeBucket (shapeCache n) j).2 ↔ f.size = j ∧ j ≤ n) := by
  induction n with
  | zero => intro j; constructor <;> intro a <;> simp [shapeCache, shapeBucket] <;> first | have := posT a; omega | have := posF a; omega
  | succ n ih =>
    intro j
    have tt := fun j => (ih j).1
    have ff := fun j => (ih j).2
    by_cases hj : j = n+1
    · subst j
      simp only [shapeCache,shapeBucket,List.lookup_cons_self,Option.getD_some,le_refl,and_true]
      have ht (t : Tree) : t ∈ (nextShapes (shapeCache n) n).1 ↔ t.size = n+1 := by
        cases t with
        | leaf => by_cases h : n = 0 <;> simp [nextShapes,h,joinMem,Tree.size] <;> omega
        | node f t =>
          have h : Tree.node f t ∉ (if n = 0 then [Tree.leaf] else []) := by split <;> simp
          simp [nextShapes,joinMem,h,tt,ff,Tree.size]; omega
      constructor
      · exact ht
      · intro f
        change f ∈ ((nextShapes (shapeCache n) n).1.map Forest.single ++ joinShapes _ _ Forest.snoc _) ↔ _
        cases f with
        | single t => simp [joinMem,Forest.size,ht]
        | snoc f t => simp [joinMem,tt,ff,Forest.size]; have := posF f; have := posT t; omega
    · have he : shapeBucket (shapeCache (n+1)) j = shapeBucket (shapeCache n) j := by simp only [shapeBucket,shapeCache,List.lookup_cons,beq_eq_false_iff_ne.mpr hj]
      rw [he, show (j ≤ n+1) = (j ≤ n) by apply propext; omega]; exact ih j
private def paths (a : ℕ → ℕ → Bool) : ℕ → Finset ℕ → ℕ → Finset (List ℕ)
  | 0, _, x => if a x 0 then {[]} else ∅
  | k+1,s,x => s.biUnion fun y => if a x y then (paths a k (s.erase y) y).image (List.cons y) else ∅
private lemma pathsCard (a) (k) (s x) : (paths a k s x).card = walkRec a k s x := by
  induction k generalizing s x with
  | zero => simp [paths,walkRec]; split <;> simp
  | succ k ih =>
    rw [paths,walkRec,Finset.card_biUnion]
    · apply Finset.sum_congr rfl; intro i hi; by_cases h : a x i = true <;> simp [h,Finset.card_image_of_injective _ (show Function.Injective (List.cons i) from fun _ _ h => (List.cons.inj h).2),ih]
    · intro i hi j hj hij; apply Finset.disjoint_left.mpr; intro l hl hr; by_cases h : a x i = true <;> by_cases g : a x j = true <;> simp [h,g] at hl hr <;> grind
private lemma pathsMem (a) (k) (s x l) (hk : s.card = k) : l ∈ paths a k s x ↔ l.Nodup ∧ l.toFinset = s ∧ pathOK a x l := by
  induction k generalizing s x l with
  | zero => have := Finset.card_eq_zero.mp hk; subst s; cases l <;> simp [paths,pathOK] <;> split <;> simp_all
  | succ k ih =>
    cases l with
    | nil => simp [paths,pathOK]; constructor
             · rintro ⟨y,hy,h⟩; split at h <;> simp at h
             · rintro ⟨rfl,h⟩; simp at hk
    | cons y l =>
      simp only [paths,Finset.mem_biUnion,List.nodup_cons,List.toFinset_cons,pathOK]
      constructor
      · rintro ⟨z,hz,h⟩; split at h <;> simp_all only [Finset.notMem_empty,Finset.mem_image,List.cons.injEq]; obtain ⟨_,h, rfl,rfl⟩ := h
        obtain ⟨hn,he,hh⟩ := (ih _ _ _ (by rw [Finset.card_erase_of_mem hz]; omega)).mp h
        refine ⟨⟨?_,hn⟩,by rw [he,Finset.insert_erase hz],by assumption,hh⟩
        intro hm; have hm' := List.mem_toFinset.mpr hm; rw [he] at hm'; simp at hm'
      · rintro ⟨⟨hy,hn⟩,rfl,ha,hh⟩; refine ⟨y,by simp,?_⟩
        have hyt : y ∉ l.toFinset := by simpa using hy
        simp only [ha,if_true,Finset.mem_image,List.cons.injEq,true_and,exists_eq_right,Finset.erase_insert hyt]
        rw [Finset.card_insert_of_notMem hyt] at hk
        have := (ih l.toFinset y l (by omega)).mpr ⟨hn,rfl,hh⟩
        simpa using this
private lemma okChain (a) (x) (l : List ℕ) : pathOK a x l ↔ (x :: (l ++ [0])).IsChain (fun u v => a u v = true) := by
  induction l generalizing x with
  | nil => simp [pathOK,List.isChain_cons_cons]
  | cons y l ih => simp [pathOK,List.isChain_cons_cons,ih]
private lemma revOK (t) (l : List ℕ) (h : pathOK (adjacent t) 0 l) : pathOK (adjacent t) 0 l.reverse := by
  rw [okChain] at *
  have hs : (fun u v => adjacent t v u = true) = (fun u v => adjacent t u v = true) := by funext u v; simp [adjacent,ne_comm,or_comm]
  have hr : (0 :: (l ++ [0])).reverse.IsChain (fun u v => adjacent t u v = true) := List.isChain_reverse.mpr (by rw [hs]; exact h)
  simpa using hr
private lemma flipForward (l : List ℕ) (h : l.Nodup) (hl : 2 ≤ l.length) : forward l.reverse ↔ ¬forward l := by
  simp only [forward,List.head?_reverse,List.getLast?_reverse]
  cases l with
  | nil => simp at hl
  | cons x xs =>
    cases xs with
    | nil => simp at hl
    | cons y ys =>
      have hn := (List.nodup_cons.mp h).1
      have hm := List.getLast_mem (l := y::ys) (by simp)
      simp only [List.head?_cons,List.getLast?_cons_cons,List.getLast?_eq_getLast (l := y::ys) (by simp),Option.getD_some]; grind
private lemma cycleCard (t : Tree) (ht : 2 ≤ t.size) : Nat.card (HamiltonCycles t) = graphDP t := by
  classical
  let s := otherVertices t
  let p := paths (adjacent t) s.card s 0
  have hc : s.card = t.size := by simp [s,otherVertices,Finset.card_image_of_injective _ Nat.succ_injective]
  have hp (l) : l ∈ p ↔ l.Nodup ∧ l.toFinset = s ∧ pathOK (adjacent t) 0 l := pathsMem _ _ _ _ _ rfl
  have rev (l) (h : l ∈ p) : l.reverse ∈ p ∧ (forward l.reverse ↔ ¬forward l) := by
    obtain ⟨hn,he,hh⟩ := (hp l).mp h
    constructor
    · apply (hp _).mpr; exact ⟨by simpa using hn,by simpa using he,revOK _ _ hh⟩
    · apply flipForward _ hn; rw [← List.toFinset_card_of_nodup hn,he,hc]; exact ht
  let q := p.filter forward
  have eqc : Nat.card (HamiltonCycles t) = q.card := by
    rw [← Nat.card_eq_finsetCard]; apply Nat.card_congr
    exact { toFun := fun o => ⟨o.1.1,Finset.mem_filter.mpr ⟨(hp _).mpr o.1.2,o.2⟩⟩, invFun := fun l => ⟨⟨l.1,(hp _).mp (Finset.mem_filter.mp l.2).1⟩,(Finset.mem_filter.mp l.2).2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have bij : q.card = (p.filter fun l => ¬forward l).card := by
    refine Finset.card_bij' (s := q) (t := p.filter fun l => ¬forward l) (fun l _ => l.reverse) (fun l _ => l.reverse) ?_ ?_ (by intros; simp) (by intros; simp)
    · intro l h; obtain ⟨h,g⟩ := Finset.mem_filter.mp h; obtain ⟨u,v⟩ := rev l h; simp only [Finset.mem_filter]; exact ⟨u,fun w => v.mp w g⟩
    · intro l h; obtain ⟨h,g⟩ := Finset.mem_filter.mp h; obtain ⟨u,v⟩ := rev l h; exact Finset.mem_filter.mpr ⟨u,v.mpr g⟩

  have sum : q.card + (p.filter fun l => ¬forward l).card = p.card := Finset.card_filter_add_card_filter_not _
  have pc : p.card = walkDP (adjacent t) s 0 := pathsCard _ _ _ _
  change Nat.card (HamiltonCycles t) = walkDP (adjacent t) s 0 / 2
  omega
private lemma bestSpec (v seed) (ts : List Tree) : (bestShape v seed ts = seed ∨ bestShape v seed ts ∈ ts) ∧ ∀ t ∈ ts, v t ≤ v (bestShape v seed ts) := by
  induction ts with
  | nil => simp [bestShape]
  | cons a ts ih => simp only [bestShape,List.mem_cons]; split <;> grind
end OMA.S_mo_308506
open OMA.S_mo_308506
theorem OMA.solution : type_of% @OMA.S_mo_308506.main := by
  intro n hn
  have hf (k) : (leafForest k).size = k+1 := by induction k with | zero => rfl | succ k ih => simp [leafForest,Forest.size,Tree.size,ih]
  have hw : (wheel n).size + 1 = n := by simp [wheel,Tree.size,hf]; omega
  have hc (t) : t ∈ fastCandidates (n-1) ↔ t.size = n-1 := by simpa [fastCandidates] using (cacheOk (n-1) (n-1)).1 t
  have hb := bestSpec graphDP (wheel n) (fastCandidates (n-1))
  have hs : (extremizer n).size+1=n := by
    rcases hb.1 with h|h
    · simpa [extremizer,h] using hw
    · have := (hc _).mp h; unfold extremizer; omega
  refine ⟨hs,cycleCard _ (by omega),?_⟩
  intro t ht; rw [cycleCard t (by omega)]; exact hb.2 t ((hc t).mpr (by omega))
