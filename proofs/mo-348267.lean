import OMAStatements.S_mo_348267
import Mathlib

-- Problem: mo-348267
-- Upstream: https://mathoverflow.net/questions/348267
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_348267
namespace OMA.Aux_mo_348267
lemma ls (l : List ℕ) : listSum l = l.sum := by
  induction l <;> simp_all [listSum]

lemma maxTail (x : ℕ) (l : List ℕ) (h : IsPartition (x::l)) :
    listMax l ≤ x ∧ IsPartition l := by
  induction l generalizing x with
  | nil => simp [listMax, IsPartition]
  | cons y ys ih =>
    rw [IsPartition] at h
    exact ⟨max_le h.1 ((ih y h.2.2).1.trans h.1), h.2.2⟩

def col (l : List ℕ) (j : ℕ) := l.countP (fun x => j+1 ≤ x)
lemma colZero (l : List ℕ) (j : ℕ) (h : listMax l ≤ j) : col l j = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [listMax, max_le_iff] at h
    unfold col at *
    rw [List.countP_cons, ih h.2, if_neg (by simp; omega), zero_add]

def tri (x : ℕ) := x * (x-1) / 2
lemma triSucc (x : ℕ) : tri (x+1) = tri x + x := by
  unfold tri
  have e : (x+1)*(x+1-1) = x*(x-1)+2*x := by
    cases x <;> simp
    ring
  omega

lemma cols (l : List ℕ) (m : ℕ) (h : IsPartition l) (hm : listMax l ≤ m) (i : ℕ) :
    (∑ j ∈ Finset.range m, (tri (col l j) + i * col l j)) = aGLAux i l := by
  induction l generalizing i with
  | nil => simp [col, tri, aGLAux]
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := maxTail x xs h
    rw [listMax, max_le_iff] at hm
    rw [aGLAux, ← ih ht hm.2, show i*x = ∑ j ∈ Finset.range m, (if j < x then i else 0) by
      rw [← Finset.sum_filter, show (Finset.range m).filter (· < x) = Finset.range x by
        ext; simp; omega]
      simp [mul_comm], ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have e : col (x::xs) j = col xs j + if j < x then 1 else 0 := by
      simp only [col, List.countP_cons, decide_eq_true_eq, Nat.lt_iff_add_one_le]
    rw [e]
    split
    · rw [triSucc]; ring
    · rw [colZero xs j (by omega)]; simp

lemma dimension (l : List ℕ) (h : IsPartition l) : dimBGL l = aGL l := by
  have e (m : ℕ) : ((partConjAux l m).map tri).sum = ∑ j ∈ Finset.range m, tri (col l j) := by
    induction m with
    | zero => rfl
    | succ m ih => simp [partConjAux, Finset.sum_range_succ, ih, col]
  unfold dimBGL partConj aGL
  rw [ls]
  change ((partConjAux l (listMax l)).map tri).sum = _
  simpa only [zero_mul, add_zero, ← e] using cols l (listMax l) h le_rfl 0

lemma plus (l r : List ℕ) (i : ℕ) :
    listSum (partAdd l r) = listSum l + listSum r ∧
    aGLAux i (partAdd l r) = aGLAux i l + aGLAux i r := by
  induction l generalizing i r with
  | nil => simp [partAdd, listSum, aGLAux]
  | cons x xs ih =>
    cases r with
    | nil => simp [partAdd, listSum, aGLAux]
    | cons y ys =>
      obtain ⟨a,b⟩ := ih ys (i+1)
      simp only [partAdd, listSum, aGLAux, a,b, mul_add]
      omega

lemma scale (l : List ℕ) (d i : ℕ) :
    listSum (partScale d l) = d * listSum l ∧
    aGLAux i (partScale d l) = d * aGLAux i l := by
  unfold partScale
  induction l generalizing i with
  | nil => simp [listSum, aGLAux]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := ih (i+1)
    simp only [List.map_cons, listSum, aGLAux, a,b]
    constructor <;> ring

lemma params (P : GLParam) :
    listSum (glUnipSupport P) = paramRank P ∧ aGL (glUnipSupport P) = paramUnipA P := by
  induction P with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    obtain ⟨d,l⟩ := p
    obtain ⟨a,b⟩ := plus (partScale d l) (glUnipSupport ps) 0
    obtain ⟨c,e⟩ := scale l d 0
    unfold aGL at ih ⊢
    rw [glUnipSupport, paramRank, paramUnipA, a,b,c,e,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

lemma degree (n q : ℕ) (hq : 1 ≤ q) (ho : q % 2 = 1) :
    2 * (q ^ n - 1) * ((q ^ n + 1) / 2) = q ^ (2 * n) - 1 ∧
    2 * (q ^ n + 1) * ((q ^ n - 1) / 2) = q ^ (2 * n) - 1 := by
  have a : Odd (q^n) := (Nat.odd_iff.mpr ho).pow
  have b := Nat.odd_iff.mp a
  have c : 0 < q^n := pow_pos (by omega) _
  rw [mul_comm 2 n, pow_mul, sq]
  generalize q^n = x at *
  have e : (x-1)*(x+1) = x*x-1 := by
    cases x with
    | zero => omega
    | succ y =>
      rw [Nat.add_sub_cancel]
      have : (y+1)*(y+1) = y*(y+1+1)+1 := by ring
      omega
  rw [mul_comm 2 (x-1), mul_assoc, show 2*((x+1)/2) = x+1 by omega,
      mul_comm 2 (x+1), mul_assoc, show 2*((x-1)/2) = x-1 by omega, mul_comm (x+1) (x-1), e]
  exact ⟨rfl,rfl⟩
lemma ins (x : ℕ) (l : List ℕ) : insertAsc x l = List.orderedInsert (· ≤ ·) x l := by
  induction l <;> simp_all [insertAsc, List.orderedInsert]
lemma sorted (l : List ℕ) : sortAsc l = List.insertionSort (· ≤ ·) l := by
  induction l <;> simp_all [sortAsc, List.insertionSort, ins]
lemma perm (l : List ℕ) : (sortAsc l).Perm l := by
  rw [sorted]
  exact List.perm_insertionSort _ _
lemma ordered (l : List ℕ) : (sortAsc l).Pairwise (· ≤ ·) := by
  rw [sorted]
  exact List.pairwise_insertionSort _ _

lemma pairs {l r : List ℕ} (p : l.Perm r) : pairMinSum l = pairMinSum r := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    simp only [pairMinSum, ls, ih, (p.map (min x)).sum_eq]
  | swap x y l =>
    simp only [pairMinSum, listSum, List.map_cons, min_comm x y]
    omega
  | trans _ _ a b => exact a.trans b

lemma incSum (l : List ℕ) : listSum (l.map (·+1)) = listSum l + l.length := by
  induction l <;> simp_all [listSum]
  omega
lemma incPairs (l : List ℕ) :
    2 * pairMinSum (l.map (·+1)) + l.length = 2 * pairMinSum l + l.length*l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have e : (xs.map (·+1)).map (min (x+1)) = (xs.map (fun y => min x y)).map (·+1) := by
      simp [Function.comp_def, min_add_add_right]
    simp only [List.map_cons, pairMinSum, e, incSum, List.length_map, List.length_cons,
      Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
lemma zeroPairs (l : List ℕ) : pairMinSum (0::l) = pairMinSum l := by
  have e : listSum (l.map (min 0)) = 0 := by
    induction l <;> simp_all [listSum]
  simp only [pairMinSum, e, zero_add]

lemma strict (l : List ℕ) : IsStrictInc l ↔ l.Pairwise (· < ·) := by
  induction l with
  | nil => simp [IsStrictInc]
  | cons x xs ih =>
    cases xs with
    | nil => simp [IsStrictInc]
    | cons y ys =>
      rw [IsStrictInc, ih, List.pairwise_cons (a := x)]
      constructor
      · rintro ⟨a,b⟩
        refine ⟨?_,b⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact a
        · exact lt_trans a (List.pairwise_cons.mp b |>.1 z hz)
      · exact fun h => ⟨h.1 y (by simp), h.2⟩

lemma shiftStrict (l : List ℕ) (h : IsStrictInc l) : IsStrictInc (0 :: l.map (·+1)) := by
  rw [strict] at *
  simp [List.pairwise_map, h]

lemma shift (S : SymB) (v : IsValidSymB S) :
    IsValidSymB (symShift S) ∧ symRank (symShift S) = symRank S ∧
    symA (symShift S) = symA S := by
  obtain ⟨a,b,c,d⟩ := v
  let k := (S.top.length + S.bot.length - 1)/2
  have t : S.top.length + S.bot.length = 2*k+1 := by unfold k; omega
  have u : (S.top.length+1+(S.bot.length+1)-1)/2 = k+1 := by omega
  refine ⟨⟨shiftStrict _ a,shiftStrict _ b,?_⟩,?_,?_⟩
  · simp only [symShift,List.length_cons,List.length_map]; omega
  · simp only [symRank,symShift,List.length_cons,List.length_map,u,listSum,incSum]
    change _ = _ - k*k
    rw [show (k+1)*(k+1) = k*k+2*k+1 by ring]
    omega
  · have e := incPairs (S.top ++ S.bot)
    rw [List.length_append, t, List.map_append] at e
    have p : ((symShift S).top ++ (symShift S).bot).Perm
        (0 :: 0 :: (S.top.map (·+1) ++ S.bot.map (·+1))) :=
      List.Perm.cons _ List.perm_middle
    unfold symA
    simp only [pairs (perm _), pairs p, zeroPairs]
    simp only [symShift,List.length_cons,List.length_map,u,basePairMinSum]
    change _ = _ - basePairMinSum k
    rw [show (2*k+1)*(2*k+1) = 2*(k*(2*k+1))+(2*k+1) by ring] at e
    omega
lemma ev (l : List ℕ) (h : l.Pairwise (· ≤ ·)) (c : ∀ x, l.count x ≤ 2) :
    IsStrictInc (evenElems l) := by
  induction l using evenElems.induct with
  | case1 => trivial
  | case2 x => trivial
  | case3 x y l ih =>
    have t := (List.pairwise_cons.mp h).2
    have q := ih (List.pairwise_cons.mp t).2 (by
      intro z
      specialize c z
      simp only [List.count_cons] at c
      omega)
    rw [evenElems]
    cases l with
    | nil => trivial
    | cons z zs =>
      have a : x ≤ y := (List.pairwise_cons.mp h).1 _ (by simp)
      have b : y ≤ z := (List.pairwise_cons.mp t).1 _ (by simp)
      have d : x < z := by
        by_contra hn
        have : y = x := by omega
        subst y
        have : z = x := by omega
        subst z
        specialize c x
        simp only [List.count_cons, beq_self_eq_true, if_true] at c
        omega
      cases zs <;> exact ⟨d,q⟩

lemma weave (l : List ℕ) (h : l.Pairwise (· ≤ ·)) (o : l.length % 2 = 1) :
    (evenElems l).length = (oddElems l).length + 1 ∧
    IsInterleaved (evenElems l) (oddElems l) ∧
    (evenElems l ++ oddElems l).Perm l := by
  induction l using evenElems.induct with
  | case1 => simp at o
  | case2 x => exact ⟨rfl, trivial, List.Perm.refl _⟩
  | case3 x y l ih =>
    have t := (List.pairwise_cons.mp h).2
    obtain ⟨a,b,c⟩ := ih (List.pairwise_cons.mp t).2 (by simp at o; omega)
    simp only [evenElems, oddElems, List.length_cons, List.cons_append]
    refine ⟨by omega, ?_, List.Perm.cons _ (List.perm_middle.trans (List.Perm.cons _ c))⟩
    cases l with
    | nil => simp at o
    | cons z zs =>
      have u : x ≤ y := (List.pairwise_cons.mp h).1 _ (by simp)
      have v : y ≤ z := (List.pairwise_cons.mp t).1 _ (by simp)
      cases zs <;> exact ⟨u,v,b⟩

lemma family (S T : SymB) (p : (S.top ++ S.bot).Perm (T.top ++ T.bot)) :
    SameFamily S T ∧ symRank T = symRank S ∧ symA T = symA S := by
  have e : SameFamily S T := List.Perm.eq_of_pairwise
    (fun _ _ _ _ => le_antisymm) (ordered _) (ordered _)
    ((perm _).trans (p.trans (perm _).symm))
  have a := p.length_eq
  have b := p.sum_eq
  simp only [List.length_append, List.sum_append] at a b
  refine ⟨e,?_,?_⟩
  · simp only [symRank,ls,a,b]
  · unfold SameFamily at e
    simp only [symA,a,e]

lemma sameA (S T : SymB) (e : SameFamily S T) : symA S = symA T := by
  unfold SameFamily at e
  exact (family S T ((perm _).symm.trans (e ▸ perm (T.top ++ T.bot)))).2.2.symm

lemma special (S : SymB) (v : IsValidSymB S) :
    IsSpecialSymB (specializeSym S) ∧ SameFamily S (specializeSym S) ∧
    symRank (specializeSym S) = symRank S ∧ symA (specializeSym S) = symA S := by
  obtain ⟨a,b,c,d⟩ := v
  let l := sortAsc (S.top ++ S.bot)
  have p : l.Perm (S.top ++ S.bot) := perm _
  have h : l.Pairwise (· ≤ ·) := ordered _
  have ct (x : ℕ) : l.count x ≤ 2 := by
    rw [p.count_eq, List.count_append]
    exact Nat.add_le_add (List.nodup_iff_count_le_one.mp ((strict _).mp a).nodup x)
      (List.nodup_iff_count_le_one.mp ((strict _).mp b).nodup x)
  obtain ⟨u,w,r⟩ := weave l h (by rw [p.length_eq, List.length_append]; omega)
  have od : IsStrictInc (oddElems l) := by
    have e : oddElems l = evenElems l.tail := by
      clear p h ct u w r
      generalize l = m
      induction m using oddElems.induct <;> simp_all [oddElems, evenElems]
      rename_i x y rest ih
      cases rest <;> rfl
    rw [e]
    apply ev _ h.tail
    intro x
    specialize ct x
    generalize l = m at ct ⊢
    cases m <;> simp only [List.tail_cons,List.count_cons,List.tail_nil] at * <;> omega
  refine ⟨⟨⟨ev l h ct,od,?_⟩,u,w⟩,family _ _ (r.trans p).symm⟩
  change (oddElems l).length < (evenElems l).length ∧
    ((evenElems l).length - (oddElems l).length) % 2 = 1
  omega
lemma fs {n} (f : Fin n → ℤ) : finSum n f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, ← ih]
    exact Fin.foldl_succ_last _ _

variable {n : ℕ}
def L (i : Fin n) : Fin (2*n) := ⟨i, by omega⟩
def R (i : Fin n) : Fin (2*n) := ⟨n+i.val, by omega⟩
lemma blocks {A B : Mat (2*n)}
    (a : ∀ i j : Fin n, A (L i) (L j) = B (L i) (L j))
    (b : ∀ i j : Fin n, A (L i) (R j) = B (L i) (R j))
    (c : ∀ i j : Fin n, A (R i) (L j) = B (R i) (L j))
    (d : ∀ i j : Fin n, A (R i) (R j) = B (R i) (R j)) : matEq A B := by
  have e (i : Fin (2*n)) : (∃ j : Fin n, i = L j) ∨ ∃ j : Fin n, i = R j := by
    by_cases h : i.val < n
    · exact .inl ⟨⟨_,h⟩, rfl⟩
    · exact .inr ⟨⟨i.val-n, by omega⟩, Fin.ext (by simp [R]; omega)⟩
  intro i j
  rcases e i with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;> rcases e j with ⟨j,rfl⟩ | ⟨j,rfl⟩ <;> solve_by_elim

lemma mm (A B : Mat (2*n)) (i j) : matMul A B i j =
    (∑ k : Fin n, A i (L k) * B (L k) j) + ∑ k : Fin n, A i (R k) * B (R k) j := by
  unfold matMul
  rw [fs]
  let f := fun k : Fin (2*n) => A i k * B k j
  rw [← Equiv.sum_comp (finCongr (show n+n = 2*n by omega)) f, Fin.sum_univ_add]
  rfl
lemma uLL (B : Mat n) (i j : Fin n) :
    siegelUnip B (L i) (L j) = (if i = j then 1 else 0) := by
  simp [siegelUnip, L, Fin.ext_iff, i.isLt]
  split_ifs <;> omega
lemma uLR (B : Mat n) (i j : Fin n) :
    siegelUnip B (L i) (R j) = B i j := by
  simp [siegelUnip, L, R, Fin.ext_iff, i.isLt]
  omega
lemma uRL (B : Mat n) (i j : Fin n) :
    siegelUnip B (R i) (L j) = 0 := by
  simp [siegelUnip, L, R, Fin.ext_iff]
  omega
lemma uRR (B : Mat n) (i j : Fin n) :
    siegelUnip B (R i) (R j) = (if i = j then 1 else 0) := by
  simp [siegelUnip, R, Fin.ext_iff]
lemma gLL (A B : Mat n) (i j : Fin n) :
    siegelLevi A B (L i) (L j) = A i j := by
  simp [siegelLevi, L, i.isLt, j.isLt]
lemma gLR (A B : Mat n) (i j : Fin n) :
    siegelLevi A B (L i) (R j) = 0 := by
  simp [siegelLevi, L, R, i.isLt]
lemma gRL (A B : Mat n) (i j : Fin n) :
    siegelLevi A B (R i) (L j) = 0 := by
  simp [siegelLevi, L, R, j.isLt]
lemma gRR (A B : Mat n) (i j : Fin n) :
    siegelLevi A B (R i) (R j) = B j i := by
  simp [siegelLevi, R]
lemma jLL  (i j : Fin n) :
    sympForm n (L i) (L j) = 0 := by
  simp [sympForm, L, i.isLt, j.isLt]
  omega
lemma jLR  (i j : Fin n) :
    sympForm n (L i) (R j) = (if i = j then 1 else 0) := by
  simp [sympForm, L, R, Fin.ext_iff, i.isLt]
  omega
lemma jRL  (i j : Fin n) :
    sympForm n (R i) (L j) = -(if i = j then 1 else 0) := by
  simp [sympForm, L, R, Fin.ext_iff, j.isLt]
  omega
lemma jRR  (i j : Fin n) :
    sympForm n (R i) (R j) = 0 := by
  simp [sympForm, R]

lemma symmEq (B : Mat n) : IsSymMat B ↔
    matEq (matMul (matTrans (siegelUnip B)) (matMul (sympForm n) (siegelUnip B))) (sympForm n) := by
  constructor
  · intro h
    apply blocks <;> intro i j <;> simp [mm, matTrans, uLL, uLR, uRL, uRR, jLL, jLR, jRL, jRR, ite_mul, mul_ite]
    all_goals try simp only [eq_comm (a := j)]
    all_goals have e : B j i = B i j := h i j
    all_goals omega
  · intro h i j
    specialize h (R i) (R j)
    simp [mm, matTrans, uLR, uRR, jLL, jLR, jRL, jRR, ite_mul, mul_ite] at h
    unfold matTrans
    all_goals omega

lemma law (A B : Mat n) :
    matEq (matMul (siegelUnip A) (siegelUnip B)) (siegelUnip (matAdd A B)) := by
  apply blocks <;> intro i j <;> simp [mm, matAdd, add_comm, uLL, uLR, uRL, uRR, ite_mul, mul_ite]

lemma levi (g a B : Mat n) (h : matEq (matMul g a) (matId n)) :
    matEq (matMul (siegelLevi g a) (matMul (siegelUnip B) (siegelLevi a g)))
        (siegelUnip (matMul g (matMul B (matTrans g)))) := by
  simp only [matEq, matMul, fs, matId] at h
  apply blocks <;> intro i j <;> simp [mm, uLL, uLR, uRL, uRR, gLL, gLR, gRL, gRR, ite_mul]
  all_goals first | exact h i j | simpa [mul_comm, eq_comm] using h j i | simp [matMul, fs, matTrans]
lemma gram (k : ℕ) (X : RectMat n k) :
    IsSymMat (gramMat X) ∧ HasRankLe (gramMat X) k ∧ HasRankLe (gramMat X) n := by
  refine ⟨?_, ⟨X, matTrans X, fun _ _ => rfl⟩, ⟨matId n, gramMat X, ?_⟩⟩
  · intro i j
    simp [matTrans, gramMat, matMul, mul_comm]
  · intro i j
    simp [matMul, matId, fs, ite_mul]

lemma tight (k r : ℕ) (h : k ≤ n) (hr : r < k) :
    ¬ HasRankLe (gramMat (stdRankWitness n k)) r := by
  rintro ⟨U,V,e⟩
  let A : Matrix (Fin k) (Fin r) ℤ := Matrix.of fun i j => U (Fin.castLE h i) j
  let B : Matrix (Fin r) (Fin k) ℤ := Matrix.of fun i j => V i (Fin.castLE h j)
  have he : A * B = 1 := by
    ext i j
    specialize e (Fin.castLE h i) (Fin.castLE h j)
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [matMul, fs] at e
    simp only [A, B, Matrix.of_apply]
    rw [← e]
    simp [gramMat, matMul, matTrans, stdRankWitness, fs, ← Fin.ext_iff]
  have z := (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_card_width A)
  rw [he, Matrix.rank_one, Fintype.card_fin, Fintype.card_fin] at z
  omega
def Psp1SpecialSymbols (S : SymB) : Prop := IsSpecialSymB S ∧ symRank S = 1 ∧ IsSpPartition 1 (symToSpUnipSupport S) ∧ symA S = dimSpBorelFiber (symToSpUnipSupport S) ∧ symDual (symDual S) = S
lemma tsp1SpecialSymbols0 : Psp1SpecialSymbols ⟨[1], []⟩ := by
  have h : IsSpPartition 1 (symToSpUnipSupport ⟨[1], []⟩) := by
    rw [show symToSpUnipSupport ⟨[1], []⟩ = [2] by decide]
    refine ⟨?_, by decide, ?_⟩
    · simp [IsPartition]
    · intro k hk
      simp only [listCount, beq_iff_eq]
      split_ifs <;> omega
  unfold Psp1SpecialSymbols
  refine ⟨?_, by decide, h, ?_⟩
  · simp [IsSpecialSymB, IsValidSymB, IsStrictInc, IsInterleaved]
  · decide +kernel
lemma tsp1SpecialSymbols1 : Psp1SpecialSymbols ⟨[0, 1], [1]⟩ := by
  have h : IsSpPartition 1 (symToSpUnipSupport ⟨[0, 1], [1]⟩) := by
    rw [show symToSpUnipSupport ⟨[0, 1], [1]⟩ = [1, 1] by decide]
    refine ⟨?_, by decide, ?_⟩
    · simp [IsPartition]
    · intro k hk
      simp only [listCount, beq_iff_eq]
      split_ifs <;> omega
  unfold Psp1SpecialSymbols
  refine ⟨?_, by decide, h, ?_⟩
  · simp [IsSpecialSymB, IsValidSymB, IsStrictInc, IsInterleaved]
  · decide +kernel
lemma allsp1SpecialSymbols : ∀ S ∈ sp1SpecialSymbols, Psp1SpecialSymbols S := by
  simp only [sp1SpecialSymbols, List.forall_mem_cons]
  exact ⟨tsp1SpecialSymbols0, tsp1SpecialSymbols1, by simp⟩
def Psp2AllUnipSymbols (S : SymB) : Prop := IsValidSymB S ∧ symRank S = 2 ∧ IsSpPartition 2 (symToSpUnipSupport S) ∧ symA S = dimSpBorelFiber (symToSpUnipSupport S) ∧ spUnipURank 2 S ≠ 1
lemma tsp2AllUnipSymbols0 : Psp2AllUnipSymbols ⟨[2], []⟩ := by
  have h : IsSpPartition 2 (symToSpUnipSupport ⟨[2], []⟩) := by
    rw [show symToSpUnipSupport ⟨[2], []⟩ = [4] by decide]
    refine ⟨?_, by decide, ?_⟩
    · simp [IsPartition]
    · intro k hk
      simp only [listCount, beq_iff_eq]
      split_ifs <;> omega
  unfold Psp2AllUnipSymbols
  refine ⟨?_, by decide, h, ?_⟩
  · simp [IsValidSymB, IsStrictInc]
  · decide +kernel
lemma tsp2AllUnipSymbols1 : Psp2AllUnipSymbols ⟨[0, 1], [2]⟩ := by
  have h : IsSpPartition 2 (symToSpUnipSupport ⟨[0, 1], [2]⟩) := by
    rw [show symToSpUnipSupport ⟨[0, 1], [2]⟩ = [2, 2] by decide]
    refine ⟨?_, by decide, ?_⟩
    · simp [IsPartition]
    · intro k hk
      simp only [listCount, beq_iff_eq]
      split_ifs <;> omega
  unfold Psp2AllUnipSymbols
  refine ⟨?_, by decide, h, ?_⟩
  · simp [IsValidSymB, IsStrictInc]
  · decide +kernel
lemma tsp2AllUnipSymbols2 : Psp2AllUnipSymbols ⟨[0, 2], [1]⟩ := by
  have h : IsSpPartition 2 (symToSpUnipSupport ⟨[0, 2], [1]⟩) := by
    rw [show symToSpUnipSupport ⟨[0, 2], [1]⟩ = [2, 2] by decide]
    refine ⟨?_, by decide, ?_⟩
    · simp [IsPartition]
    · intro k hk
      simp only [listCount, beq_iff_eq]
      split_ifs <;> omega
  unfold Psp2AllUnipSymbols
  refine ⟨?_, by decide, h, ?_⟩
  · simp [IsValidSymB, IsStrictInc]
  · decide +kernel
lemma tsp2AllUnipSymbols3 : Psp2AllUnipSymbols ⟨[1, 2], [0]⟩ := by
  have h : IsSpPartition 2 (symToSpUnipSupport ⟨[1, 2], [0]⟩) := by
    rw [show symToSpUnipSupport ⟨[1, 2], [0]⟩ = [2, 2] by decide]
    refine ⟨?_, by decide, ?_⟩
    · simp [IsPartition]
    · intro k hk
      simp only [listCount, beq_iff_eq]
      split_ifs <;> omega
  unfold Psp2AllUnipSymbols
  refine ⟨?_, by decide, h, ?_⟩
  · simp [IsValidSymB, IsStrictInc]
  · decide +kernel
lemma tsp2AllUnipSymbols4 : Psp2AllUnipSymbols ⟨[0, 1, 2], []⟩ := by
  have h : IsSpPartition 2 (symToSpUnipSupport ⟨[0, 1, 2], []⟩) := by
    rw [show symToSpUnipSupport ⟨[0, 1, 2], []⟩ = [2, 2] by decide]
    refine ⟨?_, by decide, ?_⟩
    · simp [IsPartition]
    · intro k hk
      simp only [listCount, beq_iff_eq]
      split_ifs <;> omega
  unfold Psp2AllUnipSymbols
  refine ⟨?_, by decide, h, ?_⟩
  · simp [IsValidSymB, IsStrictInc]
  · decide +kernel
lemma tsp2AllUnipSymbols5 : Psp2AllUnipSymbols ⟨[0, 1, 2], [1, 2]⟩ := by
  have h : IsSpPartition 2 (symToSpUnipSupport ⟨[0, 1, 2], [1, 2]⟩) := by
    rw [show symToSpUnipSupport ⟨[0, 1, 2], [1, 2]⟩ = [1, 1, 1, 1] by decide]
    refine ⟨?_, by decide, ?_⟩
    · simp [IsPartition]
    · intro k hk
      simp only [listCount, beq_iff_eq]
      split_ifs <;> omega
  unfold Psp2AllUnipSymbols
  refine ⟨?_, by decide, h, ?_⟩
  · simp [IsValidSymB, IsStrictInc]
  · decide +kernel
lemma allsp2AllUnipSymbols : ∀ S ∈ sp2AllUnipSymbols, Psp2AllUnipSymbols S := by
  simp only [sp2AllUnipSymbols, List.forall_mem_cons]
  exact ⟨tsp2AllUnipSymbols0, tsp2AllUnipSymbols1, tsp2AllUnipSymbols2, tsp2AllUnipSymbols3, tsp2AllUnipSymbols4, tsp2AllUnipSymbols5, by simp⟩
def Psp2SpecialSymbols (S : SymB) : Prop := IsSpecialSymB S ∧ symDual (symDual S) = S
lemma tsp2SpecialSymbols0 : Psp2SpecialSymbols ⟨[2], []⟩ := by
  unfold Psp2SpecialSymbols
  constructor
  · simp [IsSpecialSymB, IsValidSymB, IsStrictInc, IsInterleaved]
  · decide +kernel
lemma tsp2SpecialSymbols1 : Psp2SpecialSymbols ⟨[0, 2], [1]⟩ := by
  unfold Psp2SpecialSymbols
  constructor
  · simp [IsSpecialSymB, IsValidSymB, IsStrictInc, IsInterleaved]
  · decide +kernel
lemma tsp2SpecialSymbols2 : Psp2SpecialSymbols ⟨[0, 1, 2], [1, 2]⟩ := by
  unfold Psp2SpecialSymbols
  constructor
  · simp [IsSpecialSymB, IsValidSymB, IsStrictInc, IsInterleaved]
  · decide +kernel
lemma allsp2SpecialSymbols : ∀ S ∈ sp2SpecialSymbols, Psp2SpecialSymbols S := by
  simp only [sp2SpecialSymbols, List.forall_mem_cons]
  exact ⟨tsp2SpecialSymbols0, tsp2SpecialSymbols1, tsp2SpecialSymbols2, by simp⟩
def Psp3AllUnipSymbols (S : SymB) : Prop := IsValidSymB S ∧ symRank S = 3 ∧ IsSpPartition 3 (symToSpUnipSupport S) ∧ symA S = dimSpBorelFiber (symToSpUnipSupport S) ∧ spUnipURank 3 S ≠ 1
lemma tsp3AllUnipSymbols0 : Psp3AllUnipSymbols ⟨[3], []⟩ := by
  have h : IsSpPartition 3 (symToSpUnipSupport ⟨[3], []⟩) := by
    rw [show symToSpUnipSupport ⟨[3], []⟩ = [6] by decide]
    refine ⟨?_, by decide, ?_⟩
    · simp [IsPartition]
    · intro k hk
      simp only [listCount, beq_iff_eq]
      split_ifs <;> omega
  unfold Psp3AllUnipSymbols
  refine ⟨?_, by decide, h, ?_⟩
  · simp [IsValidSymB, IsStrictInc]
  · decide +kernel
lemma tsp3AllUnipSymbols1 : Psp3AllUnipSymbols ⟨[0, 1], [3]⟩ := by
  have h : IsSpPartition 3 (symToSpUnipSupport ⟨[0, 1], [3]⟩) := by
    rw [show symToSpUnipSupport ⟨[0, 1], [3]⟩ = [4, 2] by decide]
    refine ⟨?_, by decide, ?_⟩
    · simp [IsPartition]
    · intro k hk
      simp only [listCount, beq_iff_eq]
      split_ifs <;> omega
  unfold Psp3AllUnipSymbols
  refine ⟨?_, by decide, h, ?_⟩
  · simp [IsValidSymB, IsStrictInc]
  · decide +kernel
lemma tsp3AllUnipSymbols2 : Psp3AllUnipSymbols ⟨[0, 2], [2]⟩ := by
  have h : IsSpPartition 3 (symToSpUnipSupport ⟨[0, 2], [2]⟩) := by
    rw [show symToSpUnipSupport ⟨[0, 2], [2]⟩ = [3, 3] by decide]
    refine ⟨?_, by decide, ?_⟩
    · simp [IsPartition]
    · intro k hk
      simp only [listCount, beq_iff_eq]
      split_ifs <;> omega
  unfold Psp3AllUnipSymbols
  refine ⟨?_, by decide, h, ?_⟩
  · simp [IsValidSymB, IsStrictInc]
  · decide +kernel
lemma tsp3AllUnipSymbols3 : Psp3AllUnipSymbols ⟨[0, 3], [1]⟩ := by
  have h : IsSpPartition 3 (symToSpUnipSupport ⟨[0, 3], [1]⟩) := by
    rw [show symToSpUnipSupport ⟨[0, 3], [1]⟩ = [4, 2] by decide]
    refine ⟨?_, by decide, ?_⟩
    · simp [IsPartition]
    · intro k hk
      simp only [listCount, beq_iff_eq]
      split_ifs <;> omega
  unfold Psp3AllUnipSymbols
  refine ⟨?_, by decide, h, ?_⟩
  · simp [IsValidSymB, IsStrictInc]
  · decide +kernel
lemma tsp3AllUnipSymbols4 : Psp3AllUnipSymbols ⟨[1, 2], [1]⟩ := by
  have h : IsSpPartition 3 (symToSpUnipSupport ⟨[1, 2], [1]⟩) := by
    rw [show symToSpUnipSupport ⟨[1, 2], [1]⟩ = [2, 2, 2] by decide]
    refine ⟨?_, by decide, ?_⟩
    · simp [IsPartition]
    · intro k hk
      simp only [listCount, beq_iff_eq]
      split_ifs <;> omega
  unfold Psp3AllUnipSymbols
  refine ⟨?_, by decide, h, ?_⟩
  · simp [IsValidSymB, IsStrictInc]
  · decide +kernel
lemma tsp3AllUnipSymbols5 : Psp3AllUnipSymbols ⟨[1, 3], [0]⟩ := by
  have h : IsSpPartition 3 (symToSpUnipSupport ⟨[1, 3], [0]⟩) := by
    rw [show symToSpUnipSupport ⟨[1, 3], [0]⟩ = [4, 2] by decide]
    refine ⟨?_, by decide, ?_⟩
    · simp [IsPartition]
    · intro k hk
      simp only [listCount, beq_iff_eq]
      split_ifs <;> omega
  unfold Psp3AllUnipSymbols
  refine ⟨?_, by decide, h, ?_⟩
  · simp [IsValidSymB, IsStrictInc]
  · decide +kernel
lemma tsp3AllUnipSymbols6 : Psp3AllUnipSymbols ⟨[0, 1, 3], []⟩ := by
  have h : IsSpPartition 3 (symToSpUnipSupport ⟨[0, 1, 3], []⟩) := by
    rw [show symToSpUnipSupport ⟨[0, 1, 3], []⟩ = [4, 2] by decide]
    refine ⟨?_, by decide, ?_⟩
    · simp [IsPartition]
    · intro k hk
      simp only [listCount, beq_iff_eq]
      split_ifs <;> omega
  unfold Psp3AllUnipSymbols
  refine ⟨?_, by decide, h, ?_⟩
  · simp [IsValidSymB, IsStrictInc]
  · decide +kernel
lemma tsp3AllUnipSymbols7 : Psp3AllUnipSymbols ⟨[0, 1, 2], [1, 3]⟩ := by
  have h : IsSpPartition 3 (symToSpUnipSupport ⟨[0, 1, 2], [1, 3]⟩) := by
    rw [show symToSpUnipSupport ⟨[0, 1, 2], [1, 3]⟩ = [2, 2, 1, 1] by decide]
    refine ⟨?_, by decide, ?_⟩
    · simp [IsPartition]
    · intro k hk
      simp only [listCount, beq_iff_eq]
      split_ifs <;> omega
  unfold Psp3AllUnipSymbols
  refine ⟨?_, by decide, h, ?_⟩
  · simp [IsValidSymB, IsStrictInc]
  · decide +kernel
lemma tsp3AllUnipSymbols8 : Psp3AllUnipSymbols ⟨[0, 1, 3], [1, 2]⟩ := by
  have h : IsSpPartition 3 (symToSpUnipSupport ⟨[0, 1, 3], [1, 2]⟩) := by
    rw [show symToSpUnipSupport ⟨[0, 1, 3], [1, 2]⟩ = [2, 2, 1, 1] by decide]
    refine ⟨?_, by decide, ?_⟩
    · simp [IsPartition]
    · intro k hk
      simp only [listCount, beq_iff_eq]
      split_ifs <;> omega
  unfold Psp3AllUnipSymbols
  refine ⟨?_, by decide, h, ?_⟩
  · simp [IsValidSymB, IsStrictInc]
  · decide +kernel
lemma tsp3AllUnipSymbols9 : Psp3AllUnipSymbols ⟨[1, 2, 3], [0, 1]⟩ := by
  have h : IsSpPartition 3 (symToSpUnipSupport ⟨[1, 2, 3], [0, 1]⟩) := by
    rw [show symToSpUnipSupport ⟨[1, 2, 3], [0, 1]⟩ = [2, 2, 1, 1] by decide]
    refine ⟨?_, by decide, ?_⟩
    · simp [IsPartition]
    · intro k hk
      simp only [listCount, beq_iff_eq]
      split_ifs <;> omega
  unfold Psp3AllUnipSymbols
  refine ⟨?_, by decide, h, ?_⟩
  · simp [IsValidSymB, IsStrictInc]
  · decide +kernel
lemma tsp3AllUnipSymbols10 : Psp3AllUnipSymbols ⟨[0, 1, 2, 3], [1]⟩ := by
  have h : IsSpPartition 3 (symToSpUnipSupport ⟨[0, 1, 2, 3], [1]⟩) := by
    rw [show symToSpUnipSupport ⟨[0, 1, 2, 3], [1]⟩ = [2, 2, 1, 1] by decide]
    refine ⟨?_, by decide, ?_⟩
    · simp [IsPartition]
    · intro k hk
      simp only [listCount, beq_iff_eq]
      split_ifs <;> omega
  unfold Psp3AllUnipSymbols
  refine ⟨?_, by decide, h, ?_⟩
  · simp [IsValidSymB, IsStrictInc]
  · decide +kernel
lemma tsp3AllUnipSymbols11 : Psp3AllUnipSymbols ⟨[0, 1, 2, 3], [1, 2, 3]⟩ := by
  have h : IsSpPartition 3 (symToSpUnipSupport ⟨[0, 1, 2, 3], [1, 2, 3]⟩) := by
    rw [show symToSpUnipSupport ⟨[0, 1, 2, 3], [1, 2, 3]⟩ = [1, 1, 1, 1, 1, 1] by decide]
    refine ⟨?_, by decide, ?_⟩
    · simp [IsPartition]
    · intro k hk
      simp only [listCount, beq_iff_eq]
      split_ifs <;> omega
  unfold Psp3AllUnipSymbols
  refine ⟨?_, by decide, h, ?_⟩
  · simp [IsValidSymB, IsStrictInc]
  · decide +kernel
lemma allsp3AllUnipSymbols : ∀ S ∈ sp3AllUnipSymbols, Psp3AllUnipSymbols S := by
  simp only [sp3AllUnipSymbols, List.forall_mem_cons]
  exact ⟨tsp3AllUnipSymbols0, tsp3AllUnipSymbols1, tsp3AllUnipSymbols2, tsp3AllUnipSymbols3, tsp3AllUnipSymbols4, tsp3AllUnipSymbols5, tsp3AllUnipSymbols6, tsp3AllUnipSymbols7, tsp3AllUnipSymbols8, tsp3AllUnipSymbols9, tsp3AllUnipSymbols10, tsp3AllUnipSymbols11, by simp⟩
def Psp3SpecialSymbols (S : SymB) : Prop := IsSpecialSymB S ∧ symDual (symDual S) = S
lemma tsp3SpecialSymbols0 : Psp3SpecialSymbols ⟨[3], []⟩ := by
  unfold Psp3SpecialSymbols
  constructor
  · simp [IsSpecialSymB, IsValidSymB, IsStrictInc, IsInterleaved]
  · decide +kernel
lemma tsp3SpecialSymbols1 : Psp3SpecialSymbols ⟨[0, 2], [2]⟩ := by
  unfold Psp3SpecialSymbols
  constructor
  · simp [IsSpecialSymB, IsValidSymB, IsStrictInc, IsInterleaved]
  · decide +kernel
lemma tsp3SpecialSymbols2 : Psp3SpecialSymbols ⟨[0, 3], [1]⟩ := by
  unfold Psp3SpecialSymbols
  constructor
  · simp [IsSpecialSymB, IsValidSymB, IsStrictInc, IsInterleaved]
  · decide +kernel
lemma tsp3SpecialSymbols3 : Psp3SpecialSymbols ⟨[1, 2], [1]⟩ := by
  unfold Psp3SpecialSymbols
  constructor
  · simp [IsSpecialSymB, IsValidSymB, IsStrictInc, IsInterleaved]
  · decide +kernel
lemma tsp3SpecialSymbols4 : Psp3SpecialSymbols ⟨[0, 1, 3], [1, 2]⟩ := by
  unfold Psp3SpecialSymbols
  constructor
  · simp [IsSpecialSymB, IsValidSymB, IsStrictInc, IsInterleaved]
  · decide +kernel
lemma tsp3SpecialSymbols5 : Psp3SpecialSymbols ⟨[0, 1, 2, 3], [1, 2, 3]⟩ := by
  unfold Psp3SpecialSymbols
  constructor
  · simp [IsSpecialSymB, IsValidSymB, IsStrictInc, IsInterleaved]
  · decide +kernel
lemma allsp3SpecialSymbols : ∀ S ∈ sp3SpecialSymbols, Psp3SpecialSymbols S := by
  simp only [sp3SpecialSymbols, List.forall_mem_cons]
  exact ⟨tsp3SpecialSymbols0, tsp3SpecialSymbols1, tsp3SpecialSymbols2, tsp3SpecialSymbols3, tsp3SpecialSymbols4, tsp3SpecialSymbols5, by simp⟩
def Psp4SpecialSymbols (S : SymB) : Prop := IsSpecialSymB S ∧ symRank S = 4 ∧ IsSpPartition 4 (symToSpUnipSupport S) ∧ symA S = dimSpBorelFiber (symToSpUnipSupport S) ∧ symDual (symDual S) = S ∧ spUnipURank 4 S ≠ 1
lemma tsp4SpecialSymbols0 : Psp4SpecialSymbols ⟨[4], []⟩ := by
  have h : IsSpPartition 4 (symToSpUnipSupport ⟨[4], []⟩) := by
    rw [show symToSpUnipSupport ⟨[4], []⟩ = [8] by decide]
    refine ⟨?_, by decide, ?_⟩
    · simp [IsPartition]
    · intro k hk
      simp only [listCount, beq_iff_eq]
      split_ifs <;> omega
  unfold Psp4SpecialSymbols
  refine ⟨?_, by decide, h, ?_⟩
  · simp [IsSpecialSymB, IsValidSymB, IsStrictInc, IsInterleaved]
  · decide +kernel
lemma tsp4SpecialSymbols1 : Psp4SpecialSymbols ⟨[0, 3], [2]⟩ := by
  have h : IsSpPartition 4 (symToSpUnipSupport ⟨[0, 3], [2]⟩) := by
    rw [show symToSpUnipSupport ⟨[0, 3], [2]⟩ = [4, 4] by decide]
    refine ⟨?_, by decide, ?_⟩
    · simp [IsPartition]
    · intro k hk
      simp only [listCount, beq_iff_eq]
      split_ifs <;> omega
  unfold Psp4SpecialSymbols
  refine ⟨?_, by decide, h, ?_⟩
  · simp [IsSpecialSymB, IsValidSymB, IsStrictInc, IsInterleaved]
  · decide +kernel
lemma tsp4SpecialSymbols2 : Psp4SpecialSymbols ⟨[0, 4], [1]⟩ := by
  have h : IsSpPartition 4 (symToSpUnipSupport ⟨[0, 4], [1]⟩) := by
    rw [show symToSpUnipSupport ⟨[0, 4], [1]⟩ = [6, 2] by decide]
    refine ⟨?_, by decide, ?_⟩
    · simp [IsPartition]
    · intro k hk
      simp only [listCount, beq_iff_eq]
      split_ifs <;> omega
  unfold Psp4SpecialSymbols
  refine ⟨?_, by decide, h, ?_⟩
  · simp [IsSpecialSymB, IsValidSymB, IsStrictInc, IsInterleaved]
  · decide +kernel
lemma tsp4SpecialSymbols3 : Psp4SpecialSymbols ⟨[1, 2], [2]⟩ := by
  have h : IsSpPartition 4 (symToSpUnipSupport ⟨[1, 2], [2]⟩) := by
    rw [show symToSpUnipSupport ⟨[1, 2], [2]⟩ = [3, 3, 2] by decide]
    refine ⟨?_, by decide, ?_⟩
    · simp [IsPartition]
    · intro k hk
      simp only [listCount, beq_iff_eq]
      split_ifs <;> omega
  unfold Psp4SpecialSymbols
  refine ⟨?_, by decide, h, ?_⟩
  · simp [IsSpecialSymB, IsValidSymB, IsStrictInc, IsInterleaved]
  · decide +kernel
lemma tsp4SpecialSymbols4 : Psp4SpecialSymbols ⟨[1, 3], [1]⟩ := by
  have h : IsSpPartition 4 (symToSpUnipSupport ⟨[1, 3], [1]⟩) := by
    rw [show symToSpUnipSupport ⟨[1, 3], [1]⟩ = [4, 2, 2] by decide]
    refine ⟨?_, by decide, ?_⟩
    · simp [IsPartition]
    · intro k hk
      simp only [listCount, beq_iff_eq]
      split_ifs <;> omega
  unfold Psp4SpecialSymbols
  refine ⟨?_, by decide, h, ?_⟩
  · simp [IsSpecialSymB, IsValidSymB, IsStrictInc, IsInterleaved]
  · decide +kernel
lemma tsp4SpecialSymbols5 : Psp4SpecialSymbols ⟨[0, 1, 3], [1, 3]⟩ := by
  have h : IsSpPartition 4 (symToSpUnipSupport ⟨[0, 1, 3], [1, 3]⟩) := by
    rw [show symToSpUnipSupport ⟨[0, 1, 3], [1, 3]⟩ = [3, 3, 1, 1] by decide]
    refine ⟨?_, by decide, ?_⟩
    · simp [IsPartition]
    · intro k hk
      simp only [listCount, beq_iff_eq]
      split_ifs <;> omega
  unfold Psp4SpecialSymbols
  refine ⟨?_, by decide, h, ?_⟩
  · simp [IsSpecialSymB, IsValidSymB, IsStrictInc, IsInterleaved]
  · decide +kernel
lemma tsp4SpecialSymbols6 : Psp4SpecialSymbols ⟨[0, 1, 4], [1, 2]⟩ := by
  have h : IsSpPartition 4 (symToSpUnipSupport ⟨[0, 1, 4], [1, 2]⟩) := by
    rw [show symToSpUnipSupport ⟨[0, 1, 4], [1, 2]⟩ = [4, 2, 1, 1] by decide]
    refine ⟨?_, by decide, ?_⟩
    · simp [IsPartition]
    · intro k hk
      simp only [listCount, beq_iff_eq]
      split_ifs <;> omega
  unfold Psp4SpecialSymbols
  refine ⟨?_, by decide, h, ?_⟩
  · simp [IsSpecialSymB, IsValidSymB, IsStrictInc, IsInterleaved]
  · decide +kernel
lemma tsp4SpecialSymbols7 : Psp4SpecialSymbols ⟨[0, 2, 3], [1, 2]⟩ := by
  have h : IsSpPartition 4 (symToSpUnipSupport ⟨[0, 2, 3], [1, 2]⟩) := by
    rw [show symToSpUnipSupport ⟨[0, 2, 3], [1, 2]⟩ = [2, 2, 2, 2] by decide]
    refine ⟨?_, by decide, ?_⟩
    · simp [IsPartition]
    · intro k hk
      simp only [listCount, beq_iff_eq]
      split_ifs <;> omega
  unfold Psp4SpecialSymbols
  refine ⟨?_, by decide, h, ?_⟩
  · simp [IsSpecialSymB, IsValidSymB, IsStrictInc, IsInterleaved]
  · decide +kernel
lemma tsp4SpecialSymbols8 : Psp4SpecialSymbols ⟨[0, 1, 2, 4], [1, 2, 3]⟩ := by
  have h : IsSpPartition 4 (symToSpUnipSupport ⟨[0, 1, 2, 4], [1, 2, 3]⟩) := by
    rw [show symToSpUnipSupport ⟨[0, 1, 2, 4], [1, 2, 3]⟩ = [2, 2, 1, 1, 1, 1] by decide]
    refine ⟨?_, by decide, ?_⟩
    · simp [IsPartition]
    · intro k hk
      simp only [listCount, beq_iff_eq]
      split_ifs <;> omega
  unfold Psp4SpecialSymbols
  refine ⟨?_, by decide, h, ?_⟩
  · simp [IsSpecialSymB, IsValidSymB, IsStrictInc, IsInterleaved]
  · decide +kernel
lemma tsp4SpecialSymbols9 : Psp4SpecialSymbols ⟨[0, 1, 2, 3, 4], [1, 2, 3, 4]⟩ := by
  have h : IsSpPartition 4 (symToSpUnipSupport ⟨[0, 1, 2, 3, 4], [1, 2, 3, 4]⟩) := by
    rw [show symToSpUnipSupport ⟨[0, 1, 2, 3, 4], [1, 2, 3, 4]⟩ = [1, 1, 1, 1, 1, 1, 1, 1] by decide]
    refine ⟨?_, by decide, ?_⟩
    · simp [IsPartition]
    · intro k hk
      simp only [listCount, beq_iff_eq]
      split_ifs <;> omega
  unfold Psp4SpecialSymbols
  refine ⟨?_, by decide, h, ?_⟩
  · simp [IsSpecialSymB, IsValidSymB, IsStrictInc, IsInterleaved]
  · decide +kernel
lemma allsp4SpecialSymbols : ∀ S ∈ sp4SpecialSymbols, Psp4SpecialSymbols S := by
  simp only [sp4SpecialSymbols, List.forall_mem_cons]
  exact ⟨tsp4SpecialSymbols0, tsp4SpecialSymbols1, tsp4SpecialSymbols2, tsp4SpecialSymbols3, tsp4SpecialSymbols4, tsp4SpecialSymbols5, tsp4SpecialSymbols6, tsp4SpecialSymbols7, tsp4SpecialSymbols8, tsp4SpecialSymbols9, by simp⟩

end OMA.Aux_mo_348267
open OMA.Aux_mo_348267

theorem OMA.solution : type_of% @OMA.S_mo_348267.main := by
  refine ⟨shift, sameA, special, ?_, allsp1SpecialSymbols, allsp2AllUnipSymbols,
    allsp2SpecialSymbols, allsp3AllUnipSymbols, allsp3SpecialSymbols, allsp4SpecialSymbols,
    fun _ => symmEq, fun _ => law, fun _ => levi, fun _ => gram, fun _ => tight,
    dimension, fun l r => (plus l r 0).2, params, ?_, degree⟩
  · intro S T h
    unfold SameFamily at h
    unfold symToSpUnipSupport specializeSym
    rw [h]
  · intro l rest
    have e : l.headD 0 ≤ listSum l := by
      cases l <;> simp [listSum]
    simp only [glLevel, glBlockTrueLevel, paramRank, unipTrueLevel, maxDeg1Head,
      beq_self_eq_true, if_true, one_mul]
    omega
