import OMAStatements.S_arxiv_2303_15362

/-!
Use the matching x_i y_i and the edges x_1 y_2, x_1 x_3, x_1 x_4,
x_2 x_4, x_3 x_4. The x_1,x_3,x_4 triangle makes the graph nonbipartite.
In the second shift of the square, the predecessor colon at the vector
[2,0,1,1,1,2,2,1] contains x_3 and y_3 as its only variables.
The earlier vector [2,1,1,1,2,1,2,0] contributes the ratio y_4 x_2.
Over Fin 4 the x-edges are the pairs i ≠ j with i*j+i+j ≠ 1, and the
xy-edges are the pairs with j = max i (j*j); one kernel decide checks
the graph hypotheses and the failure of linear quotients at once.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2303_15362.main) :=
  mt (fun h a g c => (h 4 (fun i j => i ≠ j ∧ i*j+i+j ≠ 1) (fun i j => j = i ⊔ j*j) a g 2 c).2 2)
    (by decide +kernel)
