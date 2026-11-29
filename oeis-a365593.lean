import OMAStatements.S_oeis_a365593
import Mathlib
/- Conjecture: Geoffrey Critzer, OEIS A365593. Lean statement: Alireza Karimi.
Proof by Hermes for my-other-github-account, following the scout’s DAG growth observation. -/
open OMA.S_oeis_a365593
namespace A365593Proof
open Relation
private abbrev Mat (n : ℕ) := Fin n → Fin n → Bool
private def restrictM {m n} (f : Fin m → Fin n) (R : Mat n) : Mat m := fun x y => R (f x) (f y)
private lemma restrict_const {m n} (f : Fin m → Fin n) {R : Mat n} (h : IsFrobeniusBlockConst R) : IsFrobeniusBlockConst (restrictM f R) := by
  have lift {x y} : Reachable (restrictM f R) x y → Reachable R (f x) (f y) := fun hp => ReflTransGen.lift f (p := fun a b => R a b = true) (fun _ _ he => he) _ _ hp
  intro a b c d hab hcd
  exact h _ _ _ _ ⟨lift hab.1, lift hab.2⟩ ⟨lift hcd.1, lift hcd.2⟩
private def copyAt {n} (i : Fin (n+1)) (j : Fin n) : Fin (n+1) → Fin n := i.succAboveCases j id
private lemma reconstruct {n} (R : Mat (n+1)) (h : IsFrobeniusBlockConst R) (i : Fin (n+1)) (j : Fin n) (hij : SameSCC R i (i.succAbove j)) :
    R = restrictM (copyAt i j) (restrictM i.succAbove R) := by
  have hs (x : Fin (n+1)) : SameSCC R x (i.succAbove (copyAt i j x)) := by
    refine i.succAboveCases ?_ (fun k => ?_) x
    · simpa [copyAt] using hij
    · simpa [copyAt, SameSCC, Reachable] using (show SameSCC R (i.succAbove k) (i.succAbove k) from ⟨.refl, .refl⟩)
  funext x y
  exact h _ _ _ _ (hs x) (hs y)
private def diag {n} (R : Mat n) (b : Fin n → Bool) : Mat n := fun x y => if x = y then b x else R x y
private lemma reach_diag {n} {R : Mat n} {b : Fin n → Bool} {x y} (h : Reachable (diag R b) x y) : Reachable R x y := by
  induction h with
  | refl => exact .refl
  | @tail v w _ he ih =>
    by_cases hv : v = w
    · subst w; exact ih
    · exact ih.tail (by simpa [diag,hv] using he)
private lemma eq_of_scc {n} {R : Mat n} (h : IsDAG R) {x y} (p : SameSCC R x y) : x = y := by
  rcases p.1.cases_head with e | ⟨z,he,hz⟩
  · exact e
  · exact (h _ ((TransGen.single (r := fun a b => R a b = true) he).trans_left (hz.trans p.2))).elim
private lemma diag_const {n} {R : Mat n} (h : IsDAG R) (b : Fin n → Bool) : IsFrobeniusBlockConst (diag R b) := by
  intro x y z w p q
  have f {i j} (r : SameSCC (diag R b) i j) : i = j := eq_of_scc h ⟨reach_diag r.1,reach_diag r.2⟩
  rw [f p,f q]
private lemma unloop_dag {n} (R : Mat n) (hs : ∀ x y, SameSCC R x y → x = y) : IsDAG (diag R (fun _ => false)) := by
  have edge {a b} (he : diag R (fun _ => false) a b = true) : R a b = true ∧ a ≠ b := by
    by_cases e : a = b <;> simp_all [diag]
  intro u cyc
  cases cyc with
  | single he => exact (edge he).2 rfl
  | @tail v _ hp he =>
    have hv : Reachable R u v := TransGen.to_reflTransGen (TransGen.lift id (p := fun a b => R a b = true) (fun _ _ h => (edge h).1) _ _ hp)
    exact (edge he).2 (hs _ _ ⟨.single (edge he).1,hv⟩)
private abbrev DG (n) := {R : Mat n // IsDAG R}
private abbrev FC (n) := {R : Mat n // IsFrobeniusBlockConst R}
open scoped Classical in
private lemma cardD (n) : Fintype.card (DG n) = dagCount n := Fintype.card_subtype _
open scoped Classical in
private lemma cardF (n) : Fintype.card (FC n) = a n := Fintype.card_subtype _
private lemma noLoop {n} (R : DG n) (x) : R.val x x = false := by
  cases he : R.val x x <;> first | rfl | exact (R.property x (.single he)).elim
private lemma lowerB (n) : dagCount n * 2^n ≤ a n := by
  classical
  let f (s : DG n × (Fin n → Bool)) : FC n := ⟨diag s.1.val s.2, diag_const s.1.property _⟩
  have hi : Function.Injective f := by
    intro ⟨R,b⟩ ⟨S,c⟩ h
    have eq (x y) := congrFun (congrFun (congrArg Subtype.val h) x) y
    congr 1
    · apply Subtype.ext; funext x y
      by_cases e : x = y
      · subst y; rw [noLoop,noLoop]
      · simpa [f,diag,e] using eq x y
    · funext x; simpa [f,diag] using eq x x
  simpa [cardD,cardF] using Fintype.card_le_of_injective f hi
private lemma upperB (n) : a (n+1) ≤ dagCount (n+1)*2^(n+1) + ((n+1)*n)*a n := by
  classical
  let f : ((DG (n+1) × (Fin (n+1) → Bool)) ⊕ ((Fin (n+1) × Fin n) × FC n)) → Mat (n+1) := Sum.elim (fun s => diag s.1.val s.2) (fun s => restrictM (copyAt s.1.1 s.1.2) s.2.val)
  have sub : Finset.univ.filter (IsFrobeniusBlockConst (n := n+1)) ⊆ Finset.univ.image f := by
    intro R hr
    have h := (Finset.mem_filter.mp hr).2
    apply Finset.mem_image.mpr
    by_cases hs : ∀ x y, SameSCC R x y → x = y
    · refine ⟨Sum.inl (⟨_,unloop_dag R hs⟩,fun x => R x x), Finset.mem_univ _, ?_⟩
      funext x y; by_cases e : x=y <;> simp [f,diag,e]
    · push Not at hs
      obtain ⟨i,k,hik,ne⟩ := hs
      obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq ne.symm
      exact ⟨Sum.inr ((i,j),⟨_,restrict_const i.succAbove h⟩),Finset.mem_univ _,(reconstruct R h i j hik).symm⟩
  have hc := (Finset.card_le_card sub).trans Finset.card_image_le
  simpa [a,cardD,cardF] using hc
private def extendD {n} (R : Mat n) (b : Fin n → Bool) : Mat (n+1) := fun x y => Fin.cases false (fun j => Fin.cases (b j) (fun i => R i j) x) y
private lemma extendDag {n} (R : DG n) (b : Fin n → Bool) : IsDAG (extendD R.val b) := by
  let E := extendD R.val b
  have nozero {x y} (p : TransGen (fun a b => E a b = true) x y) : y ≠ 0 := by
    cases p <;> intro e <;> subst_vars <;> simp_all [E,extendD]
  have lift {x y} (p : TransGen (fun a b => E a b = true) x y) : ∀ i j, x = Fin.succ i → y = Fin.succ j → TransGen (fun a b => R.val a b = true) i j := by
    induction p with
    | single he => intro i j h k; subst_vars; exact .single (by simpa [E,extendD] using he)
    | @tail v w hp he ih =>
      intro i j h k
      obtain ⟨l,rfl⟩ := Fin.exists_succ_eq.mpr (nozero hp)
      subst_vars
      exact (ih _ _ rfl rfl).tail (by simpa [E,extendD] using he)
  intro u p
  obtain ⟨i,hi⟩ := Fin.exists_succ_eq.mpr (nozero p)
  exact R.property i (lift p i i hi.symm hi.symm)
private lemma growD (n) : dagCount n * 2^n ≤ dagCount (n+1) := by
  classical
  let f (s : DG n × (Fin n → Bool)) : DG (n+1) := ⟨_,extendDag s.1 s.2⟩
  have hi : Function.Injective f := by
    intro ⟨R,b⟩ ⟨S,c⟩ h
    have eq (x y) := congrFun (congrFun (congrArg Subtype.val h) x) y
    congr 1
    · apply Subtype.ext; funext x y; simpa [f,extendD] using eq x.succ y.succ
    · funext x; simpa [f,extendD] using eq 0 x.succ
  simpa [cardD] using Fintype.card_le_of_injective f hi
private noncomputable def B (n : ℕ) : ℝ := (dagCount n : ℝ) * 2^n
private lemma dpos (n) : 0 < dagCount n := by
  classical
  rw [← cardD, Fintype.card_pos_iff]
  refine ⟨⟨fun _ _ => false, fun u p => ?_⟩⟩
  cases p <;> contradiction
private lemma bpos (n) : 0 < B n := mul_pos (by exact_mod_cast dpos n) (by positivity)
private noncomputable def r (n : ℕ) : ℝ := a n / B n
private noncomputable def q (n : ℕ) : ℝ := (n:ℝ)^2 / 2^n
private lemma recB (n) : r (n+1) ≤ 1 + q (n+1) * r n := by
  have g : (dagCount n : ℝ)*2^n ≤ dagCount (n+1) := by exact_mod_cast growD n
  have G : B n * 2^(n+1) ≤ B (n+1) := mul_le_mul_of_nonneg_right g (by positivity)
  have h : (a (n+1):ℝ) ≤ B (n+1) + ((n:ℝ)+1)*n*a n := by unfold B; exact_mod_cast upperB n
  have h' : (a (n+1):ℝ) ≤ B (n+1) + ((n:ℝ)+1)^2*a n := by nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity) (show 0 ≤ (a n:ℝ) by positivity)]
  have t : 0 ≤ q (n+1)*r n := by unfold q r; positivity [bpos n]
  apply (div_le_iff₀ (bpos _)).2
  calc
    _ ≤ B (n+1) + ((n:ℝ)+1)^2*a n := h'
    _ = B (n+1) + (q (n+1)*r n)*(B n*2^(n+1)) := by unfold q r; push_cast; field_simp [(bpos n).ne']
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left G t]
private theorem whole : Filter.Tendsto r Filter.atTop (nhds 1) := by
  have hq : Filter.Tendsto q Filter.atTop (nhds 0) := tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hq.eventually_le_const (show (0:ℝ)<1/2 by norm_num))
  let C := max 2 (r N)
  have hc : (2:ℝ) ≤ C := le_max_left _ _
  have bound : ∀ n ≥ N, r n ≤ C := by
    intro n hn; induction n, hn using Nat.le_induction with
    | base => exact le_max_right _ _
    | succ n hn ih =>
      have hmul := mul_le_mul_of_nonneg_left ih (show 0 ≤ q (n+1) by unfold q; positivity)
      have hmul' := mul_le_mul_of_nonneg_right (hN (n+1) (by omega)) (show 0 ≤ C by linarith)
      linarith [recB n]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => 1) (h := fun n => 1+q n*C) tendsto_const_nhds
  · simpa using (tendsto_const_nhds (x := (1:ℝ))).add (hq.mul_const C)
  · apply Filter.Eventually.of_forall; intro n
    apply (le_div_iff₀ (bpos _)).2; simp only [one_mul]; unfold B; exact_mod_cast lowerB n
  · apply Filter.eventually_atTop.mpr; refine ⟨N+1,?_⟩; intro n hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    exact (recB m).trans (add_le_add_right (mul_le_mul_of_nonneg_left (bound m (by omega)) (by unfold q; positivity)) _)
end A365593Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a365593.main := A365593Proof.whole
