import OneYTruth.WeakTR.FamilyGate

/-! At row zero, the bottom parent of every live column is projected by the same copy map, including the first column. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

variable {h : Hit s 0 0 c}

theorem zero_parent (l : b ≤ N) (r : y < last s) (i : ℕ) :
    par (expand s N) i (column h b y) = (par s i y).map (column h b) :=
  (column_rows h l r 0 i (fun _ => Nat.zero_le _)).2

theorem zero_back (d : Shape s) (h : Hit s 0 0 c) (v : y < (expand s N).values.length)
    (p : Cap (expand s N) y a) :
    ∃ b z q, b ≤ N ∧ z < last s ∧ y = column h b z ∧ a = column h b q ∧
      Cap s z q := by
  obtain ⟨b,z,u,w,rfl⟩ := old_column h v
  obtain ⟨q,f,r,_⟩ := Cap.copy_back d h u w p
  exact ⟨b,z,q,u,w,rfl,r,f⟩

theorem zero_front (d : Shape s) (h : Hit s 0 0 c) (v : y < (expand s N).values.length)
    (p : Front (expand s N) a y) :
    ∃ b z q, b ≤ N ∧ z < last s ∧ y = column h b z ∧ a = column h b q ∧
      Front s q z := by
  obtain ⟨b,z,q,u,w,rfl,rfl,t⟩ := zero_back d h v p.1
  exact ⟨b,z,q,u,w,rfl,rfl,t.front_of_copy p (fun _ _ k => Cold.link h k u w)⟩

theorem zero_second (d : Shape s) (h : Hit s 0 0 c)
    (v : y < (expand s N).values.length) (p : Second (expand s N) a x y) :
    ∃ b z q r, b ≤ N ∧ z < last s ∧ y = column h b z ∧ a = column h b q ∧
      x = column h b r ∧ Second s q r z := by
  obtain ⟨b,z,q,u,w,rfl,rfl,t⟩ := zero_back d h v p.1
  obtain ⟨r,l,e⟩ := Option.map_eq_some_iff.mp ((zero_parent (h:=h) u w 0).symm.trans p.2)
  exact ⟨b,z,q,r,u,w,rfl,rfl,e.symm,t,l⟩

#print axioms zero_second

end Seed

end OneY.WeakTR
