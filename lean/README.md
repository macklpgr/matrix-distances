# The permutation calculation in Section 8

From this directory run

    lean Shift.lean

The file uses Lean 4.37.1 and its standard library. The declarations at the end print the axioms recorded in [audit.txt](audit.txt).

Write a symbol as the pair (i,j) representing 3i + j, where i = kh + u and 0 ≤ j < 3. The map a adds one. The map b is the joined permutation, using the old successor of (0,0,j+1 mod 3) at (0,0,j). For every k ≥ 1 the file proves the following facts.

- The maps between symbols and positions are mutually inverse. Position (t,p) stands for t + 2kp with 0 ≤ t < 2k and 0 ≤ p < 3.
- Applying b advances one position cyclically. In these coordinates the update increments t, wrapping to zero and incrementing p modulo three at the end of each block.
- The maps ab and ba disagree at every symbol.
- If b squared differs from a cubed at a symbol then its first entry i belongs to {0, k−1, 2k−1}. At most nine symbols can fail.

The revised paper also bounds the rank of the relator minus the identity by seven. This uses the cycle structure on the exceptional blocks. The counting implications, graph and matrix constructions and group arguments are outside the Lean file.
