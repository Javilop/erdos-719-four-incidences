# Local configuration checks

The numerical columns use the following conventions. They are counts of the loops in this repository. No count is asserted to be the number of isomorphism classes.

## Marked positions

The first two lines give the number of marked positions followed by counts of all-lateral and cyclic assignments. The common pair is 01. The four indices are 2 through 5, their complements are 6 through 9 and the four fresh points are 10 through 13. All private choices at the specified positions must pass the two-row tests of Section 7.

## Connectors

A mask represents a set by its one bits. In an ordinary source the root row is 0123 with face 012. The three other rows have indices 4,5,6 and complements 7,8,9, respectively. A lateral source has tip 10. For the cyclic order 4→5→6→4 the program uses all eight possible assignments of retained points of the central pair. Reversal is obtained by relabeling indices and their complements. In an auxiliary source the receiving row is 0145 with tip 6, and the two connectors are 0124 and 0125.

A join adds a connector Z through a different face of the root U, then an exterior row W sharing a different face of Z. The single-end loop tries private replacements of W avoiding Z. The two-end loop tries one exchange at W through a different face, with connector Y to another exterior row N and a private replacement H of N. Each new name is either an existing point or the first unused integer. Only the names outside the source are subject to this convention. The tests allow a second exchange even if it would not extend to an entire second component.

The two-end loop at a lateral source excludes Z, Y or H containing the common face R. Sections 10–11 explain the choice of exchange. Among the retained configurations the exceptional row mask is the set of points 7,8,9,10. The 48 blocked lateral tests force this same row and leave only one point of R in W. Thus the test deliberately includes this exceptional possibility.

A blocked cyclic test requires at least two of 4,5,6 in N. A blocked auxiliary test requires one of 4,5,6 in W, at least two in N, and 6 in H. When Z blocks no alternative at 0145, N must also contain 6.

## Schedules

The Python counts are numbers of local input patterns. The record tests cover permitted single-color losses at three or four marked faces and separately test the pairing rule for repeated variables. The three- and four-position schedules try every tuple of forbidden colors. For multiple components with the same common face, the two-component case is enumerated and the inequality for larger groups appears in Section 20. The simultaneous-choice loop labels tips using row indices and fresh names. It retains two legal omissions at each chosen row in every possible way.
