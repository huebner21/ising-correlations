# Finite checks

Use Python 3.11 or later with the standard library. Run the following in this directory with assertions enabled.

~~~sh
python3 -B chain_check.py
python3 -B forest_check.py
~~~

Compare stdout with the corresponding .log files. The chain check uses exact rational arithmetic for 240 coefficient and rank comparisons and high-precision decimal arithmetic for the final five logarithmic comparisons. The forest check enumerates connected labelled simple graphs on up to four vertices and all unordered pairs of marked vertices with repetition, comparing the original integer expansion with the two successive forest scans. The output columns are vertices, connected graphs and marked cases. These are finite checks on identities, separate from the proof of the infinite-volume theorems.
